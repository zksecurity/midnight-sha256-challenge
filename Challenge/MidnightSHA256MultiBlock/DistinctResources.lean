import Challenge.MidnightSHA256Pareto.Rust
import Challenge.MidnightSHA256Pareto.Resources

/-! The multiplications and additions midnight-zk's prover evaluates per extended-domain row
(`proofs/src/plonk/evaluation.rs`). The custom gates form one graph that computes each distinct
calculation once, so gate subexpressions are counted once each, with the operands of `+` and `*`
ordered, and every gate polynomial adds the multiplication and addition of its Horner step. Each
lookup chunk and additive argument is a graph of its own: their trees count in full, a lookup's
selector and table once per chunk. The evaluator also folds constants and fuses `a + -b`, which
this count does not, so it never counts fewer calculations than the prover makes. -/
namespace Challenge.MidnightSHA256MultiBlock.DistinctResources
open Midnight Midnight.Keygen Challenge.MidnightSHA256Pareto

structure Counts where
  distinctMultiplications : Nat
  distinctAdditions : Nat
  deriving DecidableEq, Repr

instance : Add Counts := ⟨fun a b =>
  ⟨a.distinctMultiplications + b.distinctMultiplications, a.distinctAdditions + b.distinctAdditions⟩⟩

/-- Products and scalings, then sums and negations, of a whole tree. -/
def tree : Halo2.RichExpression F → Counts
  | .constant _ | .fixed _ | .advice _ | .instance _ | .selector _ => ⟨0, 0⟩
  | .negated a => tree a + ⟨0, 1⟩
  | .scaled a _ => tree a + ⟨1, 0⟩
  | .sum a b => tree a + tree b + ⟨0, 1⟩
  | .product a b => tree a + tree b + ⟨1, 0⟩

/-! Calculations get ids through a trie over hashed keys, which only picks the bucket: a bucket
compares whole keys, so distinct calculations never share an id. -/

inductive Trie where
  | nil
  | bucket (entries : List (Nat × Nat))
  | node (zero one : Trie)

def depth : Nat := 14

def find (key : Nat) : Nat → Nat → Trie → Option Nat
  | _, _, .nil => none
  | _, _, .bucket entries => (entries.find? (·.1 == key)).map (·.2)
  | d + 1, h, .node zero one => if h % 2 == 0 then find key d (h / 2) zero else find key d (h / 2) one
  | 0, _, .node _ _ => none

def insert (key id : Nat) : Nat → Nat → Trie → Trie
  | 0, _, .bucket entries => .bucket ((key, id) :: entries)
  | 0, _, _ => .bucket [(key, id)]
  | d + 1, h, .node zero one =>
    if h % 2 == 0 then .node (insert key id d (h / 2) zero) one else .node zero (insert key id d (h / 2) one)
  | d + 1, h, _ =>
    if h % 2 == 0 then .node (insert key id d (h / 2) .nil) .nil
    else .node .nil (insert key id d (h / 2) .nil)

/-- Cantor's pairing, injective. -/
def pair (a b : Nat) : Nat := (a + b) * (a + b + 1) / 2 + b

/-- Fibonacci hashing to `depth` bits. -/
def hash (key : Nat) : Nat := key * 11400714819323198485 % 2 ^ 64 / 2 ^ (64 - depth)

structure Graph where
  trie : Trie := .nil
  size : Nat := 0
  counts : Counts := ⟨0, 0⟩

/-- The id of the calculation `tag, operands`, and the graph with it; `cost` is what a new one adds. -/
def Graph.add (g : Graph) (tag operands : Nat) (cost : Counts) : Nat × Graph :=
  let key := 9 * operands + tag
  match find key depth (hash key) g.trie with
  | some id => (id, g)
  | none => (g.size, ⟨insert key g.size depth (hash key) g.trie, g.size + 1, g.counts + cost⟩)

def walk : Halo2.RichExpression F → Graph → Nat × Graph
  | .constant c, g => g.add 0 c.val ⟨0, 0⟩
  | .fixed i, g => g.add 1 i ⟨0, 0⟩
  | .advice i, g => g.add 2 i ⟨0, 0⟩
  | .instance i, g => g.add 3 i ⟨0, 0⟩
  | .selector i, g => g.add 4 i ⟨0, 0⟩
  | .negated a, g => let (x, g) := walk a g; g.add 5 x ⟨0, 1⟩
  | .sum a b, g =>
    let (x, g) := walk a g; let (y, g) := walk b g; g.add 6 (pair (min x y) (max x y)) ⟨0, 1⟩
  | .product a b, g =>
    let (x, g) := walk a g; let (y, g) := walk b g; g.add 7 (pair (min x y) (max x y)) ⟨1, 0⟩
  | .scaled a c, g => let (x, g) := walk a g; g.add 8 (pair x c.val) ⟨1, 0⟩

def trees (source : CS) (expressions : List E) : Counts :=
  (expressions.map fun e => tree (Resources.rustTree source e)).foldl (· + ·) ⟨0, 0⟩

/-- The gates' shared graph, one Horner step per polynomial, then lookups and additive arguments. -/
def ofSource (source : CS) : Counts :=
  let polys := source.gates.toList.flatMap (Resources.gateTrees source)
  let gates := (polys.foldl (fun g p => (walk p g).2) {}).counts + ⟨polys.length, polys.length⟩
  let lookups := source.lookups.toList.map fun lookup =>
    let perChunk := trees source (lookup.selector :: lookup.table.toList)
    trees source (lookup.inputs.toList.flatMap Array.toList) +
      ⟨lookup.numChunks source.degree * perChunk.distinctMultiplications,
        lookup.numChunks source.degree * perChunk.distinctAdditions⟩
  let additive := trees source (source.trashcans.toList.flatMap fun gate => gate.constraints.toList.map (·.2))
  lookups.foldl (· + ·) (gates + additive)

def measure (c : Rust.Candidate) : Counts := ofSource c.source.finalize

end Challenge.MidnightSHA256MultiBlock.DistinctResources
