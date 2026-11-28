import Midnight.Keygen.Configure
import Mathlib.Algebra.Order.Floor.Div

/-! Measures literal configuration resources, not proving seconds.
Gate names are ignored. Arithmetic syntax is counted with multiplicity over the
trees Rust's verifying key holds (`rustTree`, `gateTrees`: the VK-boundary erasure
folded by Rust's operators, as `CS.pinnedDebug` serializes them): this is not the
Rust evaluator's shared DAG or an instruction count. The backend model is the pinned
Midnight configuration model, including additive gates, `without_selector` and
`rows` gates, `None`-selector lookups and `lookup_any` tables.
-/
namespace Challenge.MidnightSHA256Pareto.Resources
open Midnight Midnight.Keygen

structure Vector where
  domainRows : Nat
  adviceColumns : Nat
  fixedColumns : Nat
  quotientChunks : Nat
  lookupArguments : Nat
  lookupHelpers : Nat
  lookupTupleCells : Nat
  permutationProducts : Nat
  additiveArguments : Nat
  expressionOps : Nat
  deriving DecidableEq, Repr

/-- Nodes in Rust's shapes: `-e` and `e * c` are one node each, though authored as four-node
`Halo2.Expression`s. -/
def arithmeticOps : Halo2.RichExpression F → Nat
  | .constant _ | .fixed _ | .advice _ | .instance _ | .selector _ => 0
  | .negated a | .scaled a _ => arithmeticOps a + 1
  | .sum a b | .product a b => arithmeticOps a + arithmeticOps b + 1

/-- A lookup or trash expression as Rust stores it (`CS.exprDebug`). -/
def rustTree (source : CS) (expression : E) : Halo2.RichExpression F :=
  (source.rich expression).normalize

/-- A gate's polynomials as Rust stores them (`CS.gateDebug`): `q * body` folded by Rust's
`*`, or a `without_selector` body as it is. -/
def gateTrees (source : CS) (gate : GateSpec) : List (Halo2.RichExpression F) :=
  gate.constraints.toList.map fun (_, body) => if gate.raw then rustTree source body else
    Halo2.RichExpression.foldMul (source.rich (.var (.selector gate.selector))) (rustTree source body)

/-- Every tree the expression counts read: each gate polynomial (marked `true`), then each
additive-gate constraint and each lookup's selector, input and table expressions. -/
def countedTrees (source : CS) : List (Bool × Halo2.RichExpression F) :=
  let gates := source.gates.toList.flatMap fun gate => (gateTrees source gate).map (true, ·)
  let others := source.trashcans.toList.flatMap (fun gate => gate.constraints.toList.map (·.2)) ++
    source.lookups.toList.flatMap fun lookup =>
      lookup.selector :: lookup.inputs.toList.flatMap Array.toList ++ lookup.table.toList
  gates ++ others.map fun expression => (false, rustTree source expression)

/-- Derived from the submitted configuration, with selectors represented as the
backend's fixed columns. The fixedColumns coordinate also includes one
preprocessed permutation polynomial per equality-enabled column, matching the
upstream cost model's convention. No candidate-supplied resource counts are consulted. -/
def measure (source : CS) (k : Nat) : Vector :=
  let source := source.finalize
  let degree := source.degree
  let width := degree - 2
  { domainRows := 2 ^ k
    adviceColumns := source.numAdvice
    fixedColumns := source.numFixed + source.permutation.size
    quotientChunks := degree - 1
    lookupArguments := source.lookups.size
    lookupHelpers := (source.lookups.toList.map (·.numChunks degree)).sum
    lookupTupleCells := (source.lookups.toList.map fun lookup =>
      lookup.table.size + (lookup.inputs.toList.map Array.size).sum).sum
    permutationProducts := source.permutation.size ⌈/⌉ width
    additiveArguments := source.trashcans.size
    expressionOps := ((countedTrees source).map (arithmeticOps ·.2)).sum }

end Challenge.MidnightSHA256Pareto.Resources
