import Challenge.Instances.MidnightSHA256Pareto.Interface
import Midnight.SHA256.MultiBlock.Preimage

/-! The fixed statement for the multi-block boards, at message length `n`: the circuit outputs the
SHA-256 digest of a private `n`-byte message. The boards use 134 bytes, the length mainnet
`ZswapOutput` hashes, and 183 bytes, three blocks with no spare padding block. As on the 24-byte
board, the candidate declares where the message sits and the extractor reads exactly those cells;
the cell, row-count and assumption conventions are that board's. -/
namespace Challenge.Instances.MidnightSHA256MultiBlock.Interface
open Halo2 Midnight Midnight.SHA256.MultiBlock
open Challenge.Instances.MidnightSHA256Pareto.Interface (InputCells.locate)

/-- The message is private, so there is no circuit input. -/
abbrev Input : TypeMap := unit
/-- The 32 digest bytes. -/
abbrev Output : TypeMap := fields 32
/-- The private message. -/
abbrev Witness (n : Nat) : TypeMap := fun _ => Spec.Message n

/-- Where message byte `i` sits, region index counted from the circuit's first region. -/
abbrev InputCells (n : Nat) := Fin n → Cell

/-- A host can wire the input only to advice cells in equality-enabled columns. -/
def Copyable {n : Nat} (source : Keygen.CS) (cells : InputCells n) : Prop :=
  ∀ i, (cells i).column.kind = .advice ∧ (cells i).column ∈ source.permutation.toList

/-- The message from the declared cells. -/
def extract {n : Nat} (cells : InputCells n) (_ : Var Input F) (self : RegionIndex)
    (env : Placed Environment F) : Witness n F :=
  Vector.ofFn fun i => ((InputCells.locate self (cells i)).eval env.place env.env).val

/-- The 24-byte board's: only Rust's usable-row count may be assumed. -/
abbrev EnvAssumptions := MidnightSHA256Pareto.Interface.EnvAssumptions

def Assumptions (_ : Value Input F) : Prop := True

/-- The message is bytes and the output is its SHA-256. -/
def Spec (n : Nat) (_ : Value Input F) (digest : Value Output F) (message : Witness n F) : Prop :=
  Spec.Bytes message ∧ Spec.digest message = digest.map ZMod.val

/-- The honest prover holds a byte message. -/
def ProverAssumptions (n : Nat) (_ : ProverValue Input F) (_ : Witness n F) (hint : ProverHint F) :
    Prop :=
  Spec.Bytes (Preimage.hintMessage n hint)

/-- The extracted message is the prover's own. -/
def ProverSpec (n : Nat) (_ : ProverValue Input F) (_ : ProverValue Output F) (message : Witness n F)
    (hint : ProverHint F) : Prop :=
  message = Preimage.hintMessage n hint

end Challenge.Instances.MidnightSHA256MultiBlock.Interface
