import Midnight.SHA256.Semantics.Formal
import Midnight.Keygen.Configure

/-! The fixed statement: the circuit outputs the SHA-256 digest of a private 24-byte message. The
assumptions and spec are fixed here, so a candidate cannot redefine the relation; the contract
publishes the output on instance column 1. The candidate declares where the message sits
(`InputCells`); the extractor reads exactly those cells. -/
namespace Challenge.Instances.MidnightSHA256Pareto.Interface
open Halo2 Midnight Midnight.SHA256.Semantics

/-- The message is private, so there is no circuit input. -/
abbrev Input : TypeMap := unit
/-- The 32 digest bytes. -/
abbrev Output : TypeMap := fields 32
/-- The private message. -/
abbrev Witness : TypeMap := fun _ => SHA256.Spec.Message

/-- Where message byte `i` sits, with the region index counted from the circuit's first region.
Completeness already makes each cell one the circuit assigns from the message, and soundness one
the constraints determine; `Copyable` adds that a host circuit can copy it in. -/
abbrev InputCells := Fin 24 → Cell

/-- The cell `cell` declares when the circuit starts at region `self`. -/
def InputCells.locate (self : RegionIndex) (cell : Cell) : Cell :=
  { cell with regionIndex := self + cell.regionIndex }

/-- A host can wire the input only to advice cells in equality-enabled columns. -/
def Copyable (source : Keygen.CS) (cells : InputCells) : Prop :=
  ∀ i, (cells i).column.kind = .advice ∧ (cells i).column ∈ source.permutation.toList

/-- The message from the declared cells. -/
def extract (cells : InputCells) (_ : Var Input F) (self : RegionIndex)
    (env : Placed Environment F) : Witness F :=
  Vector.ofFn fun i => ((InputCells.locate self (cells i)).eval env.place env.env).val

/-- Only Rust's usable-row count may be assumed; tables and wrapping must come from constraints. -/
def EnvAssumptions (usableRows : Nat) (env : Placed Environment F) : Prop :=
  env.env.usableRows = usableRows

def Assumptions (_ : Value Input F) : Prop := True

/-- The message is bytes and the output is its SHA-256. -/
def Spec (_ : Value Input F) (digest : Value Output F) (message : Witness F) : Prop :=
  SHA256.Spec.Bytes message ∧ SHA256.Spec.digest message = digest.map ZMod.val

/-- The honest prover holds a byte message. -/
def ProverAssumptions (_ : ProverValue Input F) (_ : Witness F) (hint : ProverHint F) : Prop :=
  SHA256.Spec.Bytes (Preimage.hintMessage hint)

/-- The extracted message is the prover's own. -/
def ProverSpec (_ : ProverValue Input F) (_ : ProverValue Output F) (message : Witness F)
    (hint : ProverHint F) : Prop :=
  message = Preimage.hintMessage hint

end Challenge.Instances.MidnightSHA256Pareto.Interface
