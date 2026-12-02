import Challenge.Instances.MidnightSHA256Pareto.Interface
import Midnight.SHA256.MultiBlock.Preimage

/-! The fixed statement for the multi-block board: the circuit outputs the SHA-256 digest of a
private 134-byte message, the length mainnet `ZswapOutput` hashes (three blocks). As on the 24-byte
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
abbrev Witness : TypeMap := fun _ => Spec.Message

/-- Where message byte `i` sits, region index counted from the circuit's first region. -/
abbrev InputCells := Fin 134 → Cell

/-- A host can wire the input only to advice cells in equality-enabled columns. -/
def Copyable (source : Keygen.CS) (cells : InputCells) : Prop :=
  ∀ i, (cells i).column.kind = .advice ∧ (cells i).column ∈ source.permutation.toList

/-- The message from the declared cells. -/
def extract (cells : InputCells) (_ : Var Input F) (self : RegionIndex)
    (env : Placed Environment F) : Witness F :=
  Vector.ofFn fun i => ((InputCells.locate self (cells i)).eval env.place env.env).val

/-- The 24-byte board's: only Rust's usable-row count may be assumed. -/
abbrev EnvAssumptions := MidnightSHA256Pareto.Interface.EnvAssumptions

def Assumptions (_ : Value Input F) : Prop := True

/-- The message is bytes and the output is its SHA-256. -/
def Spec (_ : Value Input F) (digest : Value Output F) (message : Witness F) : Prop :=
  Spec.Bytes message ∧ Spec.digest message = digest.map ZMod.val

/-- The honest prover holds a byte message. -/
def ProverAssumptions (_ : ProverValue Input F) (_ : Witness F) (hint : ProverHint F) : Prop :=
  Spec.Bytes (Preimage.hintMessage hint)

/-- The extracted message is the prover's own. -/
def ProverSpec (_ : ProverValue Input F) (_ : ProverValue Output F) (message : Witness F)
    (hint : ProverHint F) : Prop :=
  message = Preimage.hintMessage hint

end Challenge.Instances.MidnightSHA256MultiBlock.Interface
