import Midnight.SHA256.Semantics.Formal

/-! The fixed statement: the circuit outputs the SHA-256 digest of a private 24-byte message. The
extractor, assumptions and spec are fixed here, so a candidate cannot redefine the relation; the
contract publishes the output on instance column 1. -/
namespace Challenge.Instances.MidnightSHA256Pareto.Interface
open Halo2 Midnight Midnight.SHA256.Semantics

/-- The message is private, so there is no circuit input. -/
abbrev Input : TypeMap := unit
/-- The 32 digest bytes. -/
abbrev Output : TypeMap := fields 32
/-- The private message. -/
abbrev Witness : TypeMap := fun _ => SHA256.Spec.Message

/-- The message from the cells the native circuit assigns it, whatever circuit is submitted. -/
def extract (_ : Var Input F) (region : RegionIndex) (env : Placed Environment F) : Witness F :=
  Preimage.extractedMessage region env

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
