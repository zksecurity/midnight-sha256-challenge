import Challenge.MidnightSHA256Pareto.Rust
import Challenge.Instances.MidnightSHA256MultiBlock.Interface

/-! What Rust's keygen and prover make of a 134-byte candidate. Everything but the message is the
24-byte board's (`MidnightSHA256Pareto.Rust`): candidates, placement, `Satisfied`, exportability.
Only the prover's initial environment and the every-row obligation read the message. -/
namespace Challenge.MidnightSHA256MultiBlock.Rust
open Halo2 Midnight Midnight.SHA256.MultiBlock
open Challenge.MidnightSHA256Pareto.Rust

abbrev Message := Spec.Message

/-- The 24-byte board's initial environment with the 134-byte digest on instance column 1 and
the 134-byte message in the hint. -/
def initial (candidate : Candidate) (message : Message) : ProverEnvironment F where
  get column row := match column.kind with
    | .instance => if column.index = 1 ∧ 0 ≤ row ∧ row.toNat < 32 then
        ((Spec.digest message).toArray[row.toNat]! : F) else 0
    | _ => (MidnightSHA256Pareto.Rust.initial candidate default).get column row
  usableRows := usableRows candidate
  hint := Preimage.hintFor message

def generated (candidate : Candidate) (message : Message) : ProverEnvironment F :=
  Execute.run (place candidate) (assignments candidate) (initial candidate message)

/-- Rust's every-row meaning that no Clean operation states, owed for every honest witness. -/
def RowsHold (candidate : Candidate) : Prop :=
  ∀ (env : ProverEnvironment F), env.usableRows = usableRows candidate →
    Spec.Bytes (Preimage.hintMessage env.hint) →
    SHA256.Semantics.Preimage.publicDigest env.toEnvironment =
      Spec.digest (Preimage.hintMessage env.hint) →
    ExtendsWitnesses (place candidate) env (operations candidate) 0 →
    Constraints (place candidate) env.toEnvironment (operations candidate) 0 →
    Chips.CertifiedCircuit.RowGatesHold candidate.source (operations candidate) candidate.k
        env.toEnvironment ∧
      Chips.CertifiedCircuit.RowLookupsHold candidate.source (operations candidate) candidate.k
        env.toEnvironment

end Challenge.MidnightSHA256MultiBlock.Rust
