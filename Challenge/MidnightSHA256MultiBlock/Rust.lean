import Challenge.MidnightSHA256Pareto.Rust
import Challenge.Instances.MidnightSHA256MultiBlock.Interface

/-! What Rust's keygen and prover make of a 134-byte candidate. Everything but the message is the
24-byte board's (`MidnightSHA256Pareto.Rust`): candidates, placement, `Satisfied`, exportability.
Only the prover's initial environment and the every-row obligation read the message. -/
namespace Challenge.MidnightSHA256MultiBlock.Rust
open Halo2 Midnight Midnight.SHA256.MultiBlock
open Challenge.MidnightSHA256Pareto.Rust

abbrev Message := Spec.Message

/-- The 24-byte board's initial environment with the 134-byte digest and hint. -/
def initial (candidate : Candidate) (message : Message) : ProverEnvironment F :=
  initialWith candidate (Spec.digest message) (Preimage.hintFor message)

def generated (candidate : Candidate) (message : Message) : ProverEnvironment F :=
  generatedWith candidate (Spec.digest message) (Preimage.hintFor message)

/-- The initial environment publishes the message's digest. -/
theorem initial_publicDigest (candidate : Candidate) (message : Message) :
    SHA256.Semantics.Preimage.publicDigest (initial candidate message).toEnvironment =
      Spec.digest message := by
  unfold SHA256.Semantics.Preimage.publicDigest
  apply Vector.ext
  intro i hi
  have bound : (Spec.digest message)[i] < BLS12_381.scalarFieldSize :=
    (Spec.digest_byte_lt message ⟨i, hi⟩).trans (by norm_num [BLS12_381.scalarFieldSize])
  simp only [Vector.getElem_ofFn, initial, initialWith, Environment.inst, Column.toAny,
    Int.natCast_nonneg, Int.toNat_natCast, hi, and_self, ↓reduceIte]
  rw [getElem!_pos _ i (by simpa using hi), Vector.getElem_toArray, ZMod.val_natCast,
    Nat.mod_eq_of_lt bound]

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
