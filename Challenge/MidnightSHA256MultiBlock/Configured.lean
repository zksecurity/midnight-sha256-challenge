import Challenge.MidnightSHA256Pareto.Configured
import Challenge.MidnightSHA256MultiBlock.Rust

/-! The 134-byte contract, the 24-byte board's (`MidnightSHA256Pareto.Configured`) at the longer
message: a candidate is a Clean configure/synthesize pair with Rust's `k`, floor planner and its
declared message cells, published by the same `publish`. `Checked` keeps every field of the 24-byte
`Checked`, with the 134-byte relation and `RowsHold`; the other Rust obligations (`Admitted`,
`Exportable`, the resource measure) do not read the message and are that board's. -/
namespace Challenge.MidnightSHA256MultiBlock.Configured
open Halo2 Midnight Midnight.SHA256.MultiBlock
open Challenge.Instances.MidnightSHA256MultiBlock
open Challenge.MidnightSHA256Pareto.Configured (publish cells values publish_constraints
  publish_witnesses eval_digest)

structure Candidate where
  Config : Type
  configure : Unit → Configure F Config
  synthesize : Config → Var Interface.Input F → Circuit F (Var Interface.Output F)
  k : Nat
  planner : MidnightSHA256Pareto.Rust.Planner := .simple
  /-- Where the synthesis assigns the 134 message bytes; the extractor reads these cells. -/
  inputCells : Interface.InputCells

/-- Rust configures an empty constraint system and synthesizes with the config that returns. -/
def Candidate.config (c : Candidate) : c.Config := ((c.configure ()).run {}).1

/-- Rust discards the config value; the key depends only on what the program registers. -/
def Candidate.program (c : Candidate) : Configure F Unit :=
  ⟨fun counts => ((), ((c.configure ()).plan counts).2)⟩

/-- What Rust synthesizes: the candidate's synthesis at `config`, published. -/
def Candidate.circuit (c : Candidate) : Circuit F Unit := publish (c.synthesize c.config ())

/-- The Rust circuit, compiled as on the 24-byte board. -/
def Candidate.compiled (c : Candidate) : MidnightSHA256Pareto.Rust.Candidate where
  source := Backend.compile c.program
  k := c.k
  circuit := c.circuit
  planner := c.planner

instance : Coe Candidate MidnightSHA256Pareto.Rust.Candidate := ⟨Candidate.compiled⟩

/-- The message the declared cells hold in Rust's circuit at its placement. -/
def Candidate.message (c : Candidate) (env : Environment F) : Spec.Message :=
  Interface.extract c.inputCells () 0 ⟨MidnightSHA256Pareto.Rust.place c.compiled, env⟩

theorem Candidate.config_eq_output (c : Candidate) :
    c.config = (c.configure ()).output {} := by
  unfold Candidate.config
  rw [Configure.run_fst, ConfigureCounts.ofConstraintSystem_empty]

/-- As on the 24-byte board: no caller keygen requirement or advice-column precondition. -/
def Closed (c : Candidate)
    (elaborated : ElaboratedCircuit F Unit c.Config Interface.Input Interface.Output
      c.configure c.synthesize) : Prop :=
  (∃ hconfig : elaborated.keygenRequirements.configLawful (),
    elaborated.keygenRequirements.inputCells () hconfig () = [] ∧
    elaborated.keygenRequirements.readCells () hconfig () = [] ∧
    elaborated.keygenRequirements.readRelativeCells () hconfig () = [] ∧
    elaborated.keygenRequirements.readOffsetCells () hconfig 0 0 () = []) ∧
  elaborated.adviceColumnRequirements c.config

structure Checked (c : Candidate)
    (elaborated : ElaboratedCircuit F Unit c.Config Interface.Input Interface.Output
      c.configure c.synthesize)
    (claim : MidnightSHA256Pareto.RowResources.Vector) : Prop where
  soundness : FormalCircuit.Soundness (elaborated := elaborated) c.configure c.synthesize c.config
    (Interface.extract c.inputCells)
    (Interface.EnvAssumptions (MidnightSHA256Pareto.Rust.usableRows c.compiled))
    Interface.Assumptions Interface.Spec
  completeness : FormalCircuit.Completeness (elaborated := elaborated) c.configure c.synthesize
    c.config (Interface.extract c.inputCells)
    (Interface.EnvAssumptions (MidnightSHA256Pareto.Rust.usableRows c.compiled))
    Interface.Assumptions Interface.ProverAssumptions Interface.ProverSpec
  mainCost : MidnightSHA256Pareto.RowResources.measure c.compiled = claim
  admitted : MidnightSHA256Pareto.Admitted c.compiled
  rowsHold : Rust.RowsHold c.compiled
  exportable : MidnightSHA256Pareto.Rust.Exportable c.compiled
  copyable : Interface.Copyable c.compiled.source c.inputCells
  closed : Closed c elaborated := by exact ⟨⟨⟨⟩, rfl, rfl, rfl, rfl⟩, trivial⟩

/-! ## What `Checked` gives -/

/-- Instance column 1 holds the output exactly when the copies hold. -/
private theorem public_iff (env : Placed Environment F) (digest : Var Interface.Output F)
    (message : Spec.Message)
    (spec : Spec.digest message = (values (eval env digest)).map ZMod.val) :
    SHA256.Semantics.Preimage.publicDigest env.env = Spec.digest message ↔
      ∀ (j : Nat) (h : j < 32),
        (cells digest)[j].eval env.place env.env = env.env.inst ⟨1⟩ j := by
  have value (j : Nat) (h : j < 32) :
      (Spec.digest message)[j] = ((cells digest)[j].eval env.place env.env).val := by
    rw [spec, Vector.getElem_map, eval_digest env digest j h]
  have published (j : Nat) (h : j < 32) :
      (SHA256.Semantics.Preimage.publicDigest env.env)[j] = (env.env.inst ⟨1⟩ j).val := by
    simp only [SHA256.Semantics.Preimage.publicDigest, Vector.getElem_ofFn]
  constructor
  · intro same j h
    have at_j := (published j h).symm.trans ((congrArg (·[j]) same).trans (value j h))
    exact (ZMod.val_injective _ at_j).symm
  · intro copies
    apply Vector.ext
    intro j h
    rw [published j h, value j h, copies j h]

/-- For the verifier: Rust's circuit at its placement holds only if instance column 1 carries the
SHA-256 of the byte message in the cells the candidate declares. -/
theorem Checked.sound {c : Candidate} {e} {claim : MidnightSHA256Pareto.RowResources.Vector} (h : Checked c e claim)
    (env : Environment F) (rows : env.usableRows = MidnightSHA256Pareto.Rust.usableRows c.compiled)
    (constraints : Constraints (MidnightSHA256Pareto.Rust.place c.compiled) env
      (MidnightSHA256Pareto.Rust.operations c.compiled) 0) :
    Spec.Bytes (c.message env) ∧
      SHA256.Semantics.Preimage.publicDigest env = Spec.digest (c.message env) := by
  obtain ⟨own, copies⟩ := (publish_constraints (MidnightSHA256Pareto.Rust.place c.compiled)
    (c.synthesize c.config ()) env 0).mp constraints
  have spec := h.soundness 0 ⟨MidnightSHA256Pareto.Rust.place c.compiled, env⟩ () rows trivial own
  rw [e.output_eq] at spec
  obtain ⟨bytes, value⟩ := spec
  exact ⟨bytes, (public_iff ⟨MidnightSHA256Pareto.Rust.place c.compiled, env⟩ _ _ value).mpr copies⟩

/-- For the honest prover: from a byte message whose digest is on instance column 1, its witness
satisfies Clean's constraints of Rust's circuit, and the declared cells hold its message. -/
theorem Checked.complete {c : Candidate} {e} {claim : MidnightSHA256Pareto.RowResources.Vector}
    (h : Checked c e claim) (env : ProverEnvironment F)
    (rows : env.usableRows = MidnightSHA256Pareto.Rust.usableRows c.compiled)
    (bytes : Spec.Bytes (Preimage.hintMessage env.hint))
    (digest : SHA256.Semantics.Preimage.publicDigest env.toEnvironment =
      Spec.digest (Preimage.hintMessage env.hint))
    (witnesses : ExtendsWitnesses (MidnightSHA256Pareto.Rust.place c.compiled) env
      (MidnightSHA256Pareto.Rust.operations c.compiled) 0) :
    Constraints (MidnightSHA256Pareto.Rust.place c.compiled) env.toEnvironment
        (MidnightSHA256Pareto.Rust.operations c.compiled) 0 ∧
      c.message env.toEnvironment = Preimage.hintMessage env.hint := by
  have own := (publish_witnesses (MidnightSHA256Pareto.Rust.place c.compiled)
    (c.synthesize c.config ()) env 0).mp witnesses
  obtain ⟨constraints, extracted⟩ :=
    h.completeness 0 ⟨MidnightSHA256Pareto.Rust.place c.compiled, env⟩ () own rows trivial bytes
  have extracted' : c.message env.toEnvironment = Preimage.hintMessage env.hint := extracted
  have constraints' : Constraints (MidnightSHA256Pareto.Rust.place c.compiled) env.toEnvironment
      ((c.synthesize c.config ()).operations 0) 0 := constraints
  have spec := h.soundness 0 ⟨MidnightSHA256Pareto.Rust.place c.compiled, env.toEnvironment⟩ ()
    rows trivial constraints'
  rw [e.output_eq] at spec
  obtain ⟨_, value⟩ := spec
  have copies := (public_iff ⟨MidnightSHA256Pareto.Rust.place c.compiled, env.toEnvironment⟩
    _ _ value).mp (by
      rw [show Interface.extract c.inputCells () 0
          ⟨MidnightSHA256Pareto.Rust.place c.compiled, env.toEnvironment⟩ =
        Preimage.hintMessage env.hint from extracted']
      exact digest)
  exact ⟨(publish_constraints (MidnightSHA256Pareto.Rust.place c.compiled)
    (c.synthesize c.config ()) env.toEnvironment 0).mpr ⟨constraints', copies⟩, extracted'⟩

end Challenge.MidnightSHA256MultiBlock.Configured
