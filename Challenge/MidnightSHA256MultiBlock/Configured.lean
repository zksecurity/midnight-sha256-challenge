import Challenge.MidnightSHA256Pareto.Configured
import Challenge.MidnightSHA256MultiBlock.Rust

/-! The multi-block contract at message length `n`, the 24-byte board's
(`MidnightSHA256Pareto.Configured`) at the longer message: a candidate is a Clean configure/synthesize pair with Rust's `k`, floor planner and its
declared message cells, published by the same `publish`. `Checked` keeps every field of the 24-byte
`Checked`, with the `n`-byte relation and `RowsHold`; the other Rust obligations (`Admitted`,
`Exportable`, the resource measure) do not read the message and are that board's. -/
namespace Challenge.MidnightSHA256MultiBlock.Configured
open Halo2 Midnight Midnight.SHA256.MultiBlock
open Challenge.Instances.MidnightSHA256MultiBlock
open Challenge.MidnightSHA256Pareto.Configured (publish cells values publish_constraints
  publish_witnesses eval_digest)

structure Candidate (n : Nat) where
  Config : Type
  configure : Unit → Configure F Config
  synthesize : Config → Var Interface.Input F → Circuit F (Var Interface.Output F)
  k : Nat
  planner : MidnightSHA256Pareto.Rust.Planner := .simple
  /-- Where the synthesis assigns the `n` message bytes; the extractor reads these cells. -/
  inputCells : Interface.InputCells n

variable {n : Nat}

/-- Rust configures an empty constraint system and synthesizes with the config that returns. -/
def Candidate.config (c : Candidate n) : c.Config := ((c.configure ()).run {}).1

/-- Rust discards the config value; the key depends only on what the program registers. -/
def Candidate.program (c : Candidate n) : Configure F Unit :=
  ⟨fun counts => ((), ((c.configure ()).plan counts).2)⟩

/-- What Rust synthesizes: the candidate's synthesis at `config`, published. -/
def Candidate.circuit (c : Candidate n) : Circuit F Unit := publish (c.synthesize c.config ())

/-- The Rust circuit, compiled as on the 24-byte board. -/
def Candidate.compiled (c : Candidate n) : MidnightSHA256Pareto.Rust.Candidate where
  source := Backend.compile c.program
  k := c.k
  circuit := c.circuit
  planner := c.planner

/-- The message the declared cells hold in Rust's circuit at its placement. -/
def Candidate.message (c : Candidate n) (env : Environment F) : Spec.Message n :=
  Interface.extract c.inputCells () 0 ⟨MidnightSHA256Pareto.Rust.place c.compiled, env⟩

theorem Candidate.config_eq_output (c : Candidate n) :
    c.config = (c.configure ()).output {} := by
  unfold Candidate.config
  rw [Configure.run_fst, ConfigureCounts.ofConstraintSystem_empty]

/-- As on the 24-byte board: no caller keygen requirement or advice-column precondition. -/
def Closed (c : Candidate n)
    (elaborated : ElaboratedCircuit F Unit c.Config Interface.Input Interface.Output
      c.configure c.synthesize) : Prop :=
  (∃ hconfig : elaborated.keygenRequirements.configLawful (),
    elaborated.keygenRequirements.inputCells () hconfig () = [] ∧
    elaborated.keygenRequirements.readCells () hconfig () = [] ∧
    elaborated.keygenRequirements.readRelativeCells () hconfig () = [] ∧
    elaborated.keygenRequirements.readOffsetCells () hconfig 0 0 () = []) ∧
  elaborated.adviceColumnRequirements c.config

structure Checked (c : Candidate n)
    (elaborated : ElaboratedCircuit F Unit c.Config Interface.Input Interface.Output
      c.configure c.synthesize)
    (claim : MidnightSHA256Pareto.RowResources.Vector) : Prop where
  soundness : FormalCircuit.Soundness (elaborated := elaborated) c.configure c.synthesize c.config
    (Interface.extract c.inputCells)
    (Interface.EnvAssumptions (MidnightSHA256Pareto.Rust.usableRows c.compiled))
    Interface.Assumptions (Interface.Spec n)
  completeness : FormalCircuit.Completeness (elaborated := elaborated) c.configure c.synthesize
    c.config (Interface.extract c.inputCells)
    (Interface.EnvAssumptions (MidnightSHA256Pareto.Rust.usableRows c.compiled))
    Interface.Assumptions (Interface.ProverAssumptions n) (Interface.ProverSpec n)
  mainCost : MidnightSHA256Pareto.RowResources.measure c.compiled = claim
  admitted : MidnightSHA256Pareto.Admitted c.compiled
  rowsHold : Rust.RowsHold n c.compiled
  exportable : MidnightSHA256Pareto.Rust.Exportable c.compiled
  copyable : Interface.Copyable c.compiled.source c.inputCells
  closed : Closed c elaborated := by exact ⟨⟨⟨⟩, rfl, rfl, rfl, rfl⟩, trivial⟩

/-! ## What `Checked` gives -/

/-- Instance column 1 holds the output exactly when the copies hold. -/
private theorem public_iff (env : Placed Environment F) (digest : Var Interface.Output F)
    (message : Spec.Message n)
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
theorem Checked.sound {c : Candidate n} {e} {claim : MidnightSHA256Pareto.RowResources.Vector} (h : Checked c e claim)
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
theorem Checked.complete {c : Candidate n} {e} {claim : MidnightSHA256Pareto.RowResources.Vector}
    (h : Checked c e claim) (env : ProverEnvironment F)
    (rows : env.usableRows = MidnightSHA256Pareto.Rust.usableRows c.compiled)
    (bytes : Spec.Bytes (Preimage.hintMessage n env.hint))
    (digest : SHA256.Semantics.Preimage.publicDigest env.toEnvironment =
      Spec.digest (Preimage.hintMessage n env.hint))
    (witnesses : ExtendsWitnesses (MidnightSHA256Pareto.Rust.place c.compiled) env
      (MidnightSHA256Pareto.Rust.operations c.compiled) 0) :
    Constraints (MidnightSHA256Pareto.Rust.place c.compiled) env.toEnvironment
        (MidnightSHA256Pareto.Rust.operations c.compiled) 0 ∧
      c.message env.toEnvironment = Preimage.hintMessage n env.hint := by
  have own := (publish_witnesses (MidnightSHA256Pareto.Rust.place c.compiled)
    (c.synthesize c.config ()) env 0).mp witnesses
  obtain ⟨constraints, extracted⟩ :=
    h.completeness 0 ⟨MidnightSHA256Pareto.Rust.place c.compiled, env⟩ () own rows trivial bytes
  have extracted' : c.message env.toEnvironment = Preimage.hintMessage n env.hint := extracted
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
        Preimage.hintMessage n env.hint from extracted']
      exact digest)
  exact ⟨(publish_constraints (MidnightSHA256Pareto.Rust.place c.compiled)
    (c.synthesize c.config ()) env.toEnvironment 0).mpr ⟨constraints', copies⟩, extracted'⟩

/-- Constructive witness generation derived automatically from `elaborated`'s read provenance,
per-region advice-write consistency, fixed-write lawfulness, and Rust's planner disjointness. -/
theorem Checked.generates {c : Candidate n} {e} {claim : MidnightSHA256Pareto.RowResources.Vector}
    (h : Checked c e claim) (message : Spec.Message n) :
    ExtendsWitnesses (MidnightSHA256Pareto.Rust.place c.compiled) (Rust.generated c.compiled message)
      (MidnightSHA256Pareto.Rust.operations c.compiled) 0 := by
  have hcfg : c.config = (c.configure ()).output {} := c.config_eq_output
  obtain ⟨⟨hconfig, hinput, hread, hrel, hoff⟩, hadviceCol⟩ := h.closed
  have hconsumed : ((c.synthesize c.config ()).operations 0).ConsumedCellsAssigned 0 [] := by
    have hc := e.consumedCellsAssigned () {} hconfig () 0
    simp only [KeygenRequirements.readRelativeCellsAt, hinput, hread, hrel, hoff,
      List.map_nil, List.append_nil] at hc
    rwa [hcfg]
  have hadviceCons : ((c.synthesize c.config ()).operations 0).AdviceWritesConsistent := by
    have hadv : e.adviceColumnRequirements ((c.configure ()).output {}) := hcfg ▸ hadviceCol
    have ha := e.adviceWritesConsistent () {} hconfig hadv () 0
    rwa [hcfg]
  have hmainFixed : ((c.synthesize c.config ()).operations 0).FixedWritesLawful [] := by
    have hf := (e.fixedWritesLawful () {} hconfig () 0).mono_constantColumns
      (fun _ hm => (List.not_mem_nil hm).elim)
    rwa [hcfg]
  have hpubFixed : (MidnightSHA256Pareto.Rust.operations c.compiled).FixedWritesLawful [] :=
    MidnightSHA256Pareto.Configured.publish_fixedWritesLawful (c.synthesize c.config ()) 0 hmainFixed
  have hassignEq : Operations.assignments (MidnightSHA256Pareto.Rust.place c.compiled) (MidnightSHA256Pareto.Rust.operations c.compiled) 0 =
      Operations.assignments (MidnightSHA256Pareto.Rust.place c.compiled) ((c.synthesize c.config ()).operations 0) 0 :=
    MidnightSHA256Pareto.Configured.publish_assignments (MidnightSHA256Pareto.Rust.place c.compiled) (c.synthesize c.config ()) 0
  have hcomp : (MidnightSHA256Pareto.Rust.operations c.compiled).ComputableWitnesses
      (MidnightSHA256Pareto.Rust.place c.compiled) Determined.nonAdvice 0 := by
    change Assignments.ComputableWitnesses (MidnightSHA256Pareto.Rust.place c.compiled) Determined.nonAdvice _
    rw [hassignEq]
    exact Operations.computableWitnesses_of_consumedCellsAssigned
      (MidnightSHA256Pareto.Rust.place c.compiled) ((c.synthesize c.config ()).operations 0) hconsumed
  have hdisjointMain : FloorPlanner.SharedColumnIntervalsDisjoint
      (FloorPlanner.measureRegions ((c.synthesize c.config ()).operations 0))
      (MidnightSHA256Pareto.Rust.starts c.compiled) := by
    have hd := MidnightSHA256Pareto.Rust.starts_sharedColumnIntervalsDisjoint c.compiled
    change FloorPlanner.SharedColumnIntervalsDisjoint
      (FloorPlanner.measureRegions ((publish (c.synthesize c.config ())).operations 0))
      (MidnightSHA256Pareto.Rust.starts c.compiled) at hd
    rwa [MidnightSHA256Pareto.Configured.publish_measureRegions] at hd
  have hcons : (MidnightSHA256Pareto.Rust.operations c.compiled).WritesConsistent
      (MidnightSHA256Pareto.Rust.place c.compiled) Determined.nonAdvice 0 := by
    change Assignments.WritesConsistent (MidnightSHA256Pareto.Rust.place c.compiled) Determined.nonAdvice _
    rw [hassignEq, MidnightSHA256Pareto.Rust.place_eq_getD c.compiled]
    apply Operations.writesConsistent_of_adviceWritesConsistent
      (MidnightSHA256Pareto.Rust.starts c.compiled) ((c.synthesize c.config ()).operations 0) hadviceCons hdisjointMain
    intro a ha b hb hdest hkind env
    have ha' : a ∈ MidnightSHA256Pareto.Rust.assignments c.compiled := by
      unfold MidnightSHA256Pareto.Rust.assignments
      rw [hassignEq, MidnightSHA256Pareto.Rust.place_eq_getD c.compiled]
      exact ha
    have hb' : b ∈ MidnightSHA256Pareto.Rust.assignments c.compiled := by
      unfold MidnightSHA256Pareto.Rust.assignments
      rw [hassignEq, MidnightSHA256Pareto.Rust.place_eq_getD c.compiled]
      exact hb
    have hagree := MidnightSHA256Pareto.Rust.fixed_assignments_agree c.compiled hpubFixed a ha' b hb' hdest hkind env
    rwa [MidnightSHA256Pareto.Rust.place_eq_getD c.compiled] at hagree
  exact (Execute.run_extendsWitnesses (MidnightSHA256Pareto.Rust.place c.compiled) 0 (MidnightSHA256Pareto.Rust.operations c.compiled)
    Determined.nonAdvice (Rust.initial c.compiled message) hcomp hcons
    (MidnightSHA256Pareto.Rust.initialWith_fixed_agree c.compiled _ _ hpubFixed)
    (MidnightSHA256Pareto.Rust.initialWith_tablesLoaded c.compiled _ _ hpubFixed)
    ((MidnightSHA256Pareto.Rust.operations c.compiled).assignments_separate_tables (MidnightSHA256Pareto.Rust.place c.compiled) 0 [] hpubFixed)).2

/-- For the honest prover's tooling: from a byte message, the generated witness extends the
operations', satisfies Rust's circuit with its every-row meaning, holds the message in the declared
cells and publishes its digest. -/
theorem Checked.generated {c : Candidate n} {e} {claim : MidnightSHA256Pareto.RowResources.Vector}
    (h : Checked c e claim) (message : Spec.Message n) (bytes : Spec.Bytes message) :
    let env := Rust.generated c.compiled message
    ExtendsWitnesses (MidnightSHA256Pareto.Rust.place c.compiled) env
        (MidnightSHA256Pareto.Rust.operations c.compiled) 0 ∧
      MidnightSHA256Pareto.Rust.Satisfied c.compiled env.toEnvironment ∧
      c.message env.toEnvironment = message ∧
      SHA256.Semantics.Preimage.publicDigest env.toEnvironment = Spec.digest message := by
  intro env
  have witnesses := h.generates message
  have hint : Preimage.hintMessage n env.hint = message := by
    simp only [env, Rust.generated, MidnightSHA256Pareto.Rust.generatedWith,
      Halo2.Execute.run_hint, MidnightSHA256Pareto.Rust.initialWith]
    exact Preimage.hintFor_message message bytes
  have rows : env.usableRows = MidnightSHA256Pareto.Rust.usableRows c.compiled := by
    simp only [env, Rust.generated, MidnightSHA256Pareto.Rust.generatedWith,
      Halo2.Execute.run_usableRows, MidnightSHA256Pareto.Rust.initialWith]
  have digest : SHA256.Semantics.Preimage.publicDigest env.toEnvironment = Spec.digest message := by
    rw [← Rust.initial_publicDigest c.compiled message]
    unfold SHA256.Semantics.Preimage.publicDigest
    congr 1
    funext i
    exact congrArg ZMod.val (Halo2.Execute.run_instance (MidnightSHA256Pareto.Rust.place c.compiled)
      0 (MidnightSHA256Pareto.Rust.operations c.compiled) (Rust.initial c.compiled message) ⟨1⟩ i.val)
  have bytes' : Spec.Bytes (Preimage.hintMessage n env.hint) := by rw [hint]; exact bytes
  have digest' : SHA256.Semantics.Preimage.publicDigest env.toEnvironment =
      Spec.digest (Preimage.hintMessage n env.hint) := by rw [hint]; exact digest
  obtain ⟨constraints, extracted⟩ := h.complete env rows bytes' digest' witnesses
  refine ⟨witnesses, ?_, extracted.trans hint, digest⟩
  unfold MidnightSHA256Pareto.Rust.Satisfied Chips.CertifiedCircuit.Satisfied
  exact ⟨constraints, h.rowsHold env rows bytes' digest' witnesses constraints⟩

end Challenge.MidnightSHA256MultiBlock.Configured
