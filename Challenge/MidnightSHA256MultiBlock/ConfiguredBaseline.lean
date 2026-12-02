import Challenge.MidnightSHA256MultiBlock.Configured
import Midnight.SHA256.Admission.Configuration
import Midnight.SHA256.Semantics.Formal

/-! The stock 134-byte SHA-256 circuit as a configured candidate: `Preimage.configure`, and the
data path and tables of `MultiBlock.Preimage.circuit` returning the digest cells. Soundness and
completeness come from the multi-block semantics; they hold for every elaborated structure whose
output is the synthesis's, so they do not wait on the structural facts that build one. -/
namespace Challenge.MidnightSHA256MultiBlock.ConfiguredBaseline
open Halo2 Midnight Midnight.SHA256 Midnight.SHA256.MultiBlock
open Challenge.Instances.MidnightSHA256MultiBlock Challenge.MidnightSHA256MultiBlock.Configured
open Challenge.MidnightSHA256Pareto.Configured (values cells eval_digest)

attribute [local irreducible] MultiBlock.WitnessCircuit.synthesize MultiBlock.WitnessCircuit.body
  MultiBlock.WitnessCircuit.preimageCircuit

/-! ## The circuit -/

/-- The digest cells of SHA-256's output array. -/
def digestOf (outputs : Array (AssignedCell F)) : Var Interface.Output F :=
  Vector.ofFn fun j : Fin 32 => outputs[j.val]!

/-- SHA-256's data path and its tables, returning the digest. -/
def main : Circuit F (Var Interface.Output F) := do
  let outputs ← MultiBlock.WitnessCircuit.synthesize Preimage.privatePrograms
  SHA256.Semantics.Preimage.tables
  return digestOf outputs

/-- As many empty regions as `main` has (1,932, measured in `scratch/Rows.lean`). -/
def blank : Circuit F (Var Interface.Output F) :=
  fun i => (Vector.ofFn fun _ => default, List.replicate 1932 (.region "" []), i + 1932)

/-- `main` from empty counts, where its absolute columns are configure's. -/
def synthesizeFrom (start : ConfigureCounts) (_ : Var Interface.Input F) :
    Circuit F (Var Interface.Output F) :=
  if start = {} then main else blank

theorem synthesizeFrom_empty (input : Var Interface.Input F) : synthesizeFrom {} input = main := by
  simp [synthesizeFrom]

theorem main_operations (self : RegionIndex) :
    main.operations self =
      (MultiBlock.WitnessCircuit.synthesize Preimage.privatePrograms).operations self ++
        SHA256.Semantics.Preimage.tables.operations
          (self + ((MultiBlock.WitnessCircuit.synthesize Preimage.privatePrograms).operations
            self).regionCount) := by
  rfl

theorem main_output (self : RegionIndex) :
    main.output self =
      digestOf ((MultiBlock.WitnessCircuit.synthesize Preimage.privatePrograms).output self) :=
  rfl

/-! ## The declared input -/

/-- Byte `i` in region `i`, advice column 1, row 0, where `assignBytes` puts it. -/
def inputCells : Interface.InputCells := fun i => Cell.of i.val 0 (⟨1⟩ : Column .advice)

/-- The declared cells read what the input regions hold. -/
theorem extract_inputCells (self : RegionIndex) (env : Placed Environment F) :
    Interface.extract inputCells () self env = Preimage.extractedMessage self env := by
  rw [Preimage.extractedMessage_cells]
  rfl

/-! ## The candidate -/

def candidate : Configured.Candidate :=
  { Config := ConfigureCounts, configure := SHA256.Semantics.Preimage.configure,
    synthesize := synthesizeFrom, k := 13, inputCells }

private theorem bind_plan {α β : Type} (p : Configure F α) (f : α → Configure F β)
    (counts : ConfigureCounts) :
    (p >>= f).plan counts =
      (((f (p.plan counts).1).plan ((p.plan counts).2.2.apply counts)).1,
        (p.plan counts).2.1.append
          ((f (p.plan counts).1).plan ((p.plan counts).2.2.apply counts)).2.1,
        (p.plan counts).2.2.append
          ((f (p.plan counts).1).plan ((p.plan counts).2.2.apply counts)).2.2) :=
  rfl

private theorem pure_plan {α : Type} (a : α) (counts : ConfigureCounts) :
    (pure a : Configure F α).plan counts = (a, {}, {}) :=
  rfl

private theorem startCounts_plan (counts : ConfigureCounts) :
    (SHA256.Semantics.Preimage.startCounts : Configure F ConfigureCounts).plan counts =
      (counts, {}, {}) :=
  rfl

private theorem countDelta_empty_append (delta : ConfigureCountDelta) :
    ({} : ConfigureCountDelta).append delta = delta := by
  cases delta
  simp [ConfigureCountDelta.append]

private theorem countDelta_append_empty (delta : ConfigureCountDelta) :
    delta.append ({} : ConfigureCountDelta) = delta := by
  cases delta
  simp [ConfigureCountDelta.append]

private theorem countDelta_empty_apply (counts : ConfigureCounts) :
    ({} : ConfigureCountDelta).apply counts = counts := by
  cases counts
  simp [ConfigureCountDelta.apply]

private theorem run_snd {α : Type} (p : Configure F α) (cs : ConstraintSystem F) :
    (p.run cs).2 =
      (p.plan (ConfigureCounts.ofConstraintSystem cs)).2.1.apply cs
        ((p.plan (ConfigureCounts.ofConstraintSystem cs)).2.2.apply
          (ConfigureCounts.ofConstraintSystem cs)) :=
  rfl

/-- The program registers what `Frontend.SHA256.configure` does. -/
theorem program_plan (counts : ConfigureCounts) :
    (candidate.program.plan counts).2 = (Frontend.SHA256.configure.plan counts).2 := by
  unfold Configured.Candidate.program candidate SHA256.Semantics.Preimage.configure
  dsimp only
  rw [bind_plan, startCounts_plan]
  dsimp only
  rw [countDelta_empty_apply, bind_plan]
  dsimp only
  rw [pure_plan]
  dsimp only
  rw [ConfigureDelta.empty_append, countDelta_empty_append, ConfigureDelta.append_empty,
    countDelta_append_empty]

/-- The source is the 24-byte board's: configure does not read the message length. -/
theorem source_eq : candidate.compiled.source = configured := by
  show Backend.compile candidate.program = _
  unfold configured Backend.compile
  rw [run_snd, run_snd, program_plan]

theorem config_eq : candidate.config = ({} : ConfigureCounts) := by
  show ((SHA256.Semantics.Preimage.configure ()).run {}).1 = _
  rw [Configure.run_fst, ConfigureCounts.ofConstraintSystem_empty]
  exact SHA256.Semantics.Preimage.configure_output () {}

theorem usable_eq : MidnightSHA256Pareto.Rust.usableRows candidate.compiled = 8183 := by
  unfold MidnightSHA256Pareto.Rust.usableRows
  rw [source_eq]
  exact SHA256.Admission.usableRows

theorem capacity {env : Environment F}
    (rows : env.usableRows = MidnightSHA256Pareto.Rust.usableRows candidate.compiled) :
    SHA256.Semantics.Preimage.Capacity env := by
  unfold SHA256.Semantics.Preimage.Capacity
  rw [SHA256.WitnessInitial.range_length, SHA256.WitnessInitial.spread_length, rows, usable_eq]
  decide

/-! ## Soundness and completeness -/

private theorem spec_of_values (env : Placed Environment F) (outputs : Array (AssignedCell F))
    (message : MultiBlock.Spec.Message)
    (value : SHA256.Semantics.Digest.values env outputs = (MultiBlock.Spec.digest message).toArray) :
    MultiBlock.Spec.digest message = (values (eval env (digestOf outputs))).map ZMod.val := by
  have size : outputs.size = 32 := by
    simpa [SHA256.Semantics.Digest.values] using congrArg Array.size value
  apply Vector.ext
  intro j h
  rw [Vector.getElem_map, eval_digest env _ j h]
  have at_j := congrArg (fun xs : Array Nat => xs[j]!) value
  simp only [SHA256.Semantics.Digest.values] at at_j
  rw [getElem!_pos _ j (by simpa [size] using h), getElem!_pos _ j (by simpa using h),
    Array.getElem_map, Vector.getElem_toArray] at at_j
  rw [← at_j]
  simp only [cells, digestOf, Vector.getElem_ofFn, SHA256.Semantics.PrepareCircuit.cellValue]
  rw [getElem!_pos outputs j (by omega)]

/-- The data path with its own tables: a byte message in the input regions, its SHA-256 out. -/
theorem main_sound (self : RegionIndex) (env : Placed Environment F)
    (capacity : SHA256.Semantics.Preimage.Capacity env.env)
    (satisfied : Constraints env.place env.env (main.operations self) self) :
    Interface.Spec () (eval env (main.output self)) (Preimage.extractedMessage self env) := by
  rw [main_operations, constraints_append] at satisfied
  obtain ⟨range, spread⟩ := SHA256.Semantics.Preimage.tables_sound _ env capacity satisfied.2
  have body := satisfied.1
  rw [Preimage.synthesize_operations] at body
  obtain ⟨bytes, value, _⟩ := Body.body_sound Preimage.privatePrograms [] self env range spread
    (SHA256.Semantics.Linear.cacheMeaning_nil env) body
  have value' : SHA256.Semantics.Digest.values env
      ((MultiBlock.WitnessCircuit.synthesize Preimage.privatePrograms).output self) =
      (MultiBlock.Spec.digest (Preimage.extractedMessage self env)).toArray := by
    rw [Preimage.synthesize_output]
    exact value
  exact ⟨bytes, spec_of_values env _ _ value'⟩

/-- Honest witnesses satisfy the data path and assign the hint's message. -/
theorem main_complete (self : RegionIndex) (env : Placed ProverEnvironment F)
    (capacity : SHA256.Semantics.Preimage.Capacity env.env.toEnvironment)
    (bytes : MultiBlock.Spec.Bytes (Preimage.hintMessage env.env.hint))
    (witnesses : ExtendsWitnesses env.place env.env (main.operations self) self) :
    Constraints env.place env.env.toEnvironment (main.operations self) self ∧
      Preimage.extractedMessage self env.toEnvironment = Preimage.hintMessage env.env.hint := by
  rw [main_operations, extendsWitnesses_append] at witnesses
  have loaded := SHA256.Semantics.Preimage.tables_complete _ env witnesses.2
  obtain ⟨range, spread⟩ :=
    SHA256.Semantics.Preimage.tables_sound _ env.toEnvironment capacity loaded
  have body := witnesses.1
  rw [Preimage.synthesize_operations] at body
  obtain ⟨satisfied, _, _⟩ := Body.body_complete Preimage.privatePrograms env range spread
    (Preimage.privatePrograms_honest env bytes) [] self
    (SHA256.Semantics.Linear.cacheMeaning_nil _) body
  have full : ExtendsWitnesses env.place env.env
      ((MultiBlock.WitnessCircuit.preimageCircuit Preimage.privatePrograms).operations self) self := by
    rw [Preimage.preimage_witnesses, Preimage.synthesize_lawful]
    exact ⟨body, witnesses.2⟩
  refine ⟨?_, Preimage.extractedMessage_honest self env capacity bytes full⟩
  rw [main_operations, constraints_append]
  refine ⟨?_, loaded⟩
  rw [Preimage.synthesize_operations]
  exact satisfied

/-- Soundness for every elaborated structure; Clean's `output` is the synthesis's. -/
theorem soundness (e : ElaboratedCircuit F Unit ConfigureCounts Interface.Input Interface.Output
      SHA256.Semantics.Preimage.configure synthesizeFrom) :
    FormalCircuit.Soundness (elaborated := e) candidate.configure candidate.synthesize
      candidate.config (Interface.extract inputCells)
      (Interface.EnvAssumptions (MidnightSHA256Pareto.Rust.usableRows candidate.compiled))
      Interface.Assumptions Interface.Spec := by
  intro i env input rows _ satisfied
  rw [show @ElaboratedCircuit.output _ _ _ _ _ _ _ _ candidate.configure candidate.synthesize e
    candidate.config input i = (candidate.synthesize candidate.config input).output i from
    e.output_eq _ _ _]
  change Constraints env.place env.env ((synthesizeFrom candidate.config input).operations i) i
    at satisfied
  change Interface.Spec _ (eval env ((synthesizeFrom candidate.config input).output i))
    (Interface.extract inputCells () i env)
  rw [config_eq, synthesizeFrom_empty] at satisfied ⊢
  rw [extract_inputCells]
  exact main_sound i env (capacity rows) satisfied

theorem completeness (e : ElaboratedCircuit F Unit ConfigureCounts Interface.Input
      Interface.Output SHA256.Semantics.Preimage.configure synthesizeFrom) :
    FormalCircuit.Completeness (elaborated := e) candidate.configure candidate.synthesize
      candidate.config (Interface.extract inputCells)
      (Interface.EnvAssumptions (MidnightSHA256Pareto.Rust.usableRows candidate.compiled))
      Interface.Assumptions Interface.ProverAssumptions Interface.ProverSpec := by
  intro i env input witnesses rows _ bytes
  rw [show @ElaboratedCircuit.output _ _ _ _ _ _ _ _ candidate.configure candidate.synthesize e
    candidate.config input i = (candidate.synthesize candidate.config input).output i from
    e.output_eq _ _ _]
  change ExtendsWitnesses env.place env.env
    ((synthesizeFrom candidate.config input).operations i) i at witnesses
  rw [config_eq, synthesizeFrom_empty] at witnesses
  obtain ⟨satisfied, extracted⟩ := main_complete i env (capacity rows) bytes witnesses
  refine ⟨?_, (extract_inputCells i env.toEnvironment).trans extracted⟩
  change Constraints env.place env.env.toEnvironment
    ((synthesizeFrom candidate.config input).operations i) i
  rw [config_eq, synthesizeFrom_empty]
  exact satisfied

/-! ## The declared cells are copyable -/

theorem copyable : Interface.Copyable candidate.compiled.source inputCells := by
  rw [source_eq]
  have column : (⟨.advice, 1⟩ : AnyColumn) ∈ configured.permutation.toList := by decide +kernel
  exact fun _ => ⟨rfl, column⟩

end Challenge.MidnightSHA256MultiBlock.ConfiguredBaseline
