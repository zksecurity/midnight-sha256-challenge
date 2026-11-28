import Challenge.MidnightSHA256Pareto.ConfiguredBaseline

/-! The baseline's proofs for a candidate that configures something after SHA-256 (`extra`) but
synthesizes the same circuit. Clean's statements carry over, as synthesis and the config are
unchanged; Rust's obligations carry over for a source with the baseline's stream, placement and
usable rows, given that source's own every-row meaning. -/
namespace BaselineTransfer
open Halo2 Midnight Midnight.Chips Midnight.SHA256 Midnight.SHA256.Semantics
open Challenge.MidnightSHA256Pareto Challenge.MidnightSHA256Pareto.Rust
open Challenge.Instances.MidnightSHA256Pareto

-- Without these, elaborating a statement about the baseline's stream evaluates it.
attribute [local irreducible] configured cleanGates cleanLookups Synthesis.operations
  Synthesis.schedule Preimage.assertion Preimage.circuit WitnessCircuit.preimageCircuit
  ConfiguredBaseline.main WitnessCircuit.synthesize WitnessCircuit.body

section Extend
variable {K : Type} {C : Type}

/-- `configure`, then `extra`, returning `configure`'s config. -/
def extend (configure : Unit → Configure K C) (extra : Configure K Unit) (u : Unit) :
    Configure K C :=
  configure u >>= fun config => extra >>= fun _ => pure config

theorem output_extend (configure : Unit → Configure K C) (extra : Configure K Unit) (u : Unit)
    (counts : ConfigureCounts) :
    (extend configure extra u).output counts = (configure u).output counts :=
  rfl

theorem delta_extend (configure : Unit → Configure K C) (extra : Configure K Unit) (u : Unit)
    (counts : ConfigureCounts) :
    (extend configure extra u).delta counts =
      ((configure u).delta counts).append
        ((extra.delta ((configure u).finalCounts counts)).append {}) :=
  rfl

theorem mem_fixedColumns_extend {configure : Unit → Configure K C} {extra : Configure K Unit}
    {u : Unit} {counts : ConfigureCounts} {column : Column .fixed}
    (h : column ∈ (configure u).fixedColumns counts) :
    column ∈ (extend configure extra u).fixedColumns counts := by
  unfold extend
  rw [Configure.fixedColumns_bind]
  exact List.mem_append_left _ h

private theorem mem_left {α : Type} {r a : List α} (b : List α) {x : α} (h : x ∈ r ++ a) :
    x ∈ r ++ (a ++ b) := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_append_left _ h)

private theorem mem_mid {α : Type} {r a c : List α} (b : List α) {x : α}
    (h : x ∈ r ++ a ++ c) : x ∈ r ++ (a ++ b) ++ c := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ (mem_left b h)
  · exact List.mem_append_right _ h

/-- Metadata read off a program's own delta, requiring what it states. -/
@[instance_reducible] def info [FiniteField K] {α : Type} (program : Configure K α) :
    ElaboratedConfigure program where
  constraintDegree counts := (program.delta counts).constraintDegree
  constraintDegree_eq _ := rfl
  instanceQueries counts := (program.delta counts).instanceQueries
  instanceQueries_eq _ := rfl
  selectorRequirements counts :=
    (program.delta counts).SelectorsAllocated (program.finalCounts counts).numSelectors ∧
      (program.delta counts).LookupSelectorsCompatible
  selectorsAllocated _ h := h.1
  lookupSelectorsCompatible _ h := h.2

/-- `e` carried to `extend configure extra`: synthesis reads only what `configure` registered,
which the extension keeps, and `extra` adds no constants. -/
@[instance_reducible] def elaborated [FiniteField K] {I O : TypeMap} [CircuitType I] [CircuitType O]
    {configure : Unit → Configure K C} {synthesize : C → Var I K → Circuit K (Var O K)}
    (e : ElaboratedCircuit K Unit C I O configure synthesize) (extra : Configure K Unit)
    (constants : ∀ counts, (extra.delta counts).constants = []) :
    ElaboratedCircuit K Unit C I O (extend configure extra) synthesize where
  configureInfo u :=
    ElaboratedConfigure.bind (configure u) (fun config => extra >>= fun _ => pure config)
      (programElaborated := e.configureInfo u)
      (nextElaborated := fun config => ElaboratedConfigure.bind extra (fun _ => pure config)
        (programElaborated := info extra)
        (nextElaborated := fun _ => ElaboratedConfigure.pure config))
  keygenRequirements := e.keygenRequirements
  registered := by
    intro u counts hconfig input i
    dsimp only
    refine Operations.KeygenRegistered.mono (e.registered u counts hconfig input i) ?_ ?_ ?_ ?_
    · intro _ h
      rw [delta_extend]
      exact mem_left _ h
    · intro _ h
      rw [delta_extend]
      exact mem_left _ h
    · intro _ h
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (mem_fixedColumns_extend h)
    · intro _ h
      rw [delta_extend]
      exact mem_mid _ h
  copyCellsAssigned := by
    intro u counts hconfig input i
    exact e.copyCellsAssigned u counts hconfig input i
  fixedWritesLawful := by
    intro u counts hconfig input i
    dsimp only
    rw [delta_extend, ConfigureDelta.append_empty, ConfigureDelta.append_constants, constants,
      List.append_nil]
    exact e.fixedWritesLawful u counts hconfig input i
  lookupActivationsWellFormed := e.lookupActivationsWellFormed
  lookupSelectorAssignmentsAgree_of_registered := by
    intro u counts hconfig input i
    dsimp only
    intro _
    exact e.lookupSelectorAssignmentsAgree_of_registered u counts hconfig input i
      (e.registered u counts hconfig input i)
  lookupSelectorAnchorRequirements := e.lookupSelectorAnchorRequirements
  lookupSelectorsAnchoredBy_of_registered := by
    intro u counts hconfig input i anchor satisfied _
    exact e.lookupSelectorsAnchoredBy_of_registered u counts hconfig input i anchor satisfied
      (e.registered u counts hconfig input i)
  output := e.output
  regionCount := e.regionCount
  synthesisSummary := e.synthesisSummary
  output_eq := e.output_eq
  regionCount_eq := e.regionCount_eq
  synthesisSummary_eq := e.synthesisSummary_eq

end Extend

/-! ## Clean's statements -/

/-- The baseline with `extra` configured after SHA-256. -/
def candidate (extra : Configure F Unit) : Configured.Candidate :=
  { Config := ConfigureCounts, configure := extend Preimage.configure extra,
    synthesize := ConfiguredBaseline.synthesizeFrom, k := 13 }

theorem config_eq (extra : Configure F Unit) :
    (candidate extra).config = ({} : ConfigureCounts) := by
  show ((extend Preimage.configure extra ()).run {}).1 = _
  rw [Configure.run_fst, output_extend]
  exact (Configure.run_fst (Preimage.configure ()) {}).symm.trans ConfiguredBaseline.config_eq

theorem soundness (extra : Configure F Unit)
    (constants : ∀ counts, (extra.delta counts).constants = [])
    (usable : Rust.usableRows (candidate extra).compiled =
      Rust.usableRows ConfiguredBaseline.candidate.compiled) :
    FormalCircuit.Soundness
      (elaborated := elaborated ConfiguredBaseline.elaborated extra constants)
      (candidate extra).configure (candidate extra).synthesize (candidate extra).config
      Interface.extract (Interface.EnvAssumptions (Rust.usableRows (candidate extra).compiled))
      Interface.Assumptions Interface.Spec := by
  have base := ConfiguredBaseline.soundness
  rw [ConfiguredBaseline.config_eq] at base
  rw [config_eq, usable]
  unfold FormalCircuit.Soundness Interface.Spec at base ⊢
  exact fun i env input assumed holds constraints => base i env input assumed holds constraints

theorem completeness (extra : Configure F Unit)
    (constants : ∀ counts, (extra.delta counts).constants = [])
    (usable : Rust.usableRows (candidate extra).compiled =
      Rust.usableRows ConfiguredBaseline.candidate.compiled) :
    FormalCircuit.Completeness
      (elaborated := elaborated ConfiguredBaseline.elaborated extra constants)
      (candidate extra).configure (candidate extra).synthesize (candidate extra).config
      Interface.extract (Interface.EnvAssumptions (Rust.usableRows (candidate extra).compiled))
      Interface.Assumptions Interface.ProverAssumptions Interface.ProverSpec := by
  have base := ConfiguredBaseline.completeness
  rw [ConfiguredBaseline.config_eq] at base
  rw [config_eq, usable]
  unfold FormalCircuit.Completeness Interface.ProverSpec at base ⊢
  exact fun i env input witnesses assumed holds prover =>
    base i env input witnesses assumed holds prover

theorem compiled_eq (extra : Configure F Unit) {source : Keygen.CS}
    (h : Backend.compile (candidate extra).program = source) :
    (candidate extra).compiled = { source, k := 13, circuit := Preimage.assertion } := by
  have circuit : (candidate extra).circuit = Preimage.assertion := by
    show Configured.publish (ConfiguredBaseline.synthesizeFrom (candidate extra).config ()) = _
    rw [config_eq, ConfiguredBaseline.synthesizeFrom_empty]
    exact ConfiguredBaseline.publish_main
  unfold Configured.Candidate.compiled
  rw [h, circuit]
  rfl

/-! ## Rust's obligations -/

structure Same (c : Rust.Candidate) : Prop where
  operations : operations c = operations Baseline.candidate
  place : place c = place Baseline.candidate
  usable : usableRows c = usableRows Baseline.candidate

/-- The source's statements no Clean operation makes, at every environment. -/
def Meaning (c : Rust.Candidate) : Prop :=
  ∀ env, CertifiedCircuit.RowGatesHold c.source (operations c) c.k env ∧
    CertifiedCircuit.RowLookupsHold c.source (operations c) c.k env

theorem rowsHold {c : Rust.Candidate} (meaning : Meaning c) : Rust.RowsHold c :=
  fun env _ _ _ _ _ => meaning env.toEnvironment

theorem generated_eq {c : Rust.Candidate} (same : Same c) (message : Rust.Message) :
    generated c message = generated Baseline.candidate message := by
  unfold generated assignments initial
  rw [same.place, same.operations, same.usable]

theorem generates {c : Rust.Candidate} (same : Same c) : Rust.Generates c := by
  refine ⟨fun message bytes => ?_⟩
  rw [generated_eq same message, same.place, same.operations]
  exact Baseline.generates.witnesses message bytes

theorem dependencies {c : Rust.Candidate} (same : Same c) : Rust.Ordered c := by
  have base := Baseline.dependencies
  unfold Rust.Ordered assignments at base ⊢
  rw [same.place, same.operations]
  exact base

theorem usedRows {c : Rust.Candidate} (same : Same c)
    (starts : Rust.starts c = Rust.starts Baseline.candidate) :
    RowResources.usedRows c = 1911 := by
  unfold RowResources.usedRows
  rw [starts, same.operations]
  exact Baseline.usedRows_eq

end BaselineTransfer
