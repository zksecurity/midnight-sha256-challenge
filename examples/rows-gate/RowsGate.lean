import Solution.MidnightSHA256Pareto.BaselineTransfer

/-! The baseline program plus a selector-free `without_selector` gate `f(next) - f(next)` on the
byte table column, so a `rows` gate whose meaning is `RowGatesHold`, and a fixed query at rotation
1. Rust proof 3,888 bytes (one more evaluation). Same stream and placement as the baseline. The
equality instances `Midnight.Backend.Checks` derives are derived here, as the image does not build
it. -/

deriving instance DecidableEq for Midnight.LookupBatch
deriving instance DecidableEq for Midnight.Keygen.GateSpec
set_option synthInstance.maxSize 1024 in
deriving instance DecidableEq for Midnight.Keygen.CS

namespace RowsGate
open Halo2 Midnight Midnight.Keygen Midnight.SHA256 Midnight.SHA256.Semantics
open Midnight.Chips Challenge.MidnightSHA256Pareto
open Challenge.Instances.MidnightSHA256Pareto

attribute [local irreducible] configured cleanGates cleanLookups Synthesis.operations
  Synthesis.schedule Preimage.assertion Preimage.circuit WitnessCircuit.preimageCircuit

def next : E := .var (.fixed ⟨11⟩ 1)

/-- Rust's `f.clone() - f`, as `Rust.sub` spells it. -/
def body : E := .add next (Keygen.Rust.neg next)

def rowsGate : GateSpec :=
  { name := "rows", selector := ⟨0, false⟩, queries := #[.fixed ⟨11⟩ 1],
    constraints := #[("z", body)], raw := true, rows := true }

/-- What the backend compiles the baseline program plus this gate to: the v11 source, with the
builder's export record of the gate's closure. -/
def source : Keygen.CS :=
  { configured with
    gates := configured.gates.push rowsGate
    fixedQueries := configured.fixedQueries.push (11, 1)
    currentQueries := #[.fixed ⟨11⟩ 1]
    gateClosures := configured.gateClosures.push ("rows", #[.fixed ⟨11⟩ 1], #[.fixed ⟨11⟩ 1], true) }

theorem specs : source.gateSpecs = configured.gateSpecs ++ [rowsGate] := by
  have trash : configured.trashcans = #[] := by decide +kernel
  simp only [CS.gateSpecs, source, trash, Array.append_empty, Array.toList_push]

/-- The source registers every query the baseline does, and `f(next)`. -/
theorem registers {q : Query} (h : configured.RegistersQuery q) : source.RegistersQuery q := by
  cases q with
  | fixed c r =>
    show (c.index, r) ∈ (configured.fixedQueries.push (11, 1)).toList
    rw [Array.toList_push]
    exact List.mem_append_left _ h
  | _ => exact h

theorem registersNext : source.RegistersQuery (.fixed ⟨11⟩ 1) := by
  show ((11 : Nat), (1 : Int)) ∈ (configured.fixedQueries.push (11, 1)).toList
  rw [Array.toList_push]
  exact List.mem_append_right _ (List.mem_singleton_self _)

theorem registered {e : E} (h : e.Registered configured) : e.Registered source := by
  unfold Halo2.Expression.Registered at h ⊢
  rw [List.forall_iff_forall_mem] at h ⊢
  exact fun q hq => registers (h q hq)

set_option maxRecDepth 100000 in
theorem rowsLawful : rowsGate.Lawful source := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · refine List.forall_iff_forall_mem.mpr fun q hq => ?_
    have same : q = .fixed ⟨11⟩ 1 := List.mem_singleton.mp hq
    subst same
    exact ⟨rfl, registersNext⟩
  · refine List.forall_iff_forall_mem.mpr fun c hc => ?_
    have same : c = ("z", body) := List.mem_singleton.mp hc
    subst same
    exact ⟨rfl, (Halo2.Expression.declared_iff body _).mp (by decide +kernel)⟩

theorem gatesLawful : source.gateSpecs.Forall (GateSpec.Lawful source) := by
  rw [specs, List.forall_iff_forall_mem]
  intro g mem
  rcases List.mem_append.mp mem with old | new
  · obtain ⟨allocated, queries, constraints⟩ :=
      List.forall_iff_forall_mem.mp Admission.configuration.gates g old
    refine ⟨allocated, ?_, constraints⟩
    rw [List.forall_iff_forall_mem] at queries ⊢
    exact fun q hq => ⟨(queries q hq).1, registers (queries q hq).2⟩
  · rw [List.mem_singleton] at new
    subst new
    exact rowsLawful

theorem lookupsLawful : source.lookups.toList.Forall (BatchedLookup.Lawful source) := by
  have lawful := Admission.configuration.lookups
  rw [List.forall_iff_forall_mem] at lawful ⊢
  intro l hl
  obtain ⟨valid, selector, size, table, inputs⟩ := lawful l hl
  refine ⟨valid, selector, size, ?_, ?_⟩
  · rw [List.forall_iff_forall_mem] at table ⊢
    exact fun e he => registered (table e he)
  · rw [List.forall_iff_forall_mem] at inputs ⊢
    intro row hrow
    have tuple := inputs row hrow
    rw [List.forall_iff_forall_mem] at tuple ⊢
    exact fun e he => registered (tuple e he)

theorem permutationLawful : source.permutation.toList.Nodup ∧
    source.permutation.toList.Forall source.RegistersPermutation := by
  obtain ⟨nodup, registered⟩ := Admission.configuration.permutation
  refine ⟨nodup, ?_⟩
  rw [List.forall_iff_forall_mem] at registered ⊢
  exact fun c hc => registers (registered c hc)

theorem selectorUses : source.selectorUses = configured.selectorUses := by
  have none : rowsGate.selectorUses = [] := by decide +kernel
  unfold CS.selectorUses
  rw [specs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, none, List.append_nil,
    List.append_nil]
  rfl

set_option maxRecDepth 100000 in
theorem fixedAllocated : QueryLayout.Allocated source.numFixed source.fixedQueries := by
  have layout : configured.fixedQueries = #[(9, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (0, 0),
      (1, 0), (2, 0), (3, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0), (15, 0)] := by
    decide +kernel
  have count : configured.numFixed = 16 := by decide +kernel
  show QueryLayout.Allocated configured.numFixed (configured.fixedQueries.push (11, 1))
  rw [layout, count]
  decide +kernel

set_option maxRecDepth 100000 in
theorem validated : source.validate.isOk = true := by decide +kernel

theorem configuration : source.WellFormed :=
  { Admission.configuration with
    fixed := fixedAllocated
    gates := gatesLawful
    lookups := lookupsLawful
    permutation := permutationLawful
    selectorKinds := by rw [selectorUses]; exact Admission.configuration.selectorKinds
    validated }

def checkedSource : Keygen.CS.Checked := ⟨source, configuration⟩

theorem lookups : checkedSource.toCleanDelta.lookups = cleanLookups := Admission.lookups

private theorem cleanGates_eq : cleanGates = Admission.checked.gateHandles := by
  rw [← Admission.gates]
  change Admission.checked.gateHandles ++ Admission.checked.rowsHandles ++
    Admission.checked.lookupHandles ++ Admission.checked.unusedHandles = _
  rw [Admission.checked.rowsHandles_of_owned Admission.gatesOwned,
    Admission.checked.lookupHandles_of_owned Admission.lookupsOwned,
    Admission.checked.unusedHandles_of_used Admission.selectorsUsed]
  simp only [List.append_nil]

/-- Every baseline gate handle is still configured. -/
theorem cleanGates_sub (g : Gate F) (hg : g ∈ cleanGates) : g ∈ checkedSource.toCleanDelta.gates := by
  rw [cleanGates_eq] at hg
  unfold CS.Checked.gateHandles at hg
  obtain ⟨⟨s, hs⟩, -, rfl⟩ := List.mem_map.mp hg
  have hs' : s ∈ checkedSource.raw.gateSpecs := by
    show s ∈ source.gateSpecs
    rw [specs]
    exact List.mem_append_left _ hs
  change _ ∈ checkedSource.gateHandles ++ checkedSource.rowsHandles ++
    checkedSource.lookupHandles ++ checkedSource.unusedHandles
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨⟨s, hs'⟩, List.mem_attach _ _, rfl⟩)))

private theorem rowsHandles_empty (s : GateSpec) (h : s.valid = true) :
    ∀ g ∈ s.rowsHandles h, g.constraints = [] := by
  intro g mem
  unfold GateSpec.rowsHandles at mem
  split at mem
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl
  · simp at mem

/-- The only new handle is the `rows` gate's, which states nothing. -/
theorem gates_back (g : Gate F) (hg : g ∈ checkedSource.toCleanDelta.gates)
    (nonempty : g.constraints ≠ []) : g ∈ cleanGates := by
  change g ∈ checkedSource.gateHandles ++ checkedSource.rowsHandles ++
    checkedSource.lookupHandles ++ checkedSource.unusedHandles at hg
  rcases List.mem_append.mp hg with hg | unused
  · rcases List.mem_append.mp hg with hg | lookup
    · rcases List.mem_append.mp hg with handle | rows
      · unfold CS.Checked.gateHandles at handle
        obtain ⟨⟨s, hs⟩, -, rfl⟩ := List.mem_map.mp handle
        have hs : s ∈ configured.gateSpecs ++ [rowsGate] := by
          rw [← specs]
          exact hs
        rcases List.mem_append.mp hs with old | new
        · rw [cleanGates_eq]
          exact List.mem_map.mpr ⟨⟨s, old⟩, List.mem_attach _ _, rfl⟩
        · rw [List.mem_singleton] at new
          subst new
          exact absurd (by simp [GateSpec.toClean, rowsGate, GateSpec.toCleanRows]) nonempty
      · unfold CS.Checked.rowsHandles at rows
        obtain ⟨⟨s, hs⟩, -, mem⟩ := List.mem_flatMap.mp rows
        exact absurd (rowsHandles_empty s _ g mem) nonempty
    · have none : checkedSource.lookupHandles = [] :=
        Admission.checked.lookupHandles_of_owned Admission.lookupsOwned
      rw [none] at lookup
      cases lookup
  · unfold CS.Checked.unusedHandles at unused
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp unused
    exact absurd rfl nonempty

theorem registered_mono {ops : Operations F} {gates gates' : List (Gate F)}
    {lookups : List (LookupArgument F)} {fixed : List (Column .fixed)} {perm : List AnyColumn}
    (sub : ∀ g ∈ gates, g ∈ gates') (h : ops.KeygenRegistered gates lookups fixed perm) :
    ops.KeygenRegistered gates' lookups fixed perm := by
  unfold Operations.KeygenRegistered at h ⊢
  rw [List.forall_iff_forall_mem] at h ⊢
  intro op mem
  have h := h op mem
  cases op with
  | region name body =>
    have h : body.Forall (RegionOperation.KeygenRegistered gates lookups fixed perm) := h
    show body.Forall (RegionOperation.KeygenRegistered gates' lookups fixed perm)
    rw [List.forall_iff_forall_mem] at h ⊢
    intro o omem
    have h := h o omem
    cases o with
    | enableGate g row => exact sub g h
    | _ => exact h
  | _ => exact h

theorem closed {body : RegionOperations F}
    (h : OperationsLawful.ActivationClosed cleanGates cleanLookups body) :
    OperationsLawful.ActivationClosed checkedSource.toCleanDelta.gates cleanLookups body := by
  unfold OperationsLawful.ActivationClosed at h ⊢
  rw [List.forall_iff_forall_mem] at h ⊢
  intro a ha
  obtain ⟨hg, hl⟩ := h a ha
  refine ⟨?_, hl⟩
  rw [List.forall_iff_forall_mem] at hg ⊢
  intro g mem nonempty
  exact hg g (gates_back g mem nonempty) nonempty

set_option maxRecDepth 100000 in
theorem blinding : source.blindingFactors = configured.blindingFactors := by decide +kernel

theorem layoutConfig :
    CertifiedCircuit.layoutConfig source 13 = CertifiedCircuit.layoutConfig configured 13 := by
  unfold CertifiedCircuit.layoutConfig
  rw [blinding]
  rfl

theorem constantColumn : source.constantColumn = none := Admission.constantColumn

def sourceCertificate : CertifiedCircuit.Certificate source (Synthesis.operations activation) 13 .simple where
  configuration := configuration
  rows := by rw [blinding]; exact Admission.minimumRows
  layout := by rw [layoutConfig]; exact Admission.Physical.certificate
  copies := by
    change CopyLawful.Lawful _ checkedSource.toCleanDelta.gates checkedSource.toCleanDelta.lookups _ _ _ _ _
    rw [lookups, layoutConfig, Admission.usableRows, constantColumn]
    exact ⟨registered_mono cleanGates_sub Admission.source_copies.registered,
      Admission.source_copies.laidOut, Admission.source_copies.constants,
      Admission.source_copies.endpoints⟩
  operations := by
    change OperationsLawful.Lawful _ checkedSource.toCleanDelta.gates checkedSource.toCleanDelta.lookups _ _ _
    rw [lookups, layoutConfig, Admission.usableRows, constantColumn]
    exact {
      regions := by
        have regions := Admission.source_operations.regions
        rw [List.forall_iff_forall_mem] at regions ⊢
        rintro ⟨region, body⟩ mem
        obtain ⟨bound, valid, activation⟩ := regions (region, body) mem
        exact ⟨bound, valid, closed activation⟩
      tables := Admission.source_operations.tables
      tablesDistinct := Admission.source_operations.tablesDistinct
      instanceCopies := Admission.source_operations.instanceCopies }

def rust : Rust.Candidate := { source, k := 13, circuit := Preimage.assertion }

theorem same : BaselineTransfer.Same rust where
  operations := rfl
  place := rfl
  usable := by
    unfold Rust.usableRows
    exact congrArg (2 ^ 13 - · - 1) blinding

/-- `f(next) - f(next)` vanishes at every row; every baseline gate is owned. -/
theorem rowGates (ops : Operations F) (env : Environment F) :
    CertifiedCircuit.RowGatesHold source ops 13 env := by
  unfold CertifiedCircuit.RowGatesHold
  rw [List.forall_iff_forall_mem]
  intro g mem isRows
  rw [specs] at mem
  rcases List.mem_append.mp mem with old | new
  · have owned := List.all_eq_true.mp Admission.gatesOwned g old
    simp [isRows] at owned
  · rw [List.mem_singleton] at new
    subst new
    intro blind row _
    simp [rowsGate, GateSpec.polynomials, body, Keygen.Rust.neg, Halo2.Expression.eval]

theorem stated : source.lookups.toList.all (·.stated (Rust.operations rust)) = true :=
  Admission.lookupsStated Baseline.tableColumns

theorem meaning : BaselineTransfer.Meaning rust := fun env =>
  ⟨rowGates _ env, CertifiedCircuit.RowLookupsHold.of_stated (source := source) stated _ env⟩

def expected : RowResources.Vector :=
  { domainRows := 8192, adviceColumns := 8, fixedColumns := 41, quotientChunks := 4,
    lookupArguments := 2, lookupHelpers := 2, lookupTupleCells := 13, permutationProducts := 3,
    additiveArguments := 0, expressionOps := 337, queryEvaluations := 86,
    expressionMultiplications := 149, lookupInputTuples := 3, permutationColumns := 9,
    openedPolynomials := 59, instanceQueries := 2, blindingFactors := 8, usedRows := 1911 }

theorem measure_eq : RowResources.measure rust = expected := by
  have resources : Resources.measure rust.source rust.k = ⟨8192,8,41,4,2,2,13,3,0,337⟩ := by
    decide +kernel
  have queries : QueryResources.queryEvaluations rust.source rust.k = 86 := by decide +kernel
  have work : WorkResources.counts rust.source rust.k = ⟨149,3,9,59,2,8⟩ := by decide +kernel
  unfold RowResources.measure expected
  rw [resources, queries, work, BaselineTransfer.usedRows same rfl]

theorem admitted : Admitted rust where
  supportedDomain := by decide +kernel
  publicColumns := by decide +kernel
  digestRows := by decide +kernel
  lookupCounts := by decide +kernel
  admission := ⟨Admission.Erasure.certificate source _ 13
    (Admission.assertion_erased.symm ▸ sourceCertificate)⟩
  v1Stated := by intro h; cases h
  constantsApart := by simp [rust, source, Baseline.noConstantColumns]
  points := by decide +kernel
  fits := by rw [BaselineTransfer.usedRows same rfl]; decide +kernel

/-! ## The configured candidate -/

def extra : Configure F Unit :=
  Frontend.gateWithoutSelector "rows" do
    let next ← Frontend.fixed ⟨11⟩ 1
    return #[("z", .add next (Keygen.Rust.neg next))]

theorem constants (counts : ConfigureCounts) : (extra.delta counts).constants = [] := rfl

abbrev candidate : Configured.Candidate := BaselineTransfer.candidate extra

noncomputable abbrev elaborated :
    ElaboratedCircuit F Unit candidate.Config Interface.Input Interface.Output candidate.configure
      candidate.synthesize :=
  BaselineTransfer.elaborated ConfiguredBaseline.elaborated extra constants

theorem source_eq : Backend.compile candidate.program = source := by decide +kernel

theorem compiled_eq : candidate.compiled = rust := BaselineTransfer.compiled_eq extra source_eq

theorem usable : Rust.usableRows candidate.compiled =
    Rust.usableRows ConfiguredBaseline.candidate.compiled := by
  rw [compiled_eq, ConfiguredBaseline.compiled_eq]
  exact same.usable

theorem soundness : FormalCircuit.Soundness (elaborated := elaborated) candidate.configure
    candidate.synthesize candidate.config (Interface.extract candidate.inputCells)
    (Interface.EnvAssumptions (Rust.usableRows candidate.compiled))
    Interface.Assumptions Interface.Spec :=
  BaselineTransfer.soundness extra constants usable

theorem completeness : FormalCircuit.Completeness (elaborated := elaborated) candidate.configure
    candidate.synthesize candidate.config (Interface.extract candidate.inputCells)
    (Interface.EnvAssumptions (Rust.usableRows candidate.compiled))
    Interface.Assumptions Interface.ProverAssumptions Interface.ProverSpec :=
  BaselineTransfer.completeness extra constants usable

theorem mainCost : RowResources.measure candidate.compiled = expected := by
  rw [compiled_eq]
  exact measure_eq

theorem compiledAdmitted : Admitted candidate.compiled := compiled_eq ▸ admitted

/-- Not trivial: `f(next) - f(next)` is a `rows` gate, which `rowGates` shows vanishes. -/
theorem rowsHold : Rust.RowsHold candidate.compiled :=
  compiled_eq ▸ BaselineTransfer.rowsHold meaning

theorem exportable : Rust.Exportable candidate.compiled :=
  compiled_eq ▸ BaselineTransfer.exportable same

/-- `source` keeps the native permutation columns. -/
theorem copyable : Interface.Copyable candidate.compiled.source candidate.inputCells := by
  rw [compiled_eq]
  exact ConfiguredBaseline.copyable_of ConfiguredBaseline.column_one

end RowsGate
