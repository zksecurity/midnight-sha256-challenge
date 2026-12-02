import Challenge.MidnightSHA256Pareto.Admitted
import Midnight.SHA256.WitnessPlacementCertificate
import Midnight.SHA256.Admission.Certificate

/-! The native SHA-256 assertion as a Rust candidate, with every obligation Rust adds to Clean's
statements discharged for it at the baseline counts. -/
namespace Challenge.MidnightSHA256Pareto.Baseline
open Halo2 Halo2.FloorPlanner Midnight Midnight.SHA256 Midnight.SHA256.Semantics
open Midnight.Math.FloorPlanner Rust

attribute [local irreducible] configured Preimage.assertion Synthesis.operations
  WitnessCircuit.preimageCircuit Preimage.circuit

def candidate : Candidate := { source := configured, k := 13, circuit := Preimage.assertion }

theorem operations_eq : operations candidate = (Preimage.formal.synthesize () ()).operations 0 := rfl

/-- SHA has no constants column, so Rust's Simple planner places regions as `starts`. -/
theorem candidate_starts :
    Rust.starts candidate = SimpleFloorPlanner.starts (operations candidate) := by
  change Chips.Layout.Planner.simple.starts configured.constantColumn (operations candidate) = _
  rw [Admission.constantColumn]
  rfl

theorem usable_eq : usableRows candidate = 8183 := by
  exact Admission.usableRows

theorem capacity (env : Environment F) (rows : env.usableRows = usableRows candidate) :
    Preimage.Capacity env := by
  unfold Preimage.Capacity
  rw [WitnessInitial.range_length, WitnessInitial.spread_length, rows, usable_eq]
  decide

theorem noConstantColumns : configured.constantColumns = #[] := by decide +kernel

theorem tableColumns :
    Chips.OperationsLawful.tableColumns (operations candidate) = [11, 12, 13, 14, 15] := by
  have erased := congrArg Chips.OperationsLawful.tableColumns Admission.assertion_erased
  rw [Admission.Erasure.tableColumns] at erased
  exact erased.trans Admission.source_tableColumns

/-- SHA has no `rows` gate and only stated lookups: `Satisfied` is `Constraints`. -/
theorem satisfied_of {env : Environment F}
    (constraints : Constraints (place candidate) env (operations candidate) 0) :
    Satisfied candidate env :=
  Admission.satisfied tableColumns constraints

/-- SHA has no `rows` gate and only stated lookups. -/
theorem rowsHold : Rust.RowsHold candidate :=
  fun _ _ _ _ _ constraints => (satisfied_of constraints).2

section Exportable

private theorem exportable_enable (s row : ℕ) (self : RegionIndex) :
    exportableRegion ((WitnessCircuit.enable s row).operations self) = true := by
  simp [WitnessCircuit.enable, RegionCircuit.operations, SHA256.activation, exportableRegion]

private theorem exportable_sa (index row : ℕ) (value : U64Expr F) (self : RegionIndex) :
    exportableRegion ((WitnessCircuit.sa index row value).operations self) = true := rfl

private theorem exportable_scopy (source : WitnessCircuit.Cell) (index row : ℕ)
    (self : RegionIndex) :
    exportableRegion ((WitnessCircuit.scopy source index row).operations self) = true := rfl

private theorem exportable_region {α : Type} (name : String) (body : WitnessCircuit.Region α)
    (cache : WitnessCircuit.Cache) (i : RegionIndex) :
    Rust.exportable (((WitnessCircuit.region name body).run cache).operations i) =
      exportableRegion (body.operations i) := by
  simp [WitnessCircuit.region]

private theorem exportable_constant (n : ℕ) (cache : WitnessCircuit.Cache) (i : RegionIndex) :
    Rust.exportable (((WitnessCircuit.constant n).run cache).operations i) = true := by
  unfold WitnessCircuit.constant
  simp only [exportable_stateT_bind, exportable_stateT_get, Bool.true_and]
  split <;> simp [exportable_region]

private theorem exportable_constantWord (n : ℕ) (widths : Array ℕ) (cache : WitnessCircuit.Cache)
    (i : RegionIndex) :
    Rust.exportable (((WitnessCircuit.constantWord n widths).run cache).operations i) = true := by
  simp only [WitnessCircuit.constantWord, WitnessCircuit.constantPair, exportable_stateT_bind,
    exportable_constant, exportable_stateT_pure, Bool.true_and, Bool.and_true]
  exact exportable_stateT_forIn_array widths _ _ _ _ fun _ _ _ _ _ => by simp [exportable_constant]

private theorem exportable_linearAux (terms : Array (F × FExpr F)) (init : FExpr F)
    (colsUsed : ℕ) (self : RegionIndex) :
    exportableRegion ((WitnessCircuit.linearAux terms init colsUsed).operations self) = true := by
  have hcustom : ∀ coeffs next row,
      exportableRegion ((WitnessCircuit.custom coeffs next row).operations self) = true := by
    intro coeffs next row
    simp only [WitnessCircuit.custom, exportableRegion_bind, exportable_enable,
      exportableRegion_assignFixed, exportableRegion_pure, Bool.true_and, Bool.and_true]
    exact Bool.and_eq_true_iff.mpr
      ⟨exportableRegion_forIn_range _ _ _ _ fun _ _ => by simp,
       exportableRegion_forIn_list _ _ _ _ fun _ _ _ => by simp⟩
  simp only [WitnessCircuit.linearAux, exportableRegion_bind, exportableRegion_pure, Bool.and_true]
  refine exportableRegion_forIn_range _ _ _ _ fun row acc => ?_
  simp only [exportableRegion_bind, exportableRegion_assignAdvice, exportableProgram_ofFExpr,
    Bool.true_and]
  split <;> simp only [exportableRegion_bind, exportableRegion_pure, hcustom, Bool.and_true] <;>
    exact exportableRegion_forIn_range _ _ _ _ fun _ _ => by simp

private theorem exportable_linearCombination (input : Array (F × WitnessCircuit.Cell))
    (cache : WitnessCircuit.Cache) (i : RegionIndex) :
    Rust.exportable (((WitnessCircuit.linearCombination input).run cache).operations i) = true := by
  unfold WitnessCircuit.linearCombination
  simp only [exportable_stateT_bind, exportable_constant, Bool.true_and]
  split
  · rfl
  · split
    · rfl
    · simp only [exportable_region, exportableRegion_bind, exportable_linearAux,
        exportableRegion_pure, Bool.true_and, Bool.and_true]
      exact exportableRegion_forIn_range _ _ _ _ fun _ _ => by simp

private theorem exportable_plainAndSpread (width offset index : ℕ) (value : U64Expr F)
    (self : RegionIndex) :
    exportableRegion ((WitnessCircuit.plainAndSpread width offset index value).operations self) =
      true := by
  simp [WitnessCircuit.plainAndSpread, exportable_enable, exportable_sa]

private theorem exportable_addMod (summands : Array WitnessCircuit.Cell)
    (zero : WitnessCircuit.Cell) (self : RegionIndex) :
    exportableRegion ((WitnessCircuit.addMod summands zero).operations self) = true := by
  simp only [WitnessCircuit.addMod, exportableRegion_bind, exportable_enable,
    exportable_plainAndSpread, exportable_sa, Bool.true_and, Bool.and_true]
  exact exportableRegion_forIn_range _ _ _ _ fun _ _ => by simp [exportable_scopy]

private theorem exportable_prepare (name : String) (selector : ℕ) (widths : Array ℕ)
    (summands : Array WitnessCircuit.Cell) (cache : WitnessCircuit.Cache) (i : RegionIndex) :
    Rust.exportable (((WitnessCircuit.prepare name selector widths summands).run cache).operations i) =
      true := by
  simp only [WitnessCircuit.prepare, WitnessCircuit.prepareRegion, exportable_stateT_bind,
    exportable_constant, exportable_region, exportableRegion_bind, exportable_enable,
    exportable_addMod, exportable_sa, exportableRegion_pure, Bool.true_and, Bool.and_true]
  exact exportableRegion_forIn_range _ _ _ _ fun _ _ => by simp [exportable_plainAndSpread]

private theorem exportable_spread111110 (odd : Bool) (offset : ℕ) (value : U64Expr F)
    (self : RegionIndex) :
    exportableRegion ((WitnessCircuit.spread111110 odd offset value).operations self) = true := by
  simp only [WitnessCircuit.spread111110, exportableRegion_bind, exportable_enable,
    exportable_sa, Bool.true_and, Bool.and_true]
  exact Bool.and_eq_true_iff.mpr
    ⟨exportableRegion_forIn_range _ _ _ _ fun _ _ => by simp [exportable_plainAndSpread],
     exportableRegion_forIn_range _ _ _ _ fun _ _ => by simp [exportable_plainAndSpread]⟩

private theorem exportable_sigma {n : ℕ} (name : String) (selector : ℕ)
    (word : WitnessCircuit.Word) (targets : Vector (ℕ × ℕ) n) (recipe : Witness.Recipe n)
    (cache : WitnessCircuit.Cache) (i : RegionIndex) :
    Rust.exportable (((WitnessCircuit.sigma name selector word targets recipe).run cache).operations i) =
      true := by
  simp only [WitnessCircuit.sigma, exportable_region, exportableRegion_bind, exportable_enable,
    exportable_spread111110, Bool.true_and, Bool.and_true]
  exact exportableRegion_forIn_range _ _ _ _ fun _ _ => by simp [exportable_scopy]

private theorem exportable_synthesize (input : Vector (WitgenIR F 1) 24)
    (hinput : ∀ p ∈ input.toArray.toList, exportableProgram p = true) (i : RegionIndex) :
    Rust.exportable ((WitnessCircuit.synthesize input).operations i) = true := by
  have hbytes : ∀ cache j,
      Rust.exportable (((WitnessCircuit.assignBytes input).run cache).operations j) = true := by
    intro cache j
    simp only [WitnessCircuit.assignBytes, exportable_stateT_bind, exportable_stateT_pure,
      Bool.and_true]
    exact exportable_stateT_forIn_array input.toArray _ _ _ _ fun p hp _ _ _ => by
      simp [exportable_region, exportable_enable, hinput p hp]
  have hinit : ∀ cache j,
      Rust.exportable (((WitnessCircuit.initialState).run cache).operations j) = true := by
    intro cache j
    simp [WitnessCircuit.initialState, WitnessCircuit.constantPair, exportable_constant,
      exportable_constantWord]
  have hpad : ∀ bytes cache j,
      Rust.exportable (((WitnessCircuit.pad bytes).run cache).operations j) = true := by
    intro bytes cache j
    simp only [WitnessCircuit.pad, exportable_stateT_bind, exportable_constant,
      exportable_stateT_pure, Bool.true_and, Bool.and_true]
    exact exportable_stateT_forIn_array _ _ _ _ _ fun _ _ _ _ _ => by simp [exportable_constant]
  have hblock : ∀ bytes cache j,
      Rust.exportable (((WitnessCircuit.blockFromBytes bytes).run cache).operations j) = true := by
    intro bytes cache j
    simp only [WitnessCircuit.blockFromBytes, exportable_stateT_bind, exportable_stateT_pure,
      Bool.and_true]
    exact exportable_stateT_forIn_range _ _ _ _ _ fun _ _ _ _ => by
      simp [exportable_linearCombination]
  have hsched : ∀ block cache j,
      Rust.exportable (((WitnessCircuit.messageSchedule block).run cache).operations j) = true := by
    intro block cache j
    have hmsg : ∀ s c k,
        Rust.exportable (((WitnessCircuit.prepareMessage s).run c).operations k) = true := by
      intro s c k
      simp [WitnessCircuit.prepareMessage, WitnessCircuit.prepareMessageRegion, exportable_constant,
        exportable_region, exportable_enable, exportable_addMod, exportable_plainAndSpread,
        exportable_sa]
    simp only [WitnessCircuit.messageSchedule, exportable_stateT_bind, exportable_stateT_pure,
      Bool.and_true]
    exact Bool.and_eq_true_iff.mpr
      ⟨exportable_stateT_forIn_range _ _ _ _ _ fun _ _ _ _ => by simp [hmsg],
       exportable_stateT_forIn_range _ _ _ _ _ fun _ _ _ _ => by
         simp [WitnessCircuit.sigma0, WitnessCircuit.sigma1, exportable_sigma, hmsg]⟩
  have hround : ∀ state k w cache j,
      Rust.exportable (((WitnessCircuit.compressionRound state k w).run cache).operations j) =
        true := by
    intro state k w cache j
    simp [WitnessCircuit.compressionRound, WitnessCircuit.bigSigma0, WitnessCircuit.bigSigma1,
      WitnessCircuit.majority, WitnessCircuit.choice, WitnessCircuit.prepareA,
      WitnessCircuit.prepareE, exportable_constant, exportable_region, exportable_enable,
      exportable_scopy, exportable_sa, exportable_spread111110, exportable_sigma,
      exportable_prepare]
  have hadd : ∀ initial final cache j,
      Rust.exportable (((WitnessCircuit.addStates initial final).run cache).operations j) = true := by
    intro initial final cache j
    simp only [WitnessCircuit.addStates, exportable_stateT_bind, exportable_stateT_pure,
      Bool.and_true]
    refine exportable_stateT_forIn_range _ _ _ _ _ fun k _ _ _ => ?_
    by_cases hk : k < 4 <;>
      simp [hk, WitnessCircuit.prepareA, WitnessCircuit.prepareE, exportable_prepare]
  have hword : ∀ word cache j,
      Rust.exportable (((WitnessCircuit.wordToBytes word).run cache).operations j) = true := by
    intro word cache j
    simp only [WitnessCircuit.wordToBytes, WitnessCircuit.wordToBytesRegion, exportable_stateT_bind,
      exportable_region, exportableRegion_bind, exportable_linearAux,
      exportableRegion_constrainEqual, exportableRegion_pure, exportable_stateT_pure,
      Bool.true_and, Bool.and_true]
    exact exportableRegion_forIn_array _ _ _ _ fun _ _ _ => by simp [exportable_enable]
  simp only [WitnessCircuit.synthesize, WitnessCircuit.body, exportable_bind, exportable_pure,
    exportable_stateT_bind, hbytes, hinit, hpad, hblock, hsched, hadd,
    exportable_stateT_pure, Bool.true_and, Bool.and_true]
  exact Bool.and_eq_true_iff.mpr
    ⟨exportable_stateT_forIn_range _ _ _ _ _ fun _ _ _ _ => by simp [hround],
     exportable_stateT_forIn_array _ _ _ _ _ fun _ _ _ _ _ => by simp [hword]⟩

end Exportable

theorem exportable : Rust.Exportable candidate := by
  unfold Rust.Exportable
  rw [operations_eq, Preimage.formal_operations]
  unfold Preimage.circuit
  rw [Preimage.preimage_source]
  simp only [exportable_bind, Preimage.finish, Preimage.tables, shaTables,
    exportable_loadTable, exportable_pure, Bool.and_true]
  refine Bool.and_eq_true_iff.mpr ⟨exportable_synthesize _ ?_ 0, ?_⟩
  · intro p hp
    rw [Vector.toList_toArray] at hp
    obtain ⟨idx, _, rfl⟩ := List.mem_iff_getElem.mp hp
    simp [Preimage.privatePrograms]
  · rw [Preimage.expose_operations]
    simp [Rust.exportable]

def resources : Resources.Vector := ⟨8192, 8, 41, 4, 2, 2, 13, 3, 0, 335⟩

theorem resources_eq : Resources.measure candidate.source candidate.k = resources := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem placedRows_eq : V1.slottedSummaryEndFrom StructuralPlacementShapes.shapes
    StructuralPlacementData.starts.toList = 1911 := by
  decide +kernel

private theorem shapes : SimpleShapes.observe (operations candidate) =
    StructuralPlacementShapes.shapes := by
  rw [operations_eq, Preimage.formal_operations]
  unfold Preimage.circuit
  rw [SimpleShapes.observe_eq, Structural.summary, ← SimpleShapes.observe_eq,
    StructuralPlacement.source_shapes, StructuralPlacementShapes.shapes_eq]

theorem usedRows_eq : RowResources.usedRows candidate = 1911 := by
  unfold RowResources.usedRows
  rw [candidate_starts, ← SimpleShapes.starts_observe_native, ← SimpleShapes.observe_eq, shapes,
    StructuralPlacementData.starts_eq]
  exact placedRows_eq

def expected : RowResources.Vector :=
  { resources with
    queryEvaluations := 85, expressionMultiplications := 148, lookupInputTuples := 3,
    permutationColumns := 9, openedPolynomials := 59, instanceQueries := 2, blindingFactors := 8,
    usedRows := 1911 }

theorem measure_eq : RowResources.measure candidate = expected := by
  have queries : QueryResources.queryEvaluations candidate.source candidate.k = 85 := by
    decide +kernel
  have work : WorkResources.counts candidate.source candidate.k = ⟨148, 3, 9, 59, 2, 8⟩ := by
    decide +kernel
  unfold RowResources.measure expected
  rw [resources_eq, queries, work, usedRows_eq]

theorem admitted : Admitted candidate where
  supportedDomain := by decide +kernel
  publicColumns := by decide +kernel
  digestRows := by rw [usable_eq]; decide
  lookupCounts := by rw [usable_eq]; decide +kernel
  admission := Admission.native_admission
  v1Stated := by intro h; cases h
  constantsApart := by simp [candidate, noConstantColumns]
  points := by decide +kernel
  fits := by rw [usedRows_eq, usable_eq]; decide

end Challenge.MidnightSHA256Pareto.Baseline
