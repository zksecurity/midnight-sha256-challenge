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

set_option maxRecDepth 100000 in
theorem exportable : Rust.Exportable candidate := by
  unfold Rust.Exportable
  rw [operations_eq, Preimage.formal_operations]
  unfold Preimage.circuit
  decide +kernel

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
