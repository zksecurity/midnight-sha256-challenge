import Challenge.MidnightSHA256Pareto.Admitted
import Midnight.SHA256.WitnessPlacementCertificate
import Midnight.SHA256.WitnessExecutionSound
import Midnight.SHA256.Admission.Certificate
import Midnight.SHA256.WitnessComplete

/-! The native SHA-256 assertion as a Rust candidate, with every obligation Rust adds to Clean's
statements discharged for it at the baseline counts. -/
namespace Challenge.MidnightSHA256Pareto.Baseline
open Halo2 Halo2.FloorPlanner Midnight Midnight.SHA256 Midnight.SHA256.Semantics
open Midnight.Math.FloorPlanner Rust

attribute [local irreducible] configured Preimage.assertion Synthesis.operations
  WitnessCircuit.preimageCircuit Preimage.circuit

def candidate : Candidate := { source := configured, k := 13, circuit := Preimage.assertion }

theorem operations_eq : operations candidate = (Preimage.formal.synthesize () ()).operations 0 := rfl

theorem source_eq : operations candidate = WitnessExecution.source := by
  rw [WitnessExecution.source_eq]
  exact Preimage.assertion_operations 0

/-- SHA has no constants column, so Rust's Simple planner places regions as `starts`. -/
theorem candidate_starts :
    Rust.starts candidate = SimpleFloorPlanner.starts (operations candidate) := by
  change Chips.Layout.Planner.simple.starts configured.constantColumn (operations candidate) = _
  rw [Admission.constantColumn]
  rfl

theorem place_eq : place candidate = WitnessExecution.place := by
  funext region
  unfold place WitnessExecution.place
  rw [candidate_starts, source_eq, ← WitnessExecution.starts_eq_native]

theorem usable_eq : usableRows candidate = 8183 := by
  exact Admission.usableRows

private theorem tables_erased (ops : Operations F) (column : Nat) :
    tableValues (WitnessErasure.operations ops) column = tableValues ops column := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    simp only [WitnessErasure.operations] at ih
    cases op <;> simp only [WitnessErasure.operations, List.map_cons,
      WitnessErasure.operation, tableValues, ih]

private theorem tableValues_append (left right : Operations F) (column : Nat)
    (none : ∀ values, .loadTable ⟨⟨column⟩⟩ values ∉ left) :
    tableValues (left ++ right) column = tableValues right column := by
  induction left with
  | nil => rfl
  | cons op rest ih =>
    have restNone : ∀ values, .loadTable ⟨⟨column⟩⟩ values ∉ rest := by
      intro values member
      exact none values (List.mem_cons_of_mem _ member)
    cases op with
    | loadTable table values =>
      have different : ¬(table.inner.index = column ∧ values ≠ []) := by
        rintro ⟨same, -⟩
        cases table with
        | mk inner =>
          cases inner with
          | mk index =>
            cases same
            exact none values (by simp)
      simp only [List.cons_append, tableValues, ite_eq_right different]
      exact ih restNone
    | _ => simpa only [List.cons_append, tableValues] using ih restNone

private theorem source_tables (column : Nat) :
    tableValues (Synthesis.operations activation) column = WitnessInitial.tableValues column := by
  unfold Synthesis.operations
  rw [tableValues_append]
  · have bytes : byteRangeRows ≠ [] := by decide +kernel
    have spread : spreadRows ≠ [] := by decide +kernel
    have load : ∀ (index : Nat) (values : List F) (rest : Operations F), values ≠ [] →
        tableValues (.loadTable ⟨⟨index⟩⟩ values :: rest) column =
          if index = column then values else tableValues rest column := by
      intro index values rest nonempty
      by_cases same : index = column <;> simp only [tableValues, same, nonempty, ne_eq,
        not_false_eq_true, and_self, and_true, ite_true, ite_false]
    unfold Synthesis.tableOperations
    rw [load _ _ _ (by simpa using bytes), load _ _ _ (by simpa using bytes),
      load _ _ _ (by simpa using spread), load _ _ _ (by simpa using spread),
      load _ _ _ (by simpa using spread)]
    by_cases h11 : column = 11 <;> by_cases h12 : column = 12 <;>
      by_cases h13 : column = 13 <;> by_cases h14 : column = 14 <;>
      by_cases h15 : column = 15 <;>
      simp [tableValues, WitnessInitial.tableValues, h11, h12, h13, h14, h15, eq_comm]
  · intro values member
    unfold Synthesis.toOperations Chips.Synthesis.scheduleToOperations at member
    obtain ⟨step, _, same⟩ := List.mem_map.mp member
    cases step <;> cases same

private theorem candidate_tables (column : Nat) :
    tableValues (operations candidate) column = WitnessInitial.tableValues column := by
  have same := congrArg (fun ops => tableValues ops column) Admission.assertion_erased
  rw [tables_erased] at same
  exact same.trans (source_tables column)

theorem initial_eq (message : Spec.Message) (bytes : Spec.Bytes message) :
    initial candidate message = WitnessInitial.initial (WitnessInitial.hintFor message) := by
  have hint := WitnessInitial.hintFor_message message bytes
  have rows := usable_eq
  unfold initial WitnessInitial.initial
  simp only [candidate_tables, WitnessInitial.tableAt, hint, rows]
  congr 1
  congr 1
  funext column row
  cases column.kind <;> rfl

theorem assignments_eq : assignments candidate = WitnessExecution.scalarAssignments := by
  unfold assignments WitnessExecution.scalarAssignments
  rw [place_eq, source_eq]

theorem generated_eq (message : Spec.Message) (bytes : Spec.Bytes message) :
    generated candidate message = WitnessComplete.forMessage message := by
  unfold generated WitnessComplete.forMessage WitnessExecution.generated
  rw [place_eq, assignments_eq, initial_eq message bytes]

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

theorem generates : Rust.Generates candidate := by
  refine ⟨fun message bytes => ?_⟩
  rw [generated_eq message bytes, place_eq, operations_eq]
  exact (WitnessComplete.forMessage_correct message bytes).witnesses

/-- SHA has no `rows` gate and only stated lookups. -/
theorem rowsHold : Rust.RowsHold candidate :=
  fun _ _ _ _ _ constraints => (satisfied_of constraints).2

theorem dependencies : Rust.Ordered candidate := by
  unfold Rust.Ordered
  rw [place_eq, assignments_eq]
  exact WitnessDependencyCertificate.dependencyCheck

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
