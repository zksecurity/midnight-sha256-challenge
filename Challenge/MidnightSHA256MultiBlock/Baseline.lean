import Challenge.MidnightSHA256MultiBlock.Exportable
import Midnight.SHA256.MultiBlock.Generated
import Midnight.SHA256.Admission.Configuration

/-! The stock candidate's resource measure at any message length. Every count but the used rows
depends only on the source and `k`, which are the 24-byte board's (`ConfiguredBaseline.source_eq`),
so the 24-byte values carry over; the used rows come from the length's checked stage shapes
(`MultiBlock.Generated`). -/
namespace Challenge.MidnightSHA256MultiBlock.Baseline
open Halo2 Midnight Midnight.SHA256
open Challenge.MidnightSHA256Pareto

def expected (rows : Nat) : RowResources.Vector :=
  { domainRows := 8192, adviceColumns := 8, fixedColumns := 41, quotientChunks := 4,
    lookupArguments := 2, lookupHelpers := 2, lookupTupleCells := 13, permutationProducts := 3,
    additiveArguments := 0, expressionOps := 335, queryEvaluations := 85,
    expressionMultiplications := 148, lookupInputTuples := 3, permutationColumns := 9,
    openedPolynomials := 59, instanceQueries := 2, blindingFactors := 8, usedRows := rows }

theorem resources_eq : Resources.measure configured 13 = ⟨8192, 8, 41, 4, 2, 2, 13, 3, 0, 335⟩ := by
  decide +kernel

theorem queries_eq : QueryResources.queryEvaluations configured 13 = 85 := by
  decide +kernel

theorem work_eq : WorkResources.counts configured 13 = ⟨148, 3, 9, 59, 2, 8⟩ := by
  decide +kernel

variable (n : Nat)

/-- The measure, given the used rows. -/
theorem measure_eq {r : Nat}
    (rows : RowResources.usedRows (ConfiguredBaseline.candidate n).compiled = r) :
    RowResources.measure (ConfiguredBaseline.candidate n).compiled = expected r := by
  unfold RowResources.measure
  rw [rows, (ConfiguredBaseline.source_eq n),
    show (ConfiguredBaseline.candidate n).compiled.k = 13 from rfl, resources_eq, queries_eq, work_eq]
  rfl

open Midnight.Math.FloorPlanner Halo2.FloorPlanner in
private theorem observe_keep (ops : Operations F) :
    SimpleShapes.observe (ops.filter (!Configured.isLoad ·)) = SimpleShapes.observe ops := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | region name body =>
      rw [List.filter_cons_of_pos (by rfl)]
      exact congrArg (List.cons _) ih
    | constrainInstance cell column row =>
      rw [List.filter_cons_of_pos (by rfl)]
      exact ih
    | loadTable table values =>
      rw [List.filter_cons_of_neg (by simp [Configured.isLoad])]
      exact ih

open Midnight.Math.FloorPlanner in
private theorem observe_loads (ops : Operations F) :
    SimpleShapes.observe (ops.filter Configured.isLoad) = [] := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | region name body =>
      rw [List.filter_cons_of_neg (by simp [Configured.isLoad])]
      exact ih
    | constrainInstance cell column row =>
      rw [List.filter_cons_of_neg (by simp [Configured.isLoad])]
      exact ih
    | loadTable table values =>
      rw [List.filter_cons_of_pos (by rfl)]
      exact ih

open Midnight.Math.FloorPlanner in
private theorem observe_expose (outputs : Array (AssignedCell F)) (self : RegionIndex) :
    SimpleShapes.observe ((SHA256.Semantics.Preimage.expose outputs).operations self) = [] := by
  rw [SHA256.Semantics.Preimage.expose_operations]
  generalize List.range outputs.size = indices
  induction indices with
  | nil => rfl
  | cons _ _ ih => exact ih

open Midnight.Math.FloorPlanner in
theorem observe_operations (G : MultiBlock.Generated n) :
    SimpleShapes.observe (Rust.operations (ConfiguredBaseline.candidate n).compiled) = G.shapes := by
  unfold Rust.operations
  show SimpleShapes.observe ((Configured.publish
    (ConfiguredBaseline.synthesizeFrom n (ConfiguredBaseline.candidate n).config ())).operations 0) = _
  rw [ConfiguredBaseline.config_eq, ConfiguredBaseline.synthesizeFrom_empty]
  show SimpleShapes.observe
    (List.filter (!Configured.isLoad ·) ((ConfiguredBaseline.main n).operations 0) ++
      ((SHA256.Semantics.Preimage.expose ((ConfiguredBaseline.main n).output 0).toArray).operations
          ((ConfiguredBaseline.main n).nextRegionIndex 0) ++
        List.filter Configured.isLoad ((ConfiguredBaseline.main n).operations 0))) = _
  rw [SimpleShapes.observe_append, SimpleShapes.observe_append, observe_keep, observe_expose,
    observe_loads, ConfiguredBaseline.main_operations, SimpleShapes.observe_append,
    G.observe]
  have tables : ∀ n, SimpleShapes.observe
      (SHA256.Semantics.Preimage.tables.operations n : Operations F) = [] := fun _ => rfl
  rw [tables]
  simp

open Midnight.Math.FloorPlanner Halo2.FloorPlanner in
theorem usedRows_eq (G : MultiBlock.Generated n) :
    RowResources.usedRows (ConfiguredBaseline.candidate n).compiled = G.rows := by
  unfold RowResources.usedRows
  have starts : Rust.starts (ConfiguredBaseline.candidate n).compiled =
      SimpleFloorPlanner.starts (Rust.operations (ConfiguredBaseline.candidate n).compiled) := by
    change Chips.Layout.Planner.simple.starts (ConfiguredBaseline.candidate n).compiled.source.constantColumn
      _ = _
    rw [(ConfiguredBaseline.source_eq n), SHA256.Admission.constantColumn]
    rfl
  rw [starts, ← SimpleShapes.starts_observe_native, ← SimpleShapes.observe_eq, observe_operations n G]
  exact G.plannedRows

theorem mainCost (G : MultiBlock.Generated n) :
    RowResources.measure (ConfiguredBaseline.candidate n).compiled = expected G.rows :=
  measure_eq n (usedRows_eq n G)

theorem noConstantColumns : configured.constantColumns = #[] := by decide +kernel

/-- Admission, given the certificate over the operations and the used rows, which must fit. Every other
field reads only the source, `k` and the usable rows, as at 24 bytes. -/
theorem admitted_of
    (certificate : Nonempty (Chips.CertifiedCircuit.Certificate
      (ConfiguredBaseline.candidate n).compiled.source
      (Rust.operations (ConfiguredBaseline.candidate n).compiled) 13
      (Rust.layoutPlanner (ConfiguredBaseline.candidate n).compiled)))
    {r : Nat} (rows : RowResources.usedRows (ConfiguredBaseline.candidate n).compiled = r)
    (fit : r ≤ 8183) :
    Admitted (ConfiguredBaseline.candidate n).compiled where
  supportedDomain := by
    rw [show (ConfiguredBaseline.candidate n).compiled.k = 13 from rfl, (ConfiguredBaseline.source_eq n)]
    decide +kernel
  publicColumns := by rw [(ConfiguredBaseline.source_eq n)]; decide +kernel
  digestRows := by rw [(ConfiguredBaseline.usable_eq n)]; decide
  lookupCounts := by
    rw [(ConfiguredBaseline.usable_eq n), (ConfiguredBaseline.source_eq n)]
    decide +kernel
  admission := certificate
  v1Stated := by intro h; cases h
  constantsApart := by
    rw [(ConfiguredBaseline.source_eq n), noConstantColumns]
    simp
  points := by
    rw [(ConfiguredBaseline.usable_eq n),
      show (ConfiguredBaseline.candidate n).compiled.k = 13 from rfl, (ConfiguredBaseline.source_eq n)]
    decide +kernel
  fits := by rw [rows, (ConfiguredBaseline.usable_eq n)]; exact fit

end Challenge.MidnightSHA256MultiBlock.Baseline
