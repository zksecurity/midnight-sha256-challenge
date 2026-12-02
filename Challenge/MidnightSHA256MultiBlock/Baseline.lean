import Challenge.MidnightSHA256MultiBlock.Exportable

/-! The stock 134-byte candidate's resource measure. Every count but the used rows depends only on
the source and `k`, which are the 24-byte board's (`ConfiguredBaseline.source_eq`), so the 24-byte
values carry over; the used rows are 5,745 by Rust's measurement and the Lean planner's evaluation
(`scratch/Rows.lean`), not yet proved here. -/
namespace Challenge.MidnightSHA256MultiBlock.Baseline
open Halo2 Midnight Midnight.SHA256
open Challenge.MidnightSHA256Pareto

def expected : RowResources.Vector :=
  { domainRows := 8192, adviceColumns := 8, fixedColumns := 41, quotientChunks := 4,
    lookupArguments := 2, lookupHelpers := 2, lookupTupleCells := 13, permutationProducts := 3,
    additiveArguments := 0, expressionOps := 335, queryEvaluations := 85,
    expressionMultiplications := 148, lookupInputTuples := 3, permutationColumns := 9,
    openedPolynomials := 59, instanceQueries := 2, blindingFactors := 8, usedRows := 5745 }

theorem resources_eq : Resources.measure configured 13 = ⟨8192, 8, 41, 4, 2, 2, 13, 3, 0, 335⟩ := by
  decide +kernel

theorem queries_eq : QueryResources.queryEvaluations configured 13 = 85 := by
  decide +kernel

theorem work_eq : WorkResources.counts configured 13 = ⟨148, 3, 9, 59, 2, 8⟩ := by
  decide +kernel

/-- The measure, given the used rows. -/
theorem measure_eq
    (rows : RowResources.usedRows ConfiguredBaseline.candidate.compiled = 5745) :
    RowResources.measure ConfiguredBaseline.candidate.compiled = expected := by
  unfold RowResources.measure
  rw [rows, ConfiguredBaseline.source_eq,
    show ConfiguredBaseline.candidate.compiled.k = 13 from rfl, resources_eq, queries_eq, work_eq]
  rfl

theorem noConstantColumns : configured.constantColumns = #[] := by decide +kernel

/-- Admission, given the certificate over the 134-byte operations and the used rows. Every other
field reads only the source, `k` and the usable rows, as at 24 bytes. -/
theorem admitted_of
    (certificate : Nonempty (Chips.CertifiedCircuit.Certificate
      ConfiguredBaseline.candidate.compiled.source
      (Rust.operations ConfiguredBaseline.candidate.compiled) 13
      (Rust.layoutPlanner ConfiguredBaseline.candidate.compiled)))
    (rows : RowResources.usedRows ConfiguredBaseline.candidate.compiled = 5745) :
    Admitted ConfiguredBaseline.candidate.compiled where
  supportedDomain := by
    rw [show ConfiguredBaseline.candidate.compiled.k = 13 from rfl, ConfiguredBaseline.source_eq]
    decide +kernel
  publicColumns := by rw [ConfiguredBaseline.source_eq]; decide +kernel
  digestRows := by rw [ConfiguredBaseline.usable_eq]; decide
  lookupCounts := by
    rw [ConfiguredBaseline.usable_eq, ConfiguredBaseline.source_eq]
    decide +kernel
  admission := certificate
  v1Stated := by intro h; cases h
  constantsApart := by
    rw [ConfiguredBaseline.source_eq, noConstantColumns]
    simp
  points := by
    rw [ConfiguredBaseline.usable_eq,
      show ConfiguredBaseline.candidate.compiled.k = 13 from rfl, ConfiguredBaseline.source_eq]
    decide +kernel
  fits := by rw [rows, ConfiguredBaseline.usable_eq]; decide

end Challenge.MidnightSHA256MultiBlock.Baseline
