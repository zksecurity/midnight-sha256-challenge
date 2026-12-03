import Challenge.MidnightSHA256MultiBlock.BaselineChecked

/-! The 134-byte baseline: the stock synthesis at k = 13 under the Simple planner. -/
namespace Solution.MidnightSHA256MultiBlock

open Halo2 Midnight Challenge.MidnightSHA256MultiBlock
open Challenge.Instances.MidnightSHA256MultiBlock.Interface

-- Spelled exactly as the checker writes `Cost.lean`, which the comparator matches.
@[reducible] def claimed : Challenge.MidnightSHA256Pareto.RowResources.Vector :=
  { domainRows := 8192, adviceColumns := 8, fixedColumns := 41, quotientChunks := 4,
    lookupArguments := 2, lookupHelpers := 2, lookupTupleCells := 13, permutationProducts := 3,
    additiveArguments := 0, expressionOps := 335, queryEvaluations := 85,
    expressionMultiplications := 148, lookupInputTuples := 3, permutationColumns := 9,
    openedPolynomials := 59, instanceQueries := 2, blindingFactors := 8, usedRows := 5745 }

def Config : Type := ConfigureCounts
def configure : Unit → Configure F Config := SHA256.Semantics.Preimage.configure
def synthesize : Config → Var Input F → Circuit F (Var Output F) := ConfiguredBaseline.synthesizeFrom
noncomputable instance elaborated :
    ElaboratedCircuit F Unit Config Input Output configure synthesize :=
  Elaborated.elaborated
def k : Nat := 13
def planner : Challenge.MidnightSHA256Pareto.Rust.Planner := .simple
def inputCells : InputCells := ConfiguredBaseline.inputCells

abbrev candidate : Configured.Candidate :=
  { Config := Config, configure := configure, synthesize := synthesize, k := k, planner := planner,
    inputCells := inputCells }

theorem soundness : FormalCircuit.Soundness (elaborated := elaborated) configure synthesize
    candidate.config (extract candidate.inputCells)
    (EnvAssumptions (Challenge.MidnightSHA256Pareto.Rust.usableRows candidate.compiled))
    Assumptions Spec := ConfiguredBaseline.soundness elaborated
theorem completeness : FormalCircuit.Completeness (elaborated := elaborated) configure synthesize
    candidate.config (extract candidate.inputCells)
    (EnvAssumptions (Challenge.MidnightSHA256Pareto.Rust.usableRows candidate.compiled))
    Assumptions ProverAssumptions ProverSpec := ConfiguredBaseline.completeness elaborated

theorem mainCost : Challenge.MidnightSHA256Pareto.RowResources.measure candidate.compiled =
    claimed := Baseline.mainCost
theorem admitted : Challenge.MidnightSHA256Pareto.Admitted candidate.compiled :=
  Baseline.admitted_of Admission.admission Baseline.usedRows_eq
theorem rowsHold : Rust.RowsHold candidate.compiled := RowsHold.rowsHold
theorem exportable : Challenge.MidnightSHA256Pareto.Rust.Exportable candidate.compiled :=
  Exportable.exportable
theorem copyable : Copyable candidate.compiled.source candidate.inputCells :=
  ConfiguredBaseline.copyable

theorem checked : Configured.Checked candidate elaborated claimed :=
  BaselineChecked.checked

end Solution.MidnightSHA256MultiBlock
