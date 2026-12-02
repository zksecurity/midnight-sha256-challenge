import Challenge.MidnightSHA256Pareto.ConfiguredBaseline

/-! The baseline: `ConfiguredBaseline`'s program and synthesis, at k = 13 under the Simple
planner. -/
namespace Solution.MidnightSHA256Pareto

open Halo2 Midnight Midnight.SHA256.Semantics Challenge.MidnightSHA256Pareto
open Challenge.Instances.MidnightSHA256Pareto.Interface

@[reducible] def claimed : RowResources.Vector :=
  { domainRows := 8192, adviceColumns := 8, fixedColumns := 41, quotientChunks := 4,
    lookupArguments := 2, lookupHelpers := 2, lookupTupleCells := 13, permutationProducts := 3,
    additiveArguments := 0, expressionOps := 335, queryEvaluations := 85,
    expressionMultiplications := 148, lookupInputTuples := 3, permutationColumns := 9,
    openedPolynomials := 59, instanceQueries := 2, blindingFactors := 8, usedRows := 1911 }

def Config : Type := ConfigureCounts
def configure : Unit → Configure F Config := Preimage.configure
def synthesize : Config → Var Input F → Circuit F (Var Output F) := ConfiguredBaseline.synthesizeFrom
noncomputable instance elaborated :
    ElaboratedCircuit F Unit Config Input Output configure synthesize :=
  ConfiguredBaseline.elaborated
def k : Nat := 13
def planner : Rust.Planner := .simple
def inputCells : InputCells := ConfiguredBaseline.inputCells

abbrev candidate : Configured.Candidate :=
  { Config := Config, configure := configure, synthesize := synthesize, k := k, planner := planner,
    inputCells := inputCells }

theorem soundness : FormalCircuit.Soundness (elaborated := elaborated) configure synthesize
    candidate.config (extract candidate.inputCells)
    (EnvAssumptions (Rust.usableRows candidate.compiled))
    Assumptions Spec := ConfiguredBaseline.soundness
theorem completeness : FormalCircuit.Completeness (elaborated := elaborated) configure synthesize
    candidate.config (extract candidate.inputCells)
    (EnvAssumptions (Rust.usableRows candidate.compiled))
    Assumptions ProverAssumptions ProverSpec := ConfiguredBaseline.completeness

theorem mainCost : RowResources.measure candidate.compiled = claimed := ConfiguredBaseline.mainCost
theorem admitted : Admitted candidate.compiled := ConfiguredBaseline.admitted
theorem rowsHold : Rust.RowsHold candidate.compiled := ConfiguredBaseline.rowsHold
theorem exportable : Rust.Exportable candidate.compiled := ConfiguredBaseline.exportable
theorem copyable : Copyable candidate.compiled.source candidate.inputCells :=
  ConfiguredBaseline.copyable

theorem checked : Configured.Checked candidate elaborated claimed :=
  { soundness, completeness, mainCost, admitted, rowsHold, exportable, copyable }

end Solution.MidnightSHA256Pareto
