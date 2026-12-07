import Challenge.MidnightSHA256MultiBlock.BaselineChecked
import Challenge.MidnightSHA256MultiBlock.DistinctBaseline
import Midnight.SHA256.MultiBlock.L183.Facts

/-! The 183-byte baseline: the stock synthesis at k = 13 under the Simple planner. -/
namespace Solution.MidnightSHA256MultiBlock183

open Halo2 Midnight Challenge.MidnightSHA256MultiBlock
open Challenge.Instances.MidnightSHA256MultiBlock.Interface

-- Spelled exactly as the checker writes `Cost.lean`, which the comparator matches.
@[reducible] def claimed : Challenge.MidnightSHA256Pareto.RowResources.Vector :=
  { domainRows := 8192, adviceColumns := 8, fixedColumns := 41, quotientChunks := 4,
    lookupArguments := 2, lookupHelpers := 2, lookupTupleCells := 13, permutationProducts := 3,
    additiveArguments := 0, expressionOps := 335, queryEvaluations := 85,
    expressionMultiplications := 148, lookupInputTuples := 3, permutationColumns := 9,
    openedPolynomials := 59, instanceQueries := 2, blindingFactors := 8, usedRows := 5806 }
@[reducible] def claimedDistinct : Challenge.MidnightSHA256MultiBlock.DistinctResources.Counts :=
  { distinctMultiplications := 143, distinctAdditions := 171 }

def Config : Type := ConfigureCounts
def configure : Unit → Configure F Config := SHA256.Semantics.Preimage.configure
def synthesize : Config → Var Input F → Circuit F (Var Output F) :=
  ConfiguredBaseline.synthesizeFrom 183
noncomputable instance elaborated :
    ElaboratedCircuit F Unit Config Input Output configure synthesize :=
  Elaborated.elaborated 183 SHA256.MultiBlock.L183.Facts.facts
def k : Nat := 13
def planner : Challenge.MidnightSHA256Pareto.Rust.Planner := .simple
def inputCells : InputCells 183 := ConfiguredBaseline.inputCells 183

abbrev candidate : Configured.Candidate 183 :=
  { Config := Config, configure := configure, synthesize := synthesize, k := k, planner := planner,
    inputCells := inputCells }

theorem soundness : FormalCircuit.Soundness (elaborated := elaborated) configure synthesize
    candidate.config (extract candidate.inputCells)
    (EnvAssumptions (Challenge.MidnightSHA256Pareto.Rust.usableRows candidate.compiled))
    Assumptions (Spec 183) := ConfiguredBaseline.soundness 183 elaborated
theorem completeness : FormalCircuit.Completeness (elaborated := elaborated) configure synthesize
    candidate.config (extract candidate.inputCells)
    (EnvAssumptions (Challenge.MidnightSHA256Pareto.Rust.usableRows candidate.compiled))
    Assumptions (ProverAssumptions 183) (ProverSpec 183) :=
  ConfiguredBaseline.completeness 183 elaborated

theorem mainCost : Challenge.MidnightSHA256Pareto.RowResources.measure candidate.compiled =
    claimed := Baseline.mainCost 183 SHA256.MultiBlock.L183.Facts.facts
theorem admitted : Challenge.MidnightSHA256Pareto.Admitted candidate.compiled :=
  Baseline.admitted_of 183 (Admission.admission 183 SHA256.MultiBlock.L183.Facts.facts) (Baseline.usedRows_eq 183 SHA256.MultiBlock.L183.Facts.facts) SHA256.MultiBlock.L183.Facts.facts.fits
theorem rowsHold : Rust.RowsHold 183 candidate.compiled := RowsHold.rowsHold 183
theorem exportable : Challenge.MidnightSHA256Pareto.Rust.Exportable candidate.compiled :=
  Exportable.exportable 183
theorem copyable : Copyable candidate.compiled.source candidate.inputCells :=
  ConfiguredBaseline.copyable 183

theorem checked : Configured.Checked candidate elaborated claimed :=
  BaselineChecked.checked 183 SHA256.MultiBlock.L183.Facts.facts
theorem distinctCost : Challenge.MidnightSHA256MultiBlock.DistinctResources.measure
    candidate.compiled = claimedDistinct :=
  DistinctBaseline.distinctCost 183

end Solution.MidnightSHA256MultiBlock183
