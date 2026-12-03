import Challenge.MidnightSHA256MultiBlock.BaselineChecked
import Midnight.SHA256.MultiBlock.Facts

/-! The 134-byte baseline: the stock synthesis at k = 13 under the Simple planner. -/
namespace Solution.MidnightSHA256MultiBlock

open Halo2 Midnight Challenge.MidnightSHA256MultiBlock
open Challenge.Instances.MidnightSHA256MultiBlock.Interface

@[reducible] def claimed : Challenge.MidnightSHA256Pareto.RowResources.Vector :=
  Baseline.expected SHA256.MultiBlock.Facts.facts.rows

def Config : Type := ConfigureCounts
def configure : Unit → Configure F Config := SHA256.Semantics.Preimage.configure
def synthesize : Config → Var Input F → Circuit F (Var Output F) :=
  ConfiguredBaseline.synthesizeFrom 134
noncomputable instance elaborated :
    ElaboratedCircuit F Unit Config Input Output configure synthesize :=
  Elaborated.elaborated 134 SHA256.MultiBlock.Facts.facts
def k : Nat := 13
def planner : Challenge.MidnightSHA256Pareto.Rust.Planner := .simple
def inputCells : InputCells 134 := ConfiguredBaseline.inputCells 134

abbrev candidate : Configured.Candidate 134 :=
  { Config := Config, configure := configure, synthesize := synthesize, k := k, planner := planner,
    inputCells := inputCells }

theorem soundness : FormalCircuit.Soundness (elaborated := elaborated) configure synthesize
    candidate.config (extract candidate.inputCells)
    (EnvAssumptions (Challenge.MidnightSHA256Pareto.Rust.usableRows candidate.compiled))
    Assumptions (Spec 134) := ConfiguredBaseline.soundness 134 elaborated
theorem completeness : FormalCircuit.Completeness (elaborated := elaborated) configure synthesize
    candidate.config (extract candidate.inputCells)
    (EnvAssumptions (Challenge.MidnightSHA256Pareto.Rust.usableRows candidate.compiled))
    Assumptions (ProverAssumptions 134) (ProverSpec 134) :=
  ConfiguredBaseline.completeness 134 elaborated

theorem mainCost : Challenge.MidnightSHA256Pareto.RowResources.measure candidate.compiled =
    claimed := Baseline.mainCost 134 SHA256.MultiBlock.Facts.facts
theorem admitted : Challenge.MidnightSHA256Pareto.Admitted candidate.compiled :=
  Baseline.admitted_of 134 (Admission.admission 134 SHA256.MultiBlock.Facts.facts) (Baseline.usedRows_eq 134 SHA256.MultiBlock.Facts.facts) SHA256.MultiBlock.Facts.facts.fits
theorem rowsHold : Rust.RowsHold 134 candidate.compiled := RowsHold.rowsHold 134
theorem exportable : Challenge.MidnightSHA256Pareto.Rust.Exportable candidate.compiled :=
  Exportable.exportable 134
theorem copyable : Copyable candidate.compiled.source candidate.inputCells :=
  ConfiguredBaseline.copyable 134

theorem checked : Configured.Checked candidate elaborated claimed :=
  BaselineChecked.checked 134 SHA256.MultiBlock.Facts.facts

end Solution.MidnightSHA256MultiBlock
