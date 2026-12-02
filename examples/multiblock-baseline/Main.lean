import Challenge.MidnightSHA256MultiBlock.BaselineChecked

/-! The 134-byte baseline: the stock synthesis at k = 13 under the Simple planner. Draft: the two
`sorry`s are what remains, copy and read provenance of the data path and the admission
certificate. -/
namespace Solution.MidnightSHA256MultiBlock

open Halo2 Midnight Challenge.MidnightSHA256MultiBlock
open Challenge.Instances.MidnightSHA256MultiBlock.Interface

@[reducible] def claimed : Challenge.MidnightSHA256Pareto.RowResources.Vector := Baseline.expected

def Config : Type := ConfigureCounts
def configure : Unit → Configure F Config := SHA256.Semantics.Preimage.configure
def synthesize : Config → Var Input F → Circuit F (Var Output F) := ConfiguredBaseline.synthesizeFrom
theorem consumed (self : RegionIndex) :
    (ConfiguredBaseline.main.operations self).ConsumedCellsAssigned self [] := sorry

noncomputable instance elaborated :
    ElaboratedCircuit F Unit Config Input Output configure synthesize :=
  Elaborated.elaborated consumed
def k : Nat := 13
def planner : Challenge.MidnightSHA256Pareto.Rust.Planner := .simple
def inputCells : InputCells := ConfiguredBaseline.inputCells

abbrev candidate : Configured.Candidate :=
  { Config := Config, configure := configure, synthesize := synthesize, k := k, planner := planner,
    inputCells := inputCells }

theorem certificate : Nonempty (Chips.CertifiedCircuit.Certificate candidate.compiled.source
    (Challenge.MidnightSHA256Pareto.Rust.operations candidate.compiled) 13
    (Challenge.MidnightSHA256Pareto.Rust.layoutPlanner candidate.compiled)) := sorry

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
  Baseline.admitted_of certificate Baseline.usedRows_eq
theorem rowsHold : Rust.RowsHold candidate.compiled := RowsHold.rowsHold
theorem exportable : Challenge.MidnightSHA256Pareto.Rust.Exportable candidate.compiled :=
  Exportable.exportable
theorem copyable : Copyable candidate.compiled.source candidate.inputCells :=
  ConfiguredBaseline.copyable

theorem checked : Configured.Checked candidate elaborated claimed :=
  BaselineChecked.checked consumed certificate

end Solution.MidnightSHA256MultiBlock
