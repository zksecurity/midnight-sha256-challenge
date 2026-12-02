import Challenge.MidnightSHA256MultiBlock.RowsHold

/-! The 134-byte baseline: the stock synthesis at k = 13 under the Simple planner. Draft: the three
`sorry`s are what remains, the elaborated structure (its structural facts at 1,932 regions), the
used rows (5,745, measured) and the admission certificate. -/
namespace Solution.MidnightSHA256MultiBlock

open Halo2 Midnight Challenge.MidnightSHA256MultiBlock
open Challenge.Instances.MidnightSHA256MultiBlock.Interface

@[reducible] def claimed : Challenge.MidnightSHA256Pareto.RowResources.Vector := Baseline.expected

def Config : Type := ConfigureCounts
def configure : Unit → Configure F Config := SHA256.Semantics.Preimage.configure
def synthesize : Config → Var Input F → Circuit F (Var Output F) := ConfiguredBaseline.synthesizeFrom
noncomputable instance elaborated :
    ElaboratedCircuit F Unit Config Input Output configure synthesize := sorry
def k : Nat := 13
def planner : Challenge.MidnightSHA256Pareto.Rust.Planner := .simple
def inputCells : InputCells := ConfiguredBaseline.inputCells

abbrev candidate : Configured.Candidate :=
  { Config := Config, configure := configure, synthesize := synthesize, k := k, planner := planner,
    inputCells := inputCells }

theorem usedRows :
    Challenge.MidnightSHA256Pareto.RowResources.usedRows candidate.compiled = 5745 := sorry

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
    claimed := Baseline.measure_eq usedRows
theorem admitted : Challenge.MidnightSHA256Pareto.Admitted candidate.compiled :=
  Baseline.admitted_of certificate usedRows
theorem rowsHold : Rust.RowsHold candidate.compiled := RowsHold.rowsHold
theorem exportable : Challenge.MidnightSHA256Pareto.Rust.Exportable candidate.compiled :=
  Exportable.exportable
theorem copyable : Copyable candidate.compiled.source candidate.inputCells :=
  ConfiguredBaseline.copyable

theorem checked : Configured.Checked candidate elaborated claimed :=
  { soundness, completeness, mainCost, admitted, rowsHold, exportable, copyable, closed := sorry }

end Solution.MidnightSHA256MultiBlock
