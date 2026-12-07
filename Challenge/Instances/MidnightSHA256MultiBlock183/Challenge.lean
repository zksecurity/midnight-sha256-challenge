import Challenge.Instances.MidnightSHA256MultiBlock.Interface
import Challenge.MidnightSHA256MultiBlock.Configured
import Challenge.MidnightSHA256MultiBlock.DistinctResources
import MidnightSHA256MultiBlock183.Cost

/-!
Trusted statements for the `MidnightSHA256MultiBlock` instance, the 24-byte board's
(`MidnightSHA256Pareto.Challenge`) at a 183-byte message: the solution gives every hole under
`Solution.MidnightSHA256MultiBlock` exactly these types. `inputCells` declares where byte `i` of the
message sits, region index counted from the circuit's first region. Copy `candidate` verbatim.
`Cost` supplies `claimed` and `claimedDistinct`, which the checker overwrites; `distinctCost`
certifies the distinct calculations the work score prices.
-/

namespace Solution.MidnightSHA256MultiBlock183

open Halo2 Midnight Challenge.MidnightSHA256MultiBlock
open Challenge.Instances.MidnightSHA256MultiBlock.Interface

def Config : Type := sorry
def configure : Unit → Configure F Config := sorry
def synthesize : Config → Var Input F → Circuit F (Var Output F) := sorry
instance elaborated : ElaboratedCircuit F Unit Config Input Output configure synthesize := sorry
def k : Nat := sorry
def planner : Challenge.MidnightSHA256Pareto.Rust.Planner := sorry
def inputCells : InputCells 183 := sorry

abbrev candidate : Configured.Candidate 183 :=
  { Config := Config, configure := configure, synthesize := synthesize, k := k, planner := planner,
    inputCells := inputCells }

theorem soundness : FormalCircuit.Soundness (elaborated := elaborated) configure synthesize
    candidate.config (extract candidate.inputCells)
    (EnvAssumptions (Challenge.MidnightSHA256Pareto.Rust.usableRows candidate.compiled))
    Assumptions (Spec 183) := sorry
theorem completeness : FormalCircuit.Completeness (elaborated := elaborated) configure synthesize
    candidate.config (extract candidate.inputCells)
    (EnvAssumptions (Challenge.MidnightSHA256Pareto.Rust.usableRows candidate.compiled))
    Assumptions (ProverAssumptions 183) (ProverSpec 183) := sorry

theorem mainCost : Challenge.MidnightSHA256Pareto.RowResources.measure candidate.compiled =
    claimed := sorry
theorem admitted : Challenge.MidnightSHA256Pareto.Admitted candidate.compiled := sorry
theorem rowsHold : Rust.RowsHold 183 candidate.compiled := sorry
theorem exportable : Challenge.MidnightSHA256Pareto.Rust.Exportable candidate.compiled := sorry
theorem copyable : Copyable candidate.compiled.source candidate.inputCells := sorry

theorem checked : Configured.Checked candidate elaborated claimed := sorry
theorem distinctCost : Challenge.MidnightSHA256MultiBlock.DistinctResources.measure
    candidate.compiled = claimedDistinct := sorry

end Solution.MidnightSHA256MultiBlock183
