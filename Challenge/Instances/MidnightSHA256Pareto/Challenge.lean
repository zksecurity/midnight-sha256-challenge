import Challenge.Instances.MidnightSHA256Pareto.Interface
import Challenge.MidnightSHA256Pareto.Configured
import MidnightSHA256Pareto.Cost

/-!
Trusted statements for the `MidnightSHA256Pareto` instance; the solution gives every hole under
`Solution.MidnightSHA256Pareto` exactly these types. Soundness and completeness are Clean's own
statements at the config Rust synthesizes with, the assumptions and spec fixed by `Interface`, and
the extractor reading the cells `inputCells` declares: byte `i` of the message, region index counted
from the circuit's first region. The Rust theorems are about the circuit with the digest published
(`Configured.publish`). There is no `formalCircuit`: Clean's structure quantifies over every
config, and the declared cells are this one's. The other theorems are what Rust's keygen
and prover need beyond Clean; soundness assumes none of them. Copy `candidate` verbatim, since the
statements mention it, so the comparator compares its value, and vk-export derives the key from it;
it is an `abbrev` because a `def`'s reducibility height would depend on the holes. `checked` keeps
its statement. `Cost` supplies `claimed`, which the checker overwrites.
-/

namespace Solution.MidnightSHA256Pareto

open Halo2 Midnight Challenge.MidnightSHA256Pareto
open Challenge.Instances.MidnightSHA256Pareto.Interface

def Config : Type := sorry
def configure : Unit → Configure F Config := sorry
def synthesize : Config → Var Input F → Circuit F (Var Output F) := sorry
instance elaborated : ElaboratedCircuit F Unit Config Input Output configure synthesize := sorry
def k : Nat := sorry
def planner : Rust.Planner := sorry
def inputCells : InputCells := sorry

abbrev candidate : Configured.Candidate :=
  { Config := Config, configure := configure, synthesize := synthesize, k := k, planner := planner,
    inputCells := inputCells }

theorem soundness : FormalCircuit.Soundness (elaborated := elaborated) configure synthesize
    candidate.config (extract candidate.inputCells)
    (EnvAssumptions (Rust.usableRows candidate.compiled))
    Assumptions Spec := sorry
theorem completeness : FormalCircuit.Completeness (elaborated := elaborated) configure synthesize
    candidate.config (extract candidate.inputCells)
    (EnvAssumptions (Rust.usableRows candidate.compiled))
    Assumptions ProverAssumptions ProverSpec := sorry

theorem mainCost : RowResources.measure candidate.compiled = claimed := sorry
theorem admitted : Admitted candidate.compiled := sorry
theorem rowsHold : Rust.RowsHold candidate.compiled := sorry
theorem exportable : Rust.Exportable candidate.compiled := sorry
theorem copyable : Copyable candidate.compiled.source candidate.inputCells := sorry

theorem checked : Configured.Checked candidate elaborated claimed := sorry

end Solution.MidnightSHA256Pareto
