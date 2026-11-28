import Challenge.MidnightSHA256Pareto.WorkResources
import Challenge.MidnightSHA256Pareto.Rust
import Clean.Halo2.Keygen.FloorPlanner.V1Correctness

/-! The planned layout height, so advice commitments can be charged by the rows a
candidate actually uses rather than the whole domain, and the full measure. -/
namespace Challenge.MidnightSHA256Pareto.RowResources
open Halo2 Halo2.FloorPlanner

/-- Maximum over regions of planned start plus region height, using the placement
`Rust.place` assigns. Deferred constants sit in fixed columns and are not charged. -/
def usedRows (candidate : Rust.Candidate) : Nat :=
  V1.slottedSummaryEndFrom (synthesisSummary (Rust.operations candidate)).regionShapes
    (Rust.starts candidate)

/-- Every count, one field per claimed metric; field names are the claim's keys in camel case. -/
structure Vector extends Resources.Vector, WorkResources.Counts where
  queryEvaluations : Nat
  usedRows : Nat
  deriving DecidableEq, Repr

def measure (c : Rust.Candidate) : Vector :=
  { Resources.measure c.source c.k, WorkResources.counts c.source c.k with
    queryEvaluations := QueryResources.queryEvaluations c.source c.k
    usedRows := usedRows c }

end Challenge.MidnightSHA256Pareto.RowResources
