import Challenge.MidnightSHA256Pareto.Resources
import Mathlib.Data.List.Sort

/-! Source-derived query accounting. This module contains raw measurements;
formula weights and estimated costs are presentation data. -/
namespace Challenge.MidnightSHA256Pareto.QueryResources
open Midnight.Keygen

/-- A column's opening points as rotations mod `domain`: Rust groups openings by the field
point `ω^rotation` (`construct_intermediate_sets`, poly/kzg/utils.rs). -/
private def rotations (domain : Int) (queries : Array (Nat × Int)) (column : Nat) : List Int :=
  ((queries.filter (·.1 == column)).toList.map (·.2 % domain)).insertionSort (· ≤ ·)

private def columnSets (domain : Int) (count : Nat) (queries : Array (Nat × Int)) :
    List (List Int) :=
  (List.range count).map (rotations domain queries)

/-- Whether no column is queried twice at one point. Rust registers queries by exact rotation, but
`construct_intermediate_sets` rejects a repeated (polynomial, point) with `DuplicatedQuery`
(poly/kzg/utils.rs:57-59), which `create_proof` returns as `ConstraintSystemFailure`. -/
def pointsDistinct (k : Nat) (queries : Array (Nat × Int)) : Bool :=
  decide (queries.toList.map fun (column, rotation) =>
    (column, rotation % ((2 ^ k : Nat) : Int))).Nodup

/-- Whether `verify_proof` can evaluate the instance queries: it builds Lagrange values over
`-max .. len + |min|` in `i32` (verifier.rs:151-170), with `max ≥ 0 ≥ min` and `len ≤ usable`. The
`2^k` bound is conservative (a rotation past `2^k` equals a smaller one on the domain): it keeps that
vector at most `2^k + len` long. -/
def instanceSpanFits (k usable : Nat) (queries : Array (Nat × Int)) : Bool :=
  let rotations := queries.toList.map (·.2)
  let span := rotations.foldl max 0 - rotations.foldl min 0
  span ≤ ((2 ^ k : Nat) : Int) && span + usable < 2 ^ 31

/-- Native argument query accounting, including LogUp and additive batches.
The last permutation accumulator omits the usable-row rotation. Empty query sets
are discarded before distinct opening sets are counted. Rotations are reduced mod 2^k, so the
permutation's rotation -(b+1) is `usable` and a column opened there shares its set, as in Rust. -/
def querySets (source : CS) (k : Nat) : List (List Int) :=
  let r := Resources.measure source k
  let domain : Int := (2 ^ k : Nat)
  let usable : Int := (2 ^ k - (source.blindingFactors + 1) : Nat)
  let permutationSets : List (List Int) :=
    if r.permutationProducts = 0 then [] else
      List.replicate (r.permutationProducts - 1) ([0, 1, usable].insertionSort (· ≤ ·)) ++ [[0, 1]]
  let lookupSets : List (List Int) :=
    List.replicate (r.lookupHelpers + r.lookupArguments) [0] ++
      List.replicate r.lookupArguments [0, 1]
  (columnSets domain r.adviceColumns source.finalize.adviceQueries ++
    columnSets domain source.finalize.numFixed source.finalize.fixedQueries ++ lookupSets ++
    permutationSets ++ List.replicate r.additiveArguments [0] ++ [[0]]).filter
      (fun (points : List Int) => !points.isEmpty)

/-- Scalar evaluations and opening-set evaluations in the pinned transcript model. -/
def queryEvaluations (source : CS) (k : Nat) : Nat :=
  let r := Resources.measure source k
  source.finalize.adviceQueries.size + source.finalize.fixedQueries.size +
    source.permutation.size + (3 * r.permutationProducts - 1) + r.lookupHelpers +
    3 * r.lookupArguments + r.additiveArguments + (querySets source k).eraseDups.length

end Challenge.MidnightSHA256Pareto.QueryResources
