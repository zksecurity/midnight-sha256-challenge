import Challenge.MidnightSHA256Pareto.QueryResources

/-! Six further source-derived counts, enough to evaluate the work view W from
certified data. W is a proxy for midnight-zk's prover work in scalar-field
multiplications over the certified counts, approximate where the counts do not
determine the exact figure. All are raw counts; weights and formulas belong to
the UI's cost views, not to this contract. -/
namespace Challenge.MidnightSHA256Pareto.WorkResources
open Midnight Midnight.Keygen

/-- Multiplication-like nodes: products and constant scalings. Additions and
negations are the rest of `Resources.arithmeticOps`. -/
def multiplications : Halo2.RichExpression F → Nat
  | .constant _ | .fixed _ | .advice _ | .instance _ | .selector _ => 0
  | .negated a => multiplications a
  | .scaled a _ => multiplications a + 1
  | .sum a b => multiplications a + multiplications b
  | .product a b => multiplications a + multiplications b + 1

/-- Over the trees `Resources.measure`'s `expressionOps` counts. A gate polynomial costs at least
one multiplication because Rust folds each into the quotient, and a `without_selector` or folded
body may have no product. -/
def expressionMultiplications (source : CS) : Nat :=
  ((Resources.countedTrees source.finalize).map fun (gate, tree) =>
    if gate then max 1 (multiplications tree) else multiplications tree).sum

structure Counts where
  expressionMultiplications : Nat
  lookupInputTuples : Nat
  permutationColumns : Nat
  openedPolynomials : Nat
  instanceQueries : Nat
  blindingFactors : Nat
  deriving DecidableEq, Repr

/-- Opened polynomials are the nonempty query sets of the transcript model plus
one permutation-fixed polynomial per equality-enabled column, each opened at x. -/
def counts (source : CS) (k : Nat) : Counts :=
  { expressionMultiplications := expressionMultiplications source
    lookupInputTuples := (source.finalize.lookups.toList.map (·.inputs.size)).sum
    permutationColumns := source.permutation.size
    openedPolynomials := (QueryResources.querySets source k).length + source.permutation.size
    instanceQueries := source.finalize.instanceQueries.size
    blindingFactors := source.blindingFactors }

end Challenge.MidnightSHA256Pareto.WorkResources
