import Challenge.MidnightSHA256Pareto.RowResources
import Challenge.MidnightSHA256MultiBlock.DistinctResources
namespace Solution.MidnightSHA256MultiBlock183
@[reducible] def claimed : Challenge.MidnightSHA256Pareto.RowResources.Vector :=
  { domainRows := 8192, adviceColumns := 8, fixedColumns := 41, quotientChunks := 4,
    lookupArguments := 2, lookupHelpers := 2, lookupTupleCells := 13, permutationProducts := 3,
    additiveArguments := 0, expressionOps := 335, queryEvaluations := 85,
    expressionMultiplications := 148, lookupInputTuples := 3, permutationColumns := 9,
    openedPolynomials := 59, instanceQueries := 2, blindingFactors := 8, usedRows := 5806 }
@[reducible] def claimedDistinct : Challenge.MidnightSHA256MultiBlock.DistinctResources.Counts :=
  { distinctMultiplications := 143, distinctAdditions := 171 }
end Solution.MidnightSHA256MultiBlock183
