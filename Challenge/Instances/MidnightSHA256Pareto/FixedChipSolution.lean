import Solution.MidnightSHA256Pareto.Main

/-! The pinned exporter panics on a missing declaration. Checking the names while building
the submitted solution gives an ordinary elaboration error before export. The comparator
checks the statements, definitions, proofs and axioms. -/

#check @Solution.MidnightSHA256Pareto.soundness
#check @Solution.MidnightSHA256Pareto.completeness
#check @Solution.MidnightSHA256Pareto.mainCost
#check @Solution.MidnightSHA256Pareto.admitted
#check @Solution.MidnightSHA256Pareto.rowsHold
#check @Solution.MidnightSHA256Pareto.generates
#check @Solution.MidnightSHA256Pareto.dependencies
#check @Solution.MidnightSHA256Pareto.checked
#check @Solution.MidnightSHA256Pareto.fixedChip

#check @Solution.MidnightSHA256Pareto.Config
#check @Solution.MidnightSHA256Pareto.configure
#check @Solution.MidnightSHA256Pareto.synthesize
#check @Solution.MidnightSHA256Pareto.elaborated
#check @Solution.MidnightSHA256Pareto.k
#check @Solution.MidnightSHA256Pareto.planner
