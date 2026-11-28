import MidnightSHA256Pareto.Challenge
import Challenge.MidnightSHA256Pareto.FixedChip

namespace Solution.MidnightSHA256Pareto

/-- The circuit uses the stock SHA-256 chip to produce the public digest. -/
theorem fixedChip : Challenge.MidnightSHA256FixedChip.UsesFixedChip candidate := sorry

end Solution.MidnightSHA256Pareto
