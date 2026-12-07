import Challenge.MidnightSHA256MultiBlock.ConfiguredBaseline
import Challenge.MidnightSHA256MultiBlock.DistinctResources

/-! The stock candidate's distinct calculations, at every message length: they read only the
source, which is the 24-byte board's (`ConfiguredBaseline.source_eq`). -/
namespace Challenge.MidnightSHA256MultiBlock.DistinctBaseline
open Midnight Midnight.SHA256

theorem ofSource_eq : DistinctResources.ofSource configured.finalize = ⟨143, 171⟩ := by
  decide +kernel

theorem distinctCost (n : Nat) :
    DistinctResources.measure (ConfiguredBaseline.candidate n).compiled = ⟨143, 171⟩ := by
  unfold DistinctResources.measure
  rw [ConfiguredBaseline.source_eq n]
  exact ofSource_eq

end Challenge.MidnightSHA256MultiBlock.DistinctBaseline
