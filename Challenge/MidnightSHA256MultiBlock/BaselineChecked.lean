import Challenge.MidnightSHA256MultiBlock.Elaborated
import Challenge.MidnightSHA256MultiBlock.RowsHold
import Challenge.MidnightSHA256MultiBlock.Admission

/-! The stock candidate meets the contract at every message length whose checkpoint modules were
generated (`MultiBlock.Generated`). -/
namespace Challenge.MidnightSHA256MultiBlock.BaselineChecked
open Halo2 Midnight Challenge.MidnightSHA256MultiBlock

theorem checked (n : Nat) (G : SHA256.MultiBlock.Generated n) :
    Configured.Checked (ConfiguredBaseline.candidate n) (Elaborated.elaborated n G)
      (Baseline.expected G.rows) :=
  { soundness := ConfiguredBaseline.soundness n _
    completeness := ConfiguredBaseline.completeness n _
    mainCost := Baseline.mainCost n G
    admitted := Baseline.admitted_of n (Admission.admission n G) (Baseline.usedRows_eq n G) G.fits
    rowsHold := RowsHold.rowsHold n
    exportable := Exportable.exportable n
    copyable := ConfiguredBaseline.copyable n }

end Challenge.MidnightSHA256MultiBlock.BaselineChecked
