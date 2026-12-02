import Challenge.MidnightSHA256MultiBlock.Elaborated
import Challenge.MidnightSHA256MultiBlock.RowsHold
import Challenge.MidnightSHA256MultiBlock.Admission

/-! The stock 134-byte candidate meets the contract. -/
namespace Challenge.MidnightSHA256MultiBlock.BaselineChecked
open Halo2 Midnight Challenge.MidnightSHA256MultiBlock

theorem checked :
    Configured.Checked ConfiguredBaseline.candidate Elaborated.elaborated Baseline.expected :=
  { soundness := ConfiguredBaseline.soundness _
    completeness := ConfiguredBaseline.completeness _
    mainCost := Baseline.mainCost
    admitted := Baseline.admitted_of Admission.admission Baseline.usedRows_eq
    rowsHold := RowsHold.rowsHold
    exportable := Exportable.exportable
    copyable := ConfiguredBaseline.copyable }

end Challenge.MidnightSHA256MultiBlock.BaselineChecked
