import Challenge.MidnightSHA256MultiBlock.Elaborated
import Challenge.MidnightSHA256MultiBlock.RowsHold

/-! The stock 134-byte candidate meets the contract, given the one fact still open: the admission
certificate. -/
namespace Challenge.MidnightSHA256MultiBlock.BaselineChecked
open Halo2 Midnight Challenge.MidnightSHA256MultiBlock

theorem checked
    (certificate : Nonempty (Chips.CertifiedCircuit.Certificate
      ConfiguredBaseline.candidate.compiled.source
      (MidnightSHA256Pareto.Rust.operations ConfiguredBaseline.candidate.compiled) 13
      (MidnightSHA256Pareto.Rust.layoutPlanner ConfiguredBaseline.candidate.compiled))) :
    Configured.Checked ConfiguredBaseline.candidate Elaborated.elaborated
      Baseline.expected :=
  { soundness := ConfiguredBaseline.soundness _
    completeness := ConfiguredBaseline.completeness _
    mainCost := Baseline.mainCost
    admitted := Baseline.admitted_of certificate Baseline.usedRows_eq
    rowsHold := RowsHold.rowsHold
    exportable := Exportable.exportable
    copyable := ConfiguredBaseline.copyable }

end Challenge.MidnightSHA256MultiBlock.BaselineChecked
