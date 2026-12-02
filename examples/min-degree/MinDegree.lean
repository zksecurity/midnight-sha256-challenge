import Solution.MidnightSHA256Pareto.BaselineTransfer

/-! The baseline program plus `set_minimum_degree(9)`: eight quotient limbs and two permutation
products instead of four and three, same stream and placement. Rust proof 3,920 bytes. The image
builds only the contract's closure, so the equality instances `Midnight.Backend.Checks` derives
are derived here. -/

deriving instance DecidableEq for Midnight.LookupBatch
deriving instance DecidableEq for Midnight.Keygen.GateSpec
set_option synthInstance.maxSize 1024 in
deriving instance DecidableEq for Midnight.Keygen.CS

namespace MinDegree
open Halo2 Midnight Midnight.SHA256 Midnight.SHA256.Semantics
open Midnight.Chips Challenge.MidnightSHA256Pareto
open Challenge.Instances.MidnightSHA256Pareto

attribute [local irreducible] configured cleanGates cleanLookups Synthesis.operations
  Synthesis.schedule Preimage.assertion Preimage.circuit WitnessCircuit.preimageCircuit

/-! ## The Rust candidate -/

def source : Keygen.CS := { configured with minimumDegree := some 9 }

set_option maxRecDepth 100000 in
theorem validated : source.validate.isOk = true := by decide +kernel

theorem configuration : source.WellFormed := { Admission.configuration with validated }

def checkedSource : Keygen.CS.Checked := ⟨source, configuration⟩

theorem gates : checkedSource.toCleanDelta.gates = cleanGates := Admission.gates

theorem lookups : checkedSource.toCleanDelta.lookups = cleanLookups := Admission.lookups

set_option maxRecDepth 100000 in
theorem blinding : source.blindingFactors = configured.blindingFactors := by decide +kernel

theorem layoutConfig :
    CertifiedCircuit.layoutConfig source 13 = CertifiedCircuit.layoutConfig configured 13 := by
  unfold CertifiedCircuit.layoutConfig
  rw [blinding]
  rfl

theorem constantColumn : source.constantColumn = none := Admission.constantColumn

def sourceCertificate : CertifiedCircuit.Certificate source (Synthesis.operations activation) 13 .simple where
  configuration := configuration
  rows := by rw [blinding]; exact Admission.minimumRows
  layout := by rw [layoutConfig]; exact Admission.Physical.certificate
  copies := by
    change CopyLawful.Lawful _ checkedSource.toCleanDelta.gates checkedSource.toCleanDelta.lookups _ _ _ _ _
    rw [gates, lookups, layoutConfig, Admission.usableRows, constantColumn]
    exact Admission.source_copies
  operations := by
    change OperationsLawful.Lawful _ checkedSource.toCleanDelta.gates checkedSource.toCleanDelta.lookups _ _ _
    rw [gates, lookups, layoutConfig, Admission.usableRows, constantColumn]
    exact Admission.source_operations

def rust : Rust.Candidate := { source, k := 13, circuit := Preimage.assertion }

theorem same : BaselineTransfer.Same rust where
  operations := rfl
  place := rfl
  usable := by
    unfold Rust.usableRows
    exact congrArg (2 ^ 13 - · - 1) blinding

theorem owned : source.gateSpecs.all (fun g => !g.rows) = true := Admission.gatesOwned

theorem stated : source.lookups.toList.all (·.stated (Rust.operations rust)) = true :=
  Admission.lookupsStated Baseline.tableColumns

theorem meaning : BaselineTransfer.Meaning rust := fun env =>
  ⟨CertifiedCircuit.RowGatesHold.of_owned (source := source) owned _ _ env,
    CertifiedCircuit.RowLookupsHold.of_stated (source := source) stated _ env⟩

def expected : RowResources.Vector :=
  { domainRows := 8192, adviceColumns := 8, fixedColumns := 41, quotientChunks := 8,
    lookupArguments := 2, lookupHelpers := 2, lookupTupleCells := 13, permutationProducts := 2,
    additiveArguments := 0, expressionOps := 335, queryEvaluations := 82,
    expressionMultiplications := 148, lookupInputTuples := 3, permutationColumns := 9,
    openedPolynomials := 58, instanceQueries := 2, blindingFactors := 8, usedRows := 1911 }

theorem measure_eq : RowResources.measure rust = expected := by
  have resources : Resources.measure rust.source rust.k = ⟨8192,8,41,8,2,2,13,2,0,335⟩ := by
    decide +kernel
  have queries : QueryResources.queryEvaluations rust.source rust.k = 82 := by decide +kernel
  have work : WorkResources.counts rust.source rust.k = ⟨148,3,9,58,2,8⟩ := by decide +kernel
  unfold RowResources.measure expected
  rw [resources, queries, work, BaselineTransfer.usedRows same rfl]

theorem admitted : Admitted rust where
  supportedDomain := by decide +kernel
  publicColumns := by decide +kernel
  digestRows := by decide +kernel
  lookupCounts := by decide +kernel
  admission := ⟨Admission.Erasure.certificate source _ 13
    (Admission.assertion_erased.symm ▸ sourceCertificate)⟩
  v1Stated := by intro h; cases h
  constantsApart := by simp [rust, source, Baseline.noConstantColumns]
  points := by decide +kernel
  fits := by rw [BaselineTransfer.usedRows same rfl]; decide +kernel

/-! ## The configured candidate -/

def extra : Configure F Unit := Frontend.setMinimumDegree 9

theorem constants (counts : ConfigureCounts) : (extra.delta counts).constants = [] := rfl

abbrev candidate : Configured.Candidate := BaselineTransfer.candidate extra

noncomputable abbrev elaborated :
    ElaboratedCircuit F Unit candidate.Config Interface.Input Interface.Output candidate.configure
      candidate.synthesize :=
  BaselineTransfer.elaborated ConfiguredBaseline.elaborated extra constants

theorem source_eq : Backend.compile candidate.program = source := by decide +kernel

theorem compiled_eq : candidate.compiled = rust := BaselineTransfer.compiled_eq extra source_eq

theorem usable : Rust.usableRows candidate.compiled =
    Rust.usableRows ConfiguredBaseline.candidate.compiled := by
  rw [compiled_eq, ConfiguredBaseline.compiled_eq]
  exact same.usable

theorem soundness : FormalCircuit.Soundness (elaborated := elaborated) candidate.configure
    candidate.synthesize candidate.config (Interface.extract candidate.inputCells)
    (Interface.EnvAssumptions (Rust.usableRows candidate.compiled))
    Interface.Assumptions Interface.Spec :=
  BaselineTransfer.soundness extra constants usable

theorem completeness : FormalCircuit.Completeness (elaborated := elaborated) candidate.configure
    candidate.synthesize candidate.config (Interface.extract candidate.inputCells)
    (Interface.EnvAssumptions (Rust.usableRows candidate.compiled))
    Interface.Assumptions Interface.ProverAssumptions Interface.ProverSpec :=
  BaselineTransfer.completeness extra constants usable

theorem mainCost : RowResources.measure candidate.compiled = expected := by
  rw [compiled_eq]
  exact measure_eq

theorem compiledAdmitted : Admitted candidate.compiled := compiled_eq ▸ admitted

theorem rowsHold : Rust.RowsHold candidate.compiled :=
  compiled_eq ▸ BaselineTransfer.rowsHold meaning

theorem exportable : Rust.Exportable candidate.compiled :=
  compiled_eq ▸ BaselineTransfer.exportable same

/-- `source` keeps the native permutation columns. -/
theorem copyable : Interface.Copyable candidate.compiled.source candidate.inputCells := by
  rw [compiled_eq]
  exact ConfiguredBaseline.copyable_of ConfiguredBaseline.column_one

end MinDegree
