import Challenge.MidnightSHA256MultiBlock.Elaborated
import Challenge.MidnightSHA256MultiBlock.RowsHold
import Midnight.SHA256.MultiBlock.RegionGood
import Midnight.SHA256.Admission.Certificate

/-! The admission certificate of the stock 134-byte candidate, as at 24 bytes
(`Midnight.SHA256.Admission`), on the actual operations: region bounds come from the checked shapes
and the 5,745-row placement, activation closure and lookup shape from `MultiBlock.RegionGood`,
copy bounds from the provenance of `Semantics.Consumption`. -/
namespace Challenge.MidnightSHA256MultiBlock.Admission
open Halo2 Halo2.FloorPlanner Midnight Midnight.Chips Midnight.Math.FloorPlanner Midnight.SHA256

attribute [local irreducible] MultiBlock.WitnessCircuit.body

abbrev C := ConfiguredBaseline.candidate.compiled
@[irreducible] def ops : Operations F := MidnightSHA256Pareto.Rust.operations C
@[irreducible] def synthOps : Operations F :=
  (MultiBlock.WitnessCircuit.synthesize MultiBlock.Preimage.privatePrograms).operations 0
@[irreducible] def tableOps : Operations F :=
  Semantics.Preimage.tables.operations (0 + synthOps.regionCount)
@[irreducible] def exposeOps : Operations F :=
  (Semantics.Preimage.expose (ConfiguredBaseline.main.output 0).toArray).operations
    (ConfiguredBaseline.main.nextRegionIndex 0)

private theorem synth_noLoads : RowsHold.noLoads synthOps = true := by
  unfold synthOps
  rw [MultiBlock.Preimage.synthesize_operations]
  exact RowsHold.body MultiBlock.Preimage.privatePrograms [] 0

theorem ops_eq : ops = synthOps ++ (exposeOps ++ tableOps) := by
  unfold ops MidnightSHA256Pareto.Rust.operations
  show (MidnightSHA256Pareto.Configured.publish
    (ConfiguredBaseline.synthesizeFrom ConfiguredBaseline.candidate.config ())).operations 0 = _
  rw [ConfiguredBaseline.config_eq, ConfiguredBaseline.synthesizeFrom_empty]
  show List.filter (!MidnightSHA256Pareto.Configured.isLoad ·) (ConfiguredBaseline.main.operations 0) ++
      ((Semantics.Preimage.expose (ConfiguredBaseline.main.output 0).toArray).operations
          (ConfiguredBaseline.main.nextRegionIndex 0) ++ List.filter MidnightSHA256Pareto.Configured.isLoad
        (ConfiguredBaseline.main.operations 0)) = _
  rw [ConfiguredBaseline.main_operations, List.filter_append, List.filter_append]
  rw [show (MultiBlock.WitnessCircuit.synthesize MultiBlock.Preimage.privatePrograms).operations 0 =
    synthOps by unfold synthOps; rfl]
  have keep : List.filter (!MidnightSHA256Pareto.Configured.isLoad ·) synthOps = synthOps :=
    List.filter_eq_self.mpr fun op member => by
      have := List.all_eq_true.mp synth_noLoads op member
      simpa using this
  have drop : List.filter MidnightSHA256Pareto.Configured.isLoad synthOps = [] :=
    List.filter_eq_nil_iff.mpr fun op member => by
      have := List.all_eq_true.mp synth_noLoads op member
      simpa using this
  have tablesKeep : ∀ n, List.filter (!MidnightSHA256Pareto.Configured.isLoad ·)
      (Semantics.Preimage.tables.operations n : Operations F) = [] := fun _ => rfl
  have tablesLoad : ∀ n, List.filter MidnightSHA256Pareto.Configured.isLoad
      (Semantics.Preimage.tables.operations n : Operations F) =
        Semantics.Preimage.tables.operations n := fun _ => rfl
  rw [keep, drop, tablesKeep, tablesLoad, List.append_nil, List.nil_append]
  unfold exposeOps tableOps synthOps
  rfl

/-! ## Region facts -/

attribute [local irreducible] MultiBlock.WitnessCircuit.synthesize in
private theorem synth_good : synthOps.Forall SHA256.MultiBlock.RegionGood.OpGood := by
  have h := SHA256.MultiBlock.RegionGood.synthesize_good 0
  unfold synthOps
  exact h

attribute [local irreducible] SHA256.MultiBlock.Checkpoints.bodyOperations in
private theorem synth_ok : synthOps.Forall SHA256.MultiBlock.RegionFacts.RegionOK := by
  unfold synthOps
  rw [SHA256.MultiBlock.Placement.synthesize_operations]
  exact SHA256.MultiBlock.Checkpoints.bodyRegions 0

private theorem expose_noRegions : ∀ op ∈ exposeOps, ∃ c col row, op = .constrainInstance c col row := by
  intro op member
  unfold exposeOps at member
  rw [Semantics.Preimage.expose_operations] at member
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
  exact ⟨_, _, _, rfl⟩

private theorem tables_eq (n : Nat) : (Semantics.Preimage.tables.operations n : Operations F) =
    [.loadTable ⟨⟨11⟩⟩ (byteRangeRows.map fun x => (x.1 : F)),
      .loadTable ⟨⟨12⟩⟩ (byteRangeRows.map fun x => (x.2 : F)),
      .loadTable ⟨⟨13⟩⟩ (spreadRows.map fun x => (x.1 : F)),
      .loadTable ⟨⟨14⟩⟩ (spreadRows.map fun x => (x.2.1 : F)),
      .loadTable ⟨⟨15⟩⟩ (spreadRows.map fun x => (x.2.2 : F))] := rfl

/-- Every region of the operations is a region of the synthesis, so it is good. -/
theorem region_good {name : String} {body : RegionOperations F} (member : .region name body ∈ ops) :
    SHA256.MultiBlock.RegionGood.Good body := by
  rw [ops_eq] at member
  rcases List.mem_append.mp member with h | h
  · exact List.forall_iff_forall_mem.mp synth_good _ h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨_, _, _, h⟩ := expose_noRegions _ h
      cases h
    · unfold tableOps at h
      rw [tables_eq] at h
      simp at h

theorem indexed_good {index : Nat} {body : RegionOperations F}
    (member : (index, body) ∈ (indexedRegions ops 0).1) :
    SHA256.MultiBlock.RegionGood.Good body := by
  obtain ⟨name, h⟩ := exists_region_mem_of_mem_indexedRegions ops 0 member
  exact region_good h

/-! ## Placement bounds -/

private theorem starts_length (l : List RegionShape) (state : SimplePlacement.Bounds × List Nat) :
    (l.foldl SimplePlacement.modelStep state).2.length = state.2.length + l.length := by
  induction l generalizing state with
  | nil => simp
  | cons x rest ih =>
    rw [List.foldl_cons, ih]
    simp [SimplePlacement.modelStep]
    omega

private theorem indexRegionSummaries_length (n : Nat) (l : List RegionShapeSummary) :
    (indexRegionSummaries n l).length = l.length := by
  induction l generalizing n with
  | nil => rfl
  | cons _ _ ih => simp [indexRegionSummaries, ih]

private theorem indexRegionSummaries_get (n : Nat) (l : List RegionShapeSummary) (i : Nat)
    (hi : i < (indexRegionSummaries n l).length) :
    (indexRegionSummaries n l)[i] = measureRegionSummary (n + i) (l[i]'(by
      rw [indexRegionSummaries_length] at hi; exact hi)) := by
  induction l generalizing n i with
  | nil => simp [indexRegionSummaries] at hi
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [indexRegionSummaries, List.getElem_cons_succ]
      rw [ih]
      congr 1
      omega

private theorem le_foldl_max (xs : List Nat) : ∀ (acc x : Nat), x ∈ xs → x ≤ xs.foldl max acc := by
  have base : ∀ (zs : List Nat) (b : Nat), b ≤ zs.foldl max b := by
    intro zs; induction zs with
    | nil => intro b; exact Nat.le_refl b
    | cons z zs ihz => intro b; exact Nat.le_trans (Nat.le_max_left b z) (ihz _)
  induction xs with
  | nil => intro _ _ hx; cases hx
  | cons y ys ih =>
    intro acc x hx
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right acc x) (base ys _)
    · exact ih _ _ hx

private theorem end_le (l : List RegionShapeSummary) (s : List Nat) (i : Nat) (hl : i < l.length)
    (hs : i < s.length) : s[i] + l[i].rowCount ≤ V1.slottedSummaryEndFrom l s := by
  unfold V1.slottedSummaryEndFrom
  have member : s[i] + l[i].rowCount ∈ (l.zip s).map fun placed => placed.2 + placed.1.rowCount := by
    apply List.mem_map.mpr
    refine ⟨(l[i], s[i]), ?_, rfl⟩
    have hz : i < (l.zip s).length := by simp [hl, hs]
    have := List.getElem_mem hz
    simpa only [List.getElem_zip] using this
  exact le_foldl_max _ 0 _ member

set_option maxRecDepth 100000 in
private theorem columns_checked : MultiBlock.Checkpoints.bodyShapes.all
    (fun shape => shape.columns.all fun column => decide (Admission.PhysicalPlacement.ColumnBound column)) =
      true := by
  decide +kernel

private theorem measured_eq : measureRegions ops = indexRegionSummaries 0 MultiBlock.Checkpoints.bodyShapes := by
  unfold ops
  rw [measureRegions_eq_synthesisSummary_regionShapes, ← SimpleShapes.observe_eq,
    Baseline.observe_operations]

private theorem starts_eq : SimpleFloorPlanner.starts ops = SimpleShapes.starts MultiBlock.Checkpoints.bodyShapes := by
  unfold ops
  rw [← SimpleShapes.starts_observe_native, Baseline.observe_operations]

theorem shape_bounds (shape : RegionShape) (member : shape ∈ measureRegions ops) :
    shape.index < (SimpleFloorPlanner.starts ops).length ∧
    (SimpleFloorPlanner.starts ops).getD shape.index 0 + shape.rowCount ≤ 8183 ∧
    shape.columns.Forall Admission.PhysicalPlacement.ColumnBound := by
  have indices := measureRegions_indices_eq_range ops
  rw [measured_eq] at indices member
  rw [starts_eq]
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp member
  have hl : i < MultiBlock.Checkpoints.bodyShapes.length := by
    rwa [indexRegionSummaries_length] at hi
  have hs : i < (SimpleShapes.starts MultiBlock.Checkpoints.bodyShapes).length := by
    unfold SimpleShapes.starts
    rw [starts_length]
    simpa [indexRegionSummaries_length] using hl
  rw [indexRegionSummaries_get _ _ _ hi]
  simp only [measureRegionSummary, Nat.zero_add]
  refine ⟨hs, ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ hs]
    have := end_le MultiBlock.Checkpoints.bodyShapes _ i hl hs
    rw [MultiBlock.Placement.planned_rows] at this
    omega
  · have hcol := List.all_eq_true.mp columns_checked _ (List.getElem_mem hl)
    exact List.forall_iff_forall_mem.mpr fun c hc =>
      of_decide_eq_true (List.all_eq_true.mp hcol c hc)

/-! ## The digest copies -/

private theorem synth_output : (MultiBlock.WitnessCircuit.synthesize MultiBlock.Preimage.privatePrograms).output 0 =
    MultiBlock.Checkpoints.serialize7Output 0 := by
  rw [MultiBlock.Preimage.synthesize_output]
  unfold Circuit.output
  rw [MultiBlock.Placement.body_run]

private theorem output_size :
    ((MultiBlock.WitnessCircuit.synthesize MultiBlock.Preimage.privatePrograms).output 0).size = 32 := by
  rw [synth_output]
  unfold MultiBlock.Checkpoints.serialize7Output
  rfl

private theorem digest_cells : ∀ c ∈ (ConfiguredBaseline.main.output 0).toArray.toList,
    c ∈ ((MultiBlock.WitnessCircuit.synthesize MultiBlock.Preimage.privatePrograms).output 0).toList := by
  intro c hc
  rw [ConfiguredBaseline.main_output] at hc
  simp only [ConfiguredBaseline.digestOf, Vector.toArray_ofFn, Array.toList_ofFn, List.mem_ofFn] at hc
  obtain ⟨j, rfl⟩ := hc
  rw [getElem!_pos _ j.val (by rw [output_size]; exact j.isLt)]
  exact Array.getElem_mem_toList _

private theorem digest_columns : ∀ c ∈ (ConfiguredBaseline.main.output 0).toArray.toList,
    c.cell.column = (⟨1⟩ : Column .advice).toAny := by
  intro c hc
  have member := digest_cells c hc
  rw [synth_output] at member
  unfold MultiBlock.Checkpoints.serialize7Output at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h]; rfl)

theorem consumed : ops.ConsumedCellsAssigned 0 [] := by
  rw [ops_eq]
  unfold synthOps exposeOps tableOps
  exact Semantics.Consumption.consumed_published 0 _ _ digest_cells

theorem copies : ops.CopyCellsAssigned 0 [] :=
  Operations.copyCellsAssigned_of_consumed _ _ _ consumed

/-! ## Operations -/

private theorem forall_ops {P : Operation F → Prop}
    (regions : ∀ name body, .region name body ∈ ops → P (.region name body))
    (instances : ∀ c col row, .constrainInstance c col row ∈ exposeOps →
      P (.constrainInstance c col row))
    (tables : tableOps.Forall P) : ops.Forall P := by
  apply List.forall_iff_forall_mem.mpr
  intro op member
  have member' := member
  rw [ops_eq] at member'
  rcases List.mem_append.mp member' with h | h
  · cases op with
    | region name body => exact regions name body member
    | constrainInstance c col row =>
      exact (List.forall_iff_forall_mem.mp synth_ok _ h).elim
    | loadTable t v =>
      have := List.all_eq_true.mp synth_noLoads _ h
      simp [MidnightSHA256Pareto.Configured.isLoad] at this
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨c, col, row, rfl⟩ := expose_noRegions _ h
      exact instances c col row h
    · exact List.forall_iff_forall_mem.mp tables _ h

private theorem tables_valid : ops.Forall (OperationsLawful.TableValid ⟨8, 16, 2, 16⟩ 8183) := by
  refine forall_ops (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) ?_
  unfold tableOps
  simp only [tables_eq, List.forall_cons, List.forall_nil, OperationsLawful.TableValid,
    List.length_map, SHA256.WitnessInitial.range_length, SHA256.WitnessInitial.spread_length]
  decide

def operationsLawful : OperationsLawful.Lawful ops cleanGates cleanLookups configured.counts
    (SimpleFloorPlanner.starts ops) 8183 where
  regions := by
    apply List.forall_iff_forall_mem.mpr
    rintro ⟨index, body⟩ member
    have measured : measureRegion index body ∈ measureRegions ops :=
      List.mem_map.mpr ⟨(index, body), member, rfl⟩
    obtain ⟨indexBound, rowBound, columns⟩ := shape_bounds _ measured
    have good := indexed_good member
    refine ⟨indexBound, ?_, good.1⟩
    have allocated : (measureRegion index body).columns.Forall
        (Admission.OperationBounds.ColumnBound configured.counts) := by
      rw [Admission.counts]
      exact columns
    apply List.forall_iff_forall_mem.mpr
    intro operation source
    exact Admission.OperationBounds.instruction configured.counts index _ 8183 body rowBound allocated
      (fun lookup enabled row hm => List.forall_iff_forall_mem.mp good.2.1 _ hm) operation source
  tables := by rw [Admission.counts]; exact tables_valid
  tablesDistinct := by unfold ops; rw [RowsHold.tableColumns]; decide
  instanceCopies := by
    apply List.forall_iff_forall_mem.mpr
    rintro ⟨index, body⟩ member
    have good := indexed_good member
    apply List.all_eq_true.mpr
    intro op hop
    have plain := List.forall_iff_forall_mem.mp good.2.2 op hop
    cases op <;> first | rfl | exact plain.elim

theorem assignedRows : (indexedRegions ops 0).1.Forall fun (index, body) =>
    body.Forall (Admission.OperationBounds.AssignedRow
      ((SimpleFloorPlanner.starts ops).getD index 0) 8183) := by
  apply List.forall_iff_forall_mem.mpr
  rintro ⟨index, body⟩ member
  have measured : measureRegion index body ∈ measureRegions ops :=
    List.mem_map.mpr ⟨(index, body), member, rfl⟩
  obtain ⟨-, rowBound, -⟩ := shape_bounds _ measured
  exact List.forall_iff_forall_mem.mpr fun operation source =>
    Admission.OperationBounds.assignedRow index _ 8183 body rowBound operation source

theorem publicRows : ops.Forall (Admission.CopyBounds.PublicRows 8183) := by
  refine forall_ops (fun name body member => ?_) (fun c col row member => ?_) ?_
  · intro cell column row hm
    have good := region_good member
    exact (List.forall_iff_forall_mem.mp good.2.2 _ hm).elim
  · unfold exposeOps at member
    rw [Semantics.Preimage.expose_operations] at member
    obtain ⟨j, hj, heq⟩ := List.mem_map.mp member
    obtain ⟨-, -, rfl⟩ := Operation.constrainInstance.inj heq
    have : j < 32 := by
      rw [List.mem_range] at hj
      simpa [ConfiguredBaseline.main_output, ConfiguredBaseline.digestOf] using hj
    show j < 8183
    omega
  · unfold tableOps
    simp only [tables_eq, List.forall_cons, List.forall_nil]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem registered : ops.KeygenRegistered cleanGates cleanLookups
    (CertifiedCircuit.fixedColumns configured)
    ((CertifiedCircuit.permutationColumns configured).map Halo2.Layout.ColRef.toAny) := by
  rw [Admission.permutationColumns]
  have main := Elaborated.main_registered 0
  rw [ConfiguredBaseline.main_operations] at main
  rw [Operations.KeygenRegistered.append] at main
  rw [ops_eq, Operations.KeygenRegistered.append, Operations.KeygenRegistered.append]
  refine ⟨?_, ?_, ?_⟩
  · unfold synthOps; exact main.1
  · apply List.forall_iff_forall_mem.mpr
    intro op member
    obtain ⟨c, col, row, rfl⟩ := expose_noRegions _ member
    unfold exposeOps at member
    rw [Semantics.Preimage.expose_operations] at member
    obtain ⟨j, hj, heq⟩ := List.mem_map.mp member
    obtain ⟨rfl, rfl, -⟩ := Operation.constrainInstance.inj heq
    have hj' : j < (ConfiguredBaseline.main.output 0).toArray.size := List.mem_range.mp hj
    have column := digest_columns ((ConfiguredBaseline.main.output 0).toArray[j]!) (by
      rw [getElem!_pos _ j hj']
      exact Array.getElem_mem_toList _)
    refine ⟨?_, ?_⟩
    · rw [column]; decide +kernel
    · decide +kernel
  · unfold tableOps; exact main.2

def copiesLawful : CopyLawful.Lawful ops cleanGates cleanLookups
    (CertifiedCircuit.fixedColumns configured) (CertifiedCircuit.permutationColumns configured)
    (SimpleFloorPlanner.starts ops) 8183 none where
  registered := registered
  laidOut := CopyLawful.laidOut_of_assigned copies
  constants := fun name body member cell value hm =>
    (List.forall_iff_forall_mem.mp (region_good member).2.2 _ hm).elim
  endpoints := Admission.CopyBounds.from_provenance _ _ _ _ _ _ _ _ registered copies
    operationsLawful assignedRows publicRows

/-! ## Layout -/

theorem region_fixed_bounds (write : Halo2.Layout.FixedAssignment Nat)
    (member : write ∈ Halo2.Layout.regionAssignFixed scalarNat (SimpleFloorPlanner.starts ops)
      (indexedRegions ops 0).1) :
    write.1 < 16 ∧ write.2.1 < 8183 := by
  obtain ⟨original, originalMember, rfl⟩ :=
    Admission.PhysicalHelpers.regionAssignFixed_refines _ _ _ write member
  obtain ⟨index, body, column, row, region, assigned, hcolumn, hrow⟩ :=
    Halo2.Layout.mem_regionAssignments _ _ originalMember
  have shape := shape_bounds (measureRegion index body) (List.mem_map.mpr ⟨(index, body), region, rfl⟩)
  have total : (SimpleFloorPlanner.starts ops).getD index 0 + (measureRegion index body).rowCount ≤ 8183 :=
    shape.2.1
  have touched : .column .fixed column.index ∈ (measureRegion index body).columns :=
    mem_regionSynthesisSummary_columns_of_mem body (.assignFixed column row original.2.2)
      assigned (.column .fixed column.index) (by simp [regionOperationShapeColumns])
  have columnBound := List.forall_iff_forall_mem.mp shape.2.2 _ touched
  have rowBound := regionOperationRowExtent_le_synthesisSummary_of_mem body
    (.assignFixed column row original.2.2) assigned
  change column.index < 16 at columnBound
  change row + 1 ≤ (measureRegion index body).rowCount at rowBound
  change original.1 < 16 ∧ original.2.1 < 8183
  rw [hcolumn, hrow]
  exact ⟨columnBound, by dsimp only [Halo2.Layout.place]; omega⟩

theorem selector_bounds (entry : Nat × Nat)
    (member : entry ∈ Halo2.activations (SimpleFloorPlanner.starts ops) (indexedRegions ops 0).1) :
    entry.1 < 16 ∧ entry.2 < 8183 := by
  obtain ⟨selector, absolute⟩ := entry
  obtain ⟨index, body, operation, row, region, assigned, active, rfl⟩ :=
    (mem_activations_iff _ _ selector absolute).mp member
  have shape := shape_bounds (measureRegion index body) (List.mem_map.mpr ⟨(index, body), region, rfl⟩)
  have total : (SimpleFloorPlanner.starts ops).getD index 0 + (measureRegion index body).rowCount ≤ 8183 :=
    shape.2.1
  have touched := selector_mem_measureRegion_of_activatesSelectorAt index body assigned active
  have rowBound := row_lt_measureRegion_of_activatesSelectorAt index body assigned active
  have columnBound := List.forall_iff_forall_mem.mp shape.2.2 _ touched
  exact ⟨columnBound, by dsimp; omega⟩

private theorem config_fixed : (CertifiedCircuit.layoutConfig configured 13).numFixed = 16 :=
  congrArg ConfigureCounts.numFixedColumns Admission.counts

private theorem config_selectors : (CertifiedCircuit.layoutConfig configured 13).numSelectors = 16 :=
  congrArg ConfigureCounts.numSelectors Admission.counts

def layout : Layout.CertifiedLayout ops (CertifiedCircuit.permutationColumns configured)
    (CertifiedCircuit.layoutConfig configured 13) .simple where
  fixedCertificate := {
    sourceLawful := {
      bounds := by
        intro write member
        rw [Admission.usableRows, config_fixed]
        replace member := Layout.mem_sourceFixedWrites_none Admission.layoutConstant member
        change write ∈ Halo2.Layout.tableFixed scalarNat
            (CertifiedCircuit.layoutConfig configured 13).usableRows ops ++
          Halo2.Layout.regionAssignFixed scalarNat (SimpleFloorPlanner.starts ops)
            (indexedRegions ops 0).1 at member
        rw [Admission.usableRows] at member
        rcases List.mem_append.mp member with table | region
        · exact Admission.Physical.table_bounds _ tables_valid write table
        · exact region_fixed_bounds write region }
    usable_le_rows := by rw [Admission.usableRows]; decide
    activationBounds := by
      intro entry member
      rw [Admission.usableRows, config_selectors]
      rw [Admission.layoutConstant] at member
      exact selector_bounds entry member }

/-! ## The certificate -/

def certificate : CertifiedCircuit.Certificate configured ops 13 .simple where
  configuration := Admission.configuration
  rows := Admission.minimumRows
  layout := layout
  copies := by
    change CopyLawful.Lawful _ Admission.checked.toCleanDelta.gates
      Admission.checked.toCleanDelta.lookups _ _ _ _ _
    rw [Admission.gates, Admission.lookups, Admission.usableRows, Admission.constantColumn]
    exact copiesLawful
  operations := by
    change OperationsLawful.Lawful _ Admission.checked.toCleanDelta.gates
      Admission.checked.toCleanDelta.lookups _ _ _
    rw [Admission.gates, Admission.lookups, Admission.usableRows, Admission.constantColumn]
    exact operationsLawful

private theorem admission_ops : Nonempty (CertifiedCircuit.Certificate C.source ops 13
    (MidnightSHA256Pareto.Rust.layoutPlanner C)) := by
  rw [show C.source = configured from ConfiguredBaseline.source_eq]
  exact ⟨certificate⟩

theorem admission : Nonempty (CertifiedCircuit.Certificate C.source
    (MidnightSHA256Pareto.Rust.operations C) 13 (MidnightSHA256Pareto.Rust.layoutPlanner C)) := by
  have h := admission_ops
  unfold ops at h
  exact h

end Challenge.MidnightSHA256MultiBlock.Admission
