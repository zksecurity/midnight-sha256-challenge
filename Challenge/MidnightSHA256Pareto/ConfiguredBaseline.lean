import Challenge.MidnightSHA256Pareto.Configured
import Challenge.MidnightSHA256Pareto.Baseline
import Midnight.SHA256.Semantics.Structural

/-! The native SHA-256 circuit as a configured candidate: `Preimage.configure`, and the data path
and tables of `Preimage.circuit` returning the digest cells, without the public copies the contract
adds. Published, it compiles to `Baseline.candidate`: Clean's statements come from the source's
semantics, Rust's obligations from `Baseline`. -/
namespace Challenge.MidnightSHA256Pareto.ConfiguredBaseline
open Halo2 Midnight Midnight.SHA256 Midnight.SHA256.Semantics
open Challenge.Instances.MidnightSHA256Pareto Challenge.MidnightSHA256Pareto.Configured

attribute [local irreducible] WitnessCircuit.synthesize WitnessCircuit.body
  WitnessCircuit.preimageCircuit Synthesis.toOperations Synthesis.schedule cleanGates cleanLookups
  StructuralBase.fixedColumns StructuralBase.permutationColumns WitnessCheckpoints.bodyOperations

/-! ## The circuit -/

/-- The digest cells of SHA-256's output array. -/
def digestOf (outputs : Array (AssignedCell F)) : Var Interface.Output F :=
  Vector.ofFn fun j : Fin 32 => outputs[j.val]!

/-- SHA-256's data path and its tables, returning the digest. -/
def main : Circuit F (Var Interface.Output F) := do
  let outputs ← WitnessCircuit.synthesize Preimage.privatePrograms
  Preimage.tables
  return digestOf outputs

/-- 690 empty regions, as `Preimage.blank`. -/
def blank : Circuit F (Var Interface.Output F) :=
  fun i => (Vector.ofFn fun _ => default, List.replicate 690 (.region "" []), i + 690)

/-- `main` from empty counts, where its absolute columns are configure's. -/
def synthesizeFrom (start : ConfigureCounts) (_ : Var Interface.Input F) :
    Circuit F (Var Interface.Output F) :=
  if start = {} then main else blank

theorem synthesizeFrom_empty (input : Var Interface.Input F) : synthesizeFrom {} input = main := by
  simp [synthesizeFrom]

theorem synthesizeFrom_of_ne {start : ConfigureCounts} (h : start ≠ {})
    (input : Var Interface.Input F) : synthesizeFrom start input = blank := by
  simp [synthesizeFrom, h]

private theorem mem_blank {i : RegionIndex} {operation : Operation F}
    (h : operation ∈ blank.operations i) : operation = .region "" [] :=
  (List.mem_replicate.mp h).2

private theorem regionCount_replicate (n : ℕ) :
    Operations.regionCount (List.replicate n (.region "" [] : Operation F)) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Operations.regionCount, ih]
    omega

theorem main_operations (self : RegionIndex) :
    main.operations self = (WitnessCircuit.synthesize Preimage.privatePrograms).operations self ++
      Preimage.tables.operations
        (self +
          ((WitnessCircuit.synthesize Preimage.privatePrograms).operations self).regionCount) := by
  rfl

theorem main_output (self : RegionIndex) :
    main.output self =
      digestOf ((WitnessCircuit.synthesize Preimage.privatePrograms).output self) :=
  rfl

theorem main_next (self : RegionIndex) :
    main.nextRegionIndex self =
      (WitnessCircuit.synthesize Preimage.privatePrograms).nextRegionIndex self :=
  rfl

/-! ## Its structure, from the native circuit's -/

/-- Public copies only. -/
private def Copies (ops : Operations F) : Prop :=
  ∀ op ∈ ops, ∃ cell column row, op = .constrainInstance cell column row

private theorem forall_drop {p : Operation F → Prop} {first copies last : Operations F}
    (h : (first ++ (copies ++ last)).Forall p) : (first ++ last).Forall p := by
  rw [List.forall_append, List.forall_append] at h
  exact List.forall_append.mpr ⟨h.1, h.2.2⟩

private theorem loaded_append (left right : Operations F) :
    (left ++ right).loadedTableColumns = left.loadedTableColumns ++ right.loadedTableColumns := by
  simp only [Operations.loadedTableColumns, List.filterMap_append]

private theorem regionFixed_append (left right : Operations F) :
    (left ++ right).regionFixedColumns = left.regionFixedColumns ++ right.regionFixedColumns := by
  simp only [Operations.regionFixedColumns, List.flatMap_append]

private theorem loaded_copies {ops : Operations F} (h : Copies ops) :
    ops.loadedTableColumns = [] := by
  unfold Operations.loadedTableColumns
  refine List.filterMap_eq_nil_iff.mpr fun op member => ?_
  obtain ⟨_, _, _, rfl⟩ := h op member
  rfl

private theorem regionFixed_copies {ops : Operations F} (h : Copies ops) :
    ops.regionFixedColumns = [] := by
  unfold Operations.regionFixedColumns
  refine List.flatMap_eq_nil_iff.mpr fun op member => ?_
  obtain ⟨_, _, _, rfl⟩ := h op member
  rfl

private theorem regionCount_copies {ops : Operations F} (h : Copies ops) : ops.regionCount = 0 := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    obtain ⟨_, _, _, rfl⟩ := h op (List.mem_cons_self ..)
    exact ih fun op member => h op (List.mem_cons_of_mem _ member)

private theorem fixed_drop {first copies last : Operations F} {constants : List (Column .fixed)}
    (h : (first ++ (copies ++ last)).FixedWritesLawful constants) (only : Copies copies) :
    (first ++ last).FixedWritesLawful constants := by
  have loaded : (first ++ (copies ++ last)).loadedTableColumns =
      (first ++ last).loadedTableColumns := by
    rw [loaded_append, loaded_append, loaded_append, loaded_copies only, List.nil_append]
  have fixed : (first ++ (copies ++ last)).regionFixedColumns =
      (first ++ last).regionFixedColumns := by
    rw [regionFixed_append, regionFixed_append, regionFixed_append, regionFixed_copies only,
      List.nil_append]
  exact ⟨forall_drop h.regionAssignmentsAgree, loaded ▸ h.loadedTableColumns_nodup,
    loaded ▸ fixed ▸ h.loadedTableColumns_disjoint_regionFixedColumns,
    loaded ▸ h.loadedTableColumns_disjoint_constantColumns⟩

private theorem copied_skip {region : RegionIndex} {available : List Cell}
    {copies rest : Operations F}
    (only : Copies copies) (h : (copies ++ rest).CopyCellsAssignedFrom region available) :
    rest.CopyCellsAssignedFrom region available := by
  induction copies with
  | nil => exact h
  | cons op more ih =>
    obtain ⟨_, _, _, rfl⟩ := only op (List.mem_cons_self ..)
    rw [List.cons_append, Operations.copyCellsAssignedFrom_constrainInstance_iff] at h
    exact ih (fun op member => only op (List.mem_cons_of_mem _ member)) h.2

private theorem copied_drop {copies last : Operations F} (only : Copies copies) :
    ∀ {first : Operations F} {region : RegionIndex} {available : List Cell},
      (first ++ (copies ++ last)).CopyCellsAssignedFrom region available →
        (first ++ last).CopyCellsAssignedFrom region available
  | [], _, _, h => copied_skip only h
  | .region name body :: more, region, available, h => by
    rw [List.cons_append, Operations.copyCellsAssignedFrom_region_iff] at h ⊢
    exact ⟨h.1, copied_drop only h.2⟩
  | .constrainInstance cell column row :: more, region, available, h => by
    rw [List.cons_append, Operations.copyCellsAssignedFrom_constrainInstance_iff] at h ⊢
    exact ⟨h.1, copied_drop only h.2⟩
  | .loadTable table values :: more, region, available, h => by
    rw [List.cons_append, Operations.CopyCellsAssignedFrom, Operations.assignedFrom_loadTable_iff] at h ⊢
    exact copied_drop only h

private theorem reads_skip {region : RegionIndex} {available : List Cell}
    {copies rest : Operations F}
    (only : Copies copies) (h : (copies ++ rest).AssignedFrom RegionOperation.Reads region available) :
    rest.AssignedFrom RegionOperation.Reads region available := by
  induction copies with
  | nil => exact h
  | cons op more ih =>
    obtain ⟨_, _, _, rfl⟩ := only op (List.mem_cons_self ..)
    rw [List.cons_append, Operations.assignedFrom_constrainInstance_iff] at h
    exact ih (fun op member => only op (List.mem_cons_of_mem _ member)) h.2

private theorem reads_drop {copies last : Operations F} (only : Copies copies) :
    ∀ {first : Operations F} {region : RegionIndex} {available : List Cell},
      (first ++ (copies ++ last)).AssignedFrom RegionOperation.Reads region available →
        (first ++ last).AssignedFrom RegionOperation.Reads region available
  | [], _, _, h => reads_skip only h
  | .region name body :: more, region, available, h => by
    rw [List.cons_append, Operations.assignedFrom_region_iff] at h ⊢
    exact ⟨h.1, reads_drop only h.2⟩
  | .constrainInstance cell column row :: more, region, available, h => by
    rw [List.cons_append, Operations.assignedFrom_constrainInstance_iff] at h ⊢
    exact ⟨h.1, reads_drop only h.2⟩
  | .loadTable table values :: more, region, available, h => by
    rw [List.cons_append, Operations.assignedFrom_loadTable_iff] at h ⊢
    exact reads_drop only h

private theorem replicate_consumedCellsAssigned (n : ℕ) (self : RegionIndex) :
    Operations.ConsumedCellsAssigned (List.replicate n (.region "" [] : Operation F)) self [] := by
  induction n generalizing self with
  | zero => exact .nil self []
  | succ n ih =>
    rw [List.replicate_succ, Operations.ConsumedCellsAssigned, Operations.assignedFrom_region_iff]
    exact ⟨RegionOperations.AssignedFrom.nil _, ih (self + 1)⟩

private theorem blank_adviceWritesDistinct (self : RegionIndex) :
    (blank.operations self).AdviceWritesDistinct := by
  rw [Operations.AdviceWritesDistinct, List.forall_iff_forall_mem]
  intro operation hoperation
  rw [mem_blank hoperation]
  exact List.nodup_nil

private theorem public_copies (self : RegionIndex) :
    Copies (WitnessCheckpoints.publicOperations self : Operations F) := by
  intro op member
  rw [WitnessCheckpoints.public_operations, Preimage.expose_operations] at member
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
  exact ⟨_, _, _, rfl⟩

private theorem preimage_split (self : RegionIndex) :
    (WitnessCircuit.preimageCircuit Preimage.privatePrograms).operations self =
      WitnessCheckpoints.bodyOperations self ++
        (WitnessCheckpoints.publicOperations self ++ Preimage.tables.operations 0) :=
  WitnessCheckpoints.preimage_operations self

theorem main_body (self : RegionIndex) :
    main.operations self =
      WitnessCheckpoints.bodyOperations self ++ Preimage.tables.operations 0 := by
  rw [main_operations, WitnessCheckpoints.synthesize_operations]
  rfl

theorem main_registered (self : RegionIndex) :
    (main.operations self).KeygenRegistered cleanGates cleanLookups StructuralBase.fixedColumns
      StructuralBase.permutationColumns := by
  have h := Structural.registered Preimage.privatePrograms self
  rw [preimage_split] at h
  rw [main_body]
  exact forall_drop h

theorem main_copies (self : RegionIndex) : (main.operations self).CopyCellsAssigned self [] := by
  have h := Structural.copies Preimage.privatePrograms self
  rw [preimage_split] at h
  rw [main_body]
  exact copied_drop (public_copies self) h

theorem main_reads (self : RegionIndex) :
    (main.operations self).AssignedFrom RegionOperation.Reads self [] := by
  have h := WitnessReads.circuit_readsAssigned self
  unfold Preimage.circuit at h
  rw [preimage_split] at h
  rw [main_body]
  exact reads_drop (public_copies self) h

theorem main_consumed (self : RegionIndex) :
    (main.operations self).ConsumedCellsAssigned self [] :=
  (Operations.assignedFrom_consumes_iff self [] (main.operations self)).mpr
    ⟨main_copies self, main_reads self⟩

theorem main_adviceWritesDistinct (self : RegionIndex) :
    (main.operations self).AdviceWritesDistinct := by
  have h := Structural.adviceWritesDistinct Preimage.privatePrograms self
  rw [preimage_split] at h
  rw [main_body]
  exact forall_drop h

theorem main_fixed (self : RegionIndex) : (main.operations self).FixedWritesLawful [] := by
  have h := Structural.fixed Preimage.privatePrograms self
  rw [preimage_split] at h
  rw [main_body]
  exact fixed_drop h (public_copies self)

theorem main_lookup (self : RegionIndex) : (main.operations self).LookupActivationsWellFormed := by
  have h := Structural.lookup Preimage.privatePrograms self
  rw [preimage_split] at h
  rw [main_body]
  exact forall_drop h

theorem main_regions (self : RegionIndex) : (main.operations self).regionCount = 690 := by
  have h := Structural.regions Preimage.privatePrograms self
  rw [preimage_split, Operations.regionCount_append, Operations.regionCount_append,
    regionCount_copies (public_copies self), Nat.zero_add] at h
  rw [main_body, Operations.regionCount_append]
  exact h

/-- Structural metadata from empty counts, from the native circuit's; nothing is required of the
caller. -/
@[implicit_reducible] noncomputable def elaborated :
    ElaboratedCircuit F Unit ConfigureCounts Interface.Input Interface.Output Preimage.configure
      synthesizeFrom where
  configureInfo _ := inferInstance
  registered := by
    rintro ⟨⟩ counts _ input self
    simp only [Preimage.configure_output]
    by_cases hstart : counts = {}
    · rw [hstart, synthesizeFrom_empty]
      refine (main_registered self).mono ?_ ?_ ?_ ?_
      · intro gate hgate
        exact List.mem_append_right _ (by rw [Preimage.configure_gates]; exact hgate)
      · intro argument hargument
        exact List.mem_append_right _ (by rw [Preimage.configure_lookups]; exact hargument)
      · intro column hcolumn
        exact List.mem_append_right _ (by rw [Preimage.configure_fixedColumns]; exact hcolumn)
      · intro column hcolumn
        exact List.mem_append_left _
          (List.mem_append_right _ (Preimage.configure_permutation column hcolumn))
    · rw [synthesizeFrom_of_ne hstart, Operations.KeygenRegistered, List.forall_iff_forall_mem]
      intro operation hoperation
      rw [mem_blank hoperation]
      trivial
  consumedCellsAssigned := by
    rintro ⟨⟩ counts _ input self
    simp only [Preimage.configure_output]
    by_cases hstart : counts = {}
    · rw [hstart, synthesizeFrom_empty]
      exact main_consumed self
    · rw [synthesizeFrom_of_ne hstart]
      exact replicate_consumedCellsAssigned 690 self
  adviceWritesConsistent := by
    rintro ⟨⟩ counts _ _ input self
    simp only [Preimage.configure_output]
    by_cases hstart : counts = {}
    · rw [hstart, synthesizeFrom_empty]
      exact Operations.AdviceWritesDistinct.toConsistent self (main_adviceWritesDistinct self)
    · rw [synthesizeFrom_of_ne hstart]
      exact Operations.AdviceWritesDistinct.toConsistent self (blank_adviceWritesDistinct self)
  fixedWritesLawful := by
    rintro ⟨⟩ counts _ input self
    simp only [Preimage.configure_output]
    change ((synthesizeFrom counts input).operations self).FixedWritesLawful
      ([] ++ ((Preimage.configure ()).delta counts).constants)
    by_cases hstart : counts = {}
    · rw [hstart, synthesizeFrom_empty, Preimage.configure_constants]
      exact main_fixed self
    · rw [synthesizeFrom_of_ne hstart]
      apply Operations.HasNoFixedWrites.fixedWritesLawful
      rw [Operations.HasNoFixedWrites, List.forall_iff_forall_mem]
      intro operation hoperation
      rw [mem_blank hoperation]
      trivial
  lookupActivationsWellFormed := by
    intro start input self
    by_cases hstart : start = {}
    · rw [hstart, synthesizeFrom_empty]
      exact main_lookup self
    · rw [synthesizeFrom_of_ne hstart, Operations.LookupActivationsWellFormed,
        List.forall_iff_forall_mem]
      intro operation hoperation
      rw [mem_blank hoperation]
      trivial
  lookupSelectorAssignmentsAgree_of_registered := by
    rintro ⟨⟩ counts _ input self
    simp only [Preimage.configure_output]
    intro _
    by_cases hstart : counts = {}
    · rw [hstart, synthesizeFrom_empty]
      exact Operations.lookupSelectorAssignmentsAgree_of_keygenRegistered_auxiliarySelectors_nil
        (main_registered self) (List.forall_iff_forall_mem.mpr StructuralBase.noAuxiliary)
    · rw [synthesizeFrom_of_ne hstart, Operations.LookupSelectorAssignmentsAgree,
        List.forall_iff_forall_mem]
      intro operation hoperation
      rw [mem_blank hoperation]
      exact RegionOperations.lookupSelectorAssignmentsAgree_nil
  lookupSelectorsAnchoredBy_of_registered := by
    rintro ⟨⟩ counts _ input self anchor _ _
    rw [Preimage.configure_output]
    by_cases hstart : counts = {}
    · rw [hstart, synthesizeFrom_empty]
      exact Operations.LookupSelectorsAnchoredBy.of_registered_auxiliarySelectors_nil
        (main_registered self) (List.forall_iff_forall_mem.mpr StructuralBase.noAuxiliary) anchor
    · rw [synthesizeFrom_of_ne hstart, Operations.LookupSelectorsAnchoredBy,
        List.forall_iff_forall_mem]
      intro operation hoperation
      rw [mem_blank hoperation]
      exact fun argument enabled row hmember => (List.not_mem_nil hmember).elim
  regionCount _ := 690
  regionCount_eq := by
    intro start input self
    show 690 = _
    by_cases hstart : start = {}
    · rw [hstart, synthesizeFrom_empty, main_regions]
    · rw [synthesizeFrom_of_ne hstart]
      exact (regionCount_replicate 690).symm
  synthesisSummary start input i :=
    FloorPlanner.synthesisSummary ((synthesizeFrom start input).operations i)
  synthesisSummary_eq _ _ _ := rfl

/-! ## Published, it is the native circuit -/

private theorem countP_erase (ops : Operations F) :
    (WitnessErasure.operations ops).countP isLoad = ops.countP isLoad := by
  unfold WitnessErasure.operations
  rw [List.countP_map]
  congr 1
  funext op
  cases op <;> rfl

private theorem countP_relocate (offset : Nat) (ops : Operations F) :
    (Chips.Relocation.operations offset ops).countP isLoad = ops.countP isLoad := by
  unfold Chips.Relocation.operations
  rw [List.countP_map]
  congr 1
  funext op
  cases op <;> rfl

private theorem countP_source : (Synthesis.operations activation).countP isLoad = 5 := by
  unfold Synthesis.operations
  rw [List.countP_append]
  have none : (Synthesis.toOperations activation : Operations F).countP isLoad = 0 := by
    refine List.countP_eq_zero.mpr fun op member => ?_
    unfold Synthesis.toOperations Chips.Synthesis.scheduleToOperations at member
    obtain ⟨step, _, rfl⟩ := List.mem_map.mp member
    cases step <;> simp only [isLoad, Bool.false_eq_true, not_false_eq_true]
  rw [none]
  rfl

private theorem public_countP (self : RegionIndex) :
    (WitnessCheckpoints.publicOperations self : Operations F).countP isLoad = 0 :=
  List.countP_eq_zero.mpr fun op member => by
    obtain ⟨_, _, _, rfl⟩ := public_copies self op member
    simp only [isLoad, Bool.false_eq_true, not_false_eq_true]

/-- The data path loads no table: the native circuit's five loads are its tables'. -/
theorem body_loads (self : RegionIndex) :
    ∀ op ∈ WitnessCheckpoints.bodyOperations self, ¬ isLoad op = true := by
  have counted := countP_erase ((WitnessCircuit.preimageCircuit Preimage.privatePrograms).operations
    self)
  rw [SourceRelocation.preimage_operations Preimage.privatePrograms self, countP_relocate,
    countP_source, preimage_split, List.countP_append, List.countP_append, public_countP] at counted
  have tables : (Preimage.tables.operations 0 : Operations F).countP isLoad = 5 := rfl
  rw [tables] at counted
  exact List.countP_eq_zero.mp (by omega)

private theorem digestOf_toArray (self : RegionIndex) :
    (digestOf (WitnessCheckpoints.serialize7Output self)).toArray =
      WitnessCheckpoints.serialize7Output self := by
  have size : (WitnessCheckpoints.serialize7Output self).size = 32 := rfl
  apply Array.ext
  · simp [digestOf, size]
  · intro j left right
    simp only [digestOf, Vector.toArray_ofFn, Array.getElem_ofFn]
    exact getElem!_pos _ j right

private theorem preimage_next (self : RegionIndex) :
    (WitnessCircuit.preimageCircuit Preimage.privatePrograms).nextRegionIndex self =
      (WitnessCircuit.synthesize Preimage.privatePrograms).nextRegionIndex self := by
  rw [Preimage.preimage_source, Circuit.nextRegionIndex_bind]
  unfold Preimage.finish
  simp only [Circuit.nextRegionIndex_bind, Preimage.expose_next]
  rfl

theorem publish_main : publish main = Preimage.assertion := by
  funext i
  have ops : (publish main).operations i = Preimage.assertion.operations i := by
    rw [Preimage.assertion_operations]
    show List.filter _ (main.operations i) ++
      ((Preimage.expose (main.output i).toArray).operations (main.nextRegionIndex i) ++
        List.filter _ (main.operations i)) = (WitnessCircuit.preimageCircuit _).operations i
    rw [preimage_split, main_body, main_output, main_next, WitnessCheckpoints.synthesize_output,
      WitnessCheckpoints.synthesize_next, digestOf_toArray,
      ← WitnessCheckpoints.public_operations,
      List.filter_append, List.filter_append,
      List.filter_eq_self.mpr fun op member => by simpa using body_loads i op member,
      List.filter_eq_nil_iff.mpr fun op member => body_loads i op member]
    have kept : List.filter (!isLoad ·) (Preimage.tables.operations 0 : Operations F) = [] := rfl
    have loads : List.filter isLoad (Preimage.tables.operations 0 : Operations F) =
      Preimage.tables.operations 0 := rfl
    rw [kept, loads, List.append_nil, List.nil_append]
  have next : (publish main).nextRegionIndex i = Preimage.assertion.nextRegionIndex i :=
    (preimage_next i).symm
  show ((), (publish main).operations i, (publish main).nextRegionIndex i) =
    ((), Preimage.assertion.operations i, Preimage.assertion.nextRegionIndex i)
  rw [ops, next]

/-! ## The candidate -/

/-- Byte `i` in region `i`, advice column 1, row 0, where `WitnessCircuit.assignBytes` puts it. -/
def inputCells : Interface.InputCells := fun i => Cell.of i.val 0 (⟨1⟩ : Column .advice)

private theorem loop_output (items : List (WitgenIR F 1)) (initial : Array (AssignedCell F))
    (cache : WitnessCircuit.Cache) (self : RegionIndex) :
    (Inputs.loop items initial cache).output self =
      (initial ++ ((List.range items.length).map
        fun j => AssignedCell.of (self + j) 0 (⟨1⟩ : Column .advice)).toArray, cache) := by
  induction items generalizing initial self with
  | nil => simp; rfl
  | cons item items ih =>
    unfold Inputs.loop at ih ⊢
    rw [WitnessBuild.forIn_yield_cons, WitnessBuild.bind_output,
      show (Inputs.appendAssigned item initial cache).output self =
        (initial.push (.of self 0 (⟨1⟩ : Column .advice)), cache) from
        Inputs.appendAssigned_output item initial cache self,
      show (Inputs.appendAssigned item initial cache).nextRegionIndex self = self + 1 from rfl, ih]
    congr 1
    apply Array.ext'
    simp only [Array.toList_append, Array.toList_push, List.length_cons,
      List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, List.append_assoc,
      List.singleton_append, Nat.add_zero, Nat.succ_eq_add_one]
    refine congrArg _ (congrArg _ (List.map_congr_left fun j _ => ?_))
    rw [Nat.add_assoc, Nat.add_comm 1 j]

/-- The cells `assignBytes` returns are the ones `inputCells` declares. -/
private theorem assignBytes_cell (self : RegionIndex) (i : Fin 24) :
    ((WitnessCircuit.assignBytes Preimage.privatePrograms []).output self).1[i.val]! =
      AssignedCell.of (self + i.val) 0 (⟨1⟩ : Column .advice) := by
  rw [Inputs.source_loop]
  change ((Inputs.loop _ #[] []).output self).1[i.val]! = _
  rw [loop_output]
  simp

/-- The declared cells read what Clean-midnight's extractor reads, so the native proofs carry over. -/
theorem extract_inputCells (self : RegionIndex) (env : Placed Environment F) :
    Interface.extract inputCells () self env = Preimage.extractedMessage self env := by
  apply Vector.ext
  intro i hi
  simp only [Interface.extract, Vector.getElem_ofFn, Preimage.extractedMessage,
    Body.extractedMessage, BodyInput.extractMessage, Vector.getElem_mapFinRange,
    PrepareCircuit.cellValue]
  rw [assignBytes_cell self ⟨i, hi⟩]
  rfl

def candidate : Configured.Candidate :=
  { Config := ConfigureCounts, configure := Preimage.configure, synthesize := synthesizeFrom,
    k := 13, inputCells }

private theorem bind_plan {α β : Type} (p : Configure F α) (f : α → Configure F β)
    (counts : ConfigureCounts) :
    (p >>= f).plan counts =
      (((f (p.plan counts).1).plan ((p.plan counts).2.2.apply counts)).1,
        (p.plan counts).2.1.append
          ((f (p.plan counts).1).plan ((p.plan counts).2.2.apply counts)).2.1,
        (p.plan counts).2.2.append
          ((f (p.plan counts).1).plan ((p.plan counts).2.2.apply counts)).2.2) :=
  rfl

private theorem pure_plan {α : Type} (a : α) (counts : ConfigureCounts) :
    (pure a : Configure F α).plan counts = (a, {}, {}) :=
  rfl

private theorem startCounts_plan (counts : ConfigureCounts) :
    (Preimage.startCounts : Configure F ConfigureCounts).plan counts = (counts, {}, {}) :=
  rfl

private theorem countDelta_empty_append (delta : ConfigureCountDelta) :
    ({} : ConfigureCountDelta).append delta = delta := by
  cases delta
  simp [ConfigureCountDelta.append]

private theorem countDelta_append_empty (delta : ConfigureCountDelta) :
    delta.append ({} : ConfigureCountDelta) = delta := by
  cases delta
  simp [ConfigureCountDelta.append]

private theorem countDelta_empty_apply (counts : ConfigureCounts) :
    ({} : ConfigureCountDelta).apply counts = counts := by
  cases counts
  simp [ConfigureCountDelta.apply]

private theorem run_snd {α : Type} (p : Configure F α) (cs : ConstraintSystem F) :
    (p.run cs).2 =
      (p.plan (ConfigureCounts.ofConstraintSystem cs)).2.1.apply cs
        ((p.plan (ConfigureCounts.ofConstraintSystem cs)).2.2.apply
          (ConfigureCounts.ofConstraintSystem cs)) :=
  rfl

/-- The program registers what `Frontend.SHA256.configure` does: the start counts it reads and
returns register nothing. -/
theorem program_plan (counts : ConfigureCounts) :
    (candidate.program.plan counts).2 = (Frontend.SHA256.configure.plan counts).2 := by
  unfold Configured.Candidate.program candidate Preimage.configure
  dsimp only
  rw [bind_plan, startCounts_plan]
  dsimp only
  rw [countDelta_empty_apply, bind_plan]
  dsimp only
  rw [pure_plan]
  dsimp only
  rw [ConfigureDelta.empty_append, countDelta_empty_append, ConfigureDelta.append_empty,
    countDelta_append_empty]

theorem source_eq : Backend.compile candidate.program = configured := by
  unfold configured Backend.compile
  rw [run_snd, run_snd, program_plan]

theorem config_eq : candidate.config = ({} : ConfigureCounts) := by
  show ((Preimage.configure ()).run {}).1 = _
  rw [Configure.run_fst, ConfigureCounts.ofConstraintSystem_empty]
  exact Preimage.configure_output () {}

theorem compiled_eq : candidate.compiled = Baseline.candidate := by
  have circuit : candidate.circuit = Preimage.assertion := by
    show publish (synthesizeFrom candidate.config ()) = _
    rw [config_eq, synthesizeFrom_empty]
    exact publish_main
  unfold Configured.Candidate.compiled
  rw [source_eq, circuit]
  rfl

private theorem capacity {env : Environment F}
    (rows : env.usableRows = Rust.usableRows candidate.compiled) : Preimage.Capacity env :=
  Baseline.capacity env (rows.trans (congrArg Rust.usableRows compiled_eq))

private theorem spec_of_values (env : Placed Environment F) (outputs : Array (AssignedCell F))
    (message : SHA256.Spec.Message)
    (value : BodyInput.values env outputs = (SHA256.Spec.digest message).toArray) :
    SHA256.Spec.digest message = (values (eval env (digestOf outputs))).map ZMod.val := by
  have size : outputs.size = 32 := by
    simpa [BodyInput.values] using congrArg Array.size value
  apply Vector.ext
  intro j h
  rw [Vector.getElem_map, eval_digest env _ j h]
  have at_j := congrArg (fun xs : Array Nat => xs[j]!) value
  simp only [BodyInput.values] at at_j
  rw [getElem!_pos _ j (by simpa [size] using h), getElem!_pos _ j (by simpa using h),
    Array.getElem_map, Vector.getElem_toArray] at at_j
  rw [← at_j]
  simp only [cells, digestOf, Vector.getElem_ofFn, PrepareCircuit.cellValue]
  rw [getElem!_pos outputs j (by omega)]

/-- The data path with its own tables: a byte message in the cells the extractor reads, its
SHA-256 out. -/
theorem main_sound (self : RegionIndex) (env : Placed Environment F)
    (capacity : Preimage.Capacity env.env)
    (satisfied : Constraints env.place env.env (main.operations self) self) :
    Interface.Spec () (eval env (main.output self)) (Preimage.extractedMessage self env) := by
  rw [main_operations, constraints_append] at satisfied
  obtain ⟨range, spread⟩ := Preimage.tables_sound _ env capacity satisfied.2
  have body := satisfied.1
  rw [Preimage.synthesize_operations] at body
  obtain ⟨bytes, value, _⟩ := Body.body_sound Preimage.privatePrograms [] self env range spread
    (Linear.cacheMeaning_nil env) body
  have value' :
      BodyInput.values env ((WitnessCircuit.synthesize Preimage.privatePrograms).output self) =
      (SHA256.Spec.digest (Preimage.extractedMessage self env)).toArray := by
    rw [Preimage.synthesize_output]
    exact value
  exact ⟨bytes, spec_of_values env _ _ value'⟩

/-- Honest witnesses satisfy the data path and assign the hint's message. -/
theorem main_complete (self : RegionIndex) (env : Placed ProverEnvironment F)
    (capacity : Preimage.Capacity env.env.toEnvironment)
    (bytes : SHA256.Spec.Bytes (Preimage.hintMessage env.env.hint))
    (witnesses : ExtendsWitnesses env.place env.env (main.operations self) self) :
    Constraints env.place env.env.toEnvironment (main.operations self) self ∧
      Preimage.extractedMessage self env.toEnvironment = Preimage.hintMessage env.env.hint := by
  rw [main_operations, extendsWitnesses_append] at witnesses
  have loaded := Preimage.tables_complete _ env witnesses.2
  obtain ⟨range, spread⟩ := Preimage.tables_sound _ env.toEnvironment capacity loaded
  have body := witnesses.1
  rw [Preimage.synthesize_operations] at body
  obtain ⟨satisfied, _, _⟩ := Body.body_complete Preimage.privatePrograms env range spread
    (Preimage.privatePrograms_honest env bytes) [] self (Linear.cacheMeaning_nil _) body
  have full : ExtendsWitnesses env.place env.env
      ((WitnessCircuit.preimageCircuit Preimage.privatePrograms).operations self) self := by
    rw [Preimage.preimage_witnesses, Preimage.synthesize_lawful]
    exact ⟨body, witnesses.2⟩
  refine ⟨?_, Preimage.extractedMessage_honest self env capacity bytes full⟩
  rw [main_operations, constraints_append]
  refine ⟨?_, loaded⟩
  rw [Preimage.synthesize_operations]
  exact satisfied

theorem soundness : FormalCircuit.Soundness (elaborated := elaborated) candidate.configure
    candidate.synthesize candidate.config (Interface.extract inputCells)
    (Interface.EnvAssumptions (Rust.usableRows candidate.compiled))
    Interface.Assumptions Interface.Spec := by
  rw [config_eq]
  intro i env input rows _ satisfied
  change Constraints env.place env.env ((synthesizeFrom {} input).operations i) i at satisfied
  rw [synthesizeFrom_empty] at satisfied
  change Interface.Spec _ (eval env ((synthesizeFrom {} input).output i))
    (Interface.extract inputCells () i env)
  rw [synthesizeFrom_empty, extract_inputCells]
  exact main_sound i env (capacity rows) satisfied

theorem completeness : FormalCircuit.Completeness (elaborated := elaborated) candidate.configure
    candidate.synthesize candidate.config (Interface.extract inputCells)
    (Interface.EnvAssumptions (Rust.usableRows candidate.compiled))
    Interface.Assumptions Interface.ProverAssumptions Interface.ProverSpec := by
  rw [config_eq]
  intro i env input witnesses rows _ bytes
  change ExtendsWitnesses env.place env.env ((synthesizeFrom {} input).operations i) i at witnesses
  rw [synthesizeFrom_empty] at witnesses
  obtain ⟨satisfied, extracted⟩ := main_complete i env (capacity rows) bytes witnesses
  refine ⟨?_, (extract_inputCells i env.toEnvironment).trans extracted⟩
  change Constraints env.place env.env.toEnvironment ((synthesizeFrom {} input).operations i) i
  rw [synthesizeFrom_empty]
  exact satisfied

theorem mainCost : RowResources.measure candidate.compiled = Baseline.expected := by
  rw [compiled_eq]
  exact Baseline.measure_eq

theorem admitted : Admitted candidate.compiled := compiled_eq ▸ Baseline.admitted

theorem rowsHold : Rust.RowsHold candidate.compiled := compiled_eq ▸ Baseline.rowsHold

theorem exportable : Rust.Exportable candidate.compiled := compiled_eq ▸ Baseline.exportable

/-- Advice column 1 is equality-enabled in the native configuration. -/
theorem column_one : (⟨.advice, 1⟩ : AnyColumn) ∈ configured.permutation.toList := by
  decide +kernel

theorem copyable_of {source : Keygen.CS}
    (column : (⟨.advice, 1⟩ : AnyColumn) ∈ source.permutation.toList) :
    Interface.Copyable source inputCells :=
  fun _ => ⟨rfl, column⟩

theorem copyable : Interface.Copyable candidate.compiled.source inputCells := by
  rw [compiled_eq]
  exact copyable_of column_one

theorem checked : Configured.Checked candidate elaborated Baseline.expected :=
  { soundness, completeness, mainCost, admitted, rowsHold, exportable, copyable }

#print axioms checked

end Challenge.MidnightSHA256Pareto.ConfiguredBaseline
