import Challenge.MidnightSHA256MultiBlock.ConfiguredBaseline
import Midnight.SHA256.MultiBlock.Structural
import Midnight.SHA256.MultiBlock.Generated
import Midnight.SHA256.Semantics.StructuralBase
import Midnight.SHA256.MultiBlock.Consumption

/-! Clean's elaborated structure for the stock candidate at any message length, as at 24 bytes
(`MidnightSHA256Pareto.ConfiguredBaseline.elaborated`), from the length's checked region facts and
region count (`MultiBlock.Generated`, through `MultiBlock.Structural`) and the copy and read
provenance (`Semantics.Consumption.consumed`). -/
namespace Challenge.MidnightSHA256MultiBlock.Elaborated
open Halo2 Midnight Midnight.SHA256 Midnight.SHA256.MultiBlock
open Challenge.Instances.MidnightSHA256MultiBlock ConfiguredBaseline

attribute [local irreducible] MultiBlock.WitnessCircuit.synthesize

private theorem mem_blank {n : Nat} {i : RegionIndex} {operation : Operation F}
    (h : operation ∈ (blank n).operations i) : operation = .region "" [] :=
  (List.mem_replicate.mp h).2

private theorem regionCount_replicate (n : ℕ) :
    Operations.regionCount (List.replicate n (.region "" [] : Operation F)) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Operations.regionCount, ih]
    omega

private theorem replicate_consumedCellsAssigned (n : ℕ) (self : RegionIndex) :
    Operations.ConsumedCellsAssigned (List.replicate n (.region "" [] : Operation F)) self [] := by
  induction n generalizing self with
  | zero => exact .nil self []
  | succ n ih =>
    rw [List.replicate_succ, Operations.ConsumedCellsAssigned, Operations.assignedFrom_region_iff]
    exact ⟨RegionOperations.AssignedFrom.nil _, ih (self + 1)⟩

variable (n : Nat)

private theorem synthesize_ok (G : MultiBlock.Generated n) (self : RegionIndex) :
    ((MultiBlock.WitnessCircuit.synthesize (Preimage.privatePrograms n)).operations self).Forall
      RegionFacts.RegionOK := by
  exact G.regionOK self

private abbrev tableOps (self : RegionIndex) : Operations F :=
  SHA256.Semantics.Preimage.tables.operations self

private theorem tables_eq (self : RegionIndex) : tableOps self =
    [.loadTable ⟨⟨11⟩⟩ (byteRangeRows.map fun x => (x.1 : F)),
      .loadTable ⟨⟨12⟩⟩ (byteRangeRows.map fun x => (x.2 : F)),
      .loadTable ⟨⟨13⟩⟩ (spreadRows.map fun x => (x.1 : F)),
      .loadTable ⟨⟨14⟩⟩ (spreadRows.map fun x => (x.2.1 : F)),
      .loadTable ⟨⟨15⟩⟩ (spreadRows.map fun x => (x.2.2 : F))] := rfl

private theorem main_split (self : RegionIndex) : (main n).operations self =
    (MultiBlock.WitnessCircuit.synthesize (Preimage.privatePrograms n)).operations self ++
      tableOps (self + ((MultiBlock.WitnessCircuit.synthesize (Preimage.privatePrograms n)).operations
        self).regionCount) := main_operations n self

theorem fixedColumns_eq : RegionFacts.fixedColumns = Semantics.StructuralBase.fixedColumns := by
  unfold Semantics.StructuralBase.fixedColumns
  decide +kernel

theorem permutation_sub : ∀ column ∈ RegionFacts.permutationColumns,
    column ∈ Semantics.StructuralBase.permutationColumns := by
  unfold Semantics.StructuralBase.permutationColumns
  intro column member
  simp only [RegionFacts.permutationColumns, List.mem_cons, List.not_mem_nil, or_false] at member
  have c9 : (⟨.fixed, 9⟩ : AnyColumn) ∈ configured.permutation.toList := by decide +kernel
  have c0 : (⟨.advice, 0⟩ : AnyColumn) ∈ configured.permutation.toList := by decide +kernel
  have c1 : (⟨.advice, 1⟩ : AnyColumn) ∈ configured.permutation.toList := by decide +kernel
  have c2 : (⟨.advice, 2⟩ : AnyColumn) ∈ configured.permutation.toList := by decide +kernel
  have c3 : (⟨.advice, 3⟩ : AnyColumn) ∈ configured.permutation.toList := by decide +kernel
  have c4 : (⟨.advice, 4⟩ : AnyColumn) ∈ configured.permutation.toList := by decide +kernel
  have i0 : (⟨.instance, 0⟩ : AnyColumn) ∈ configured.permutation.toList := by decide +kernel
  have i1 : (⟨.instance, 1⟩ : AnyColumn) ∈ configured.permutation.toList := by decide +kernel
  have c5 : (⟨.advice, 5⟩ : AnyColumn) ∈ configured.permutation.toList := by decide +kernel
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [c9, c0, c1, c2, c3, c4, i0, i1, c5]

theorem main_registered (G : MultiBlock.Generated n) (self : RegionIndex) :
    ((main n).operations self).KeygenRegistered cleanGates cleanLookups
      Semantics.StructuralBase.fixedColumns Semantics.StructuralBase.permutationColumns := by
  rw [main_split n, Operations.KeygenRegistered.append]
  refine ⟨?_, ?_⟩
  · have h := Structural.registered (synthesize_ok n G self)
    rw [fixedColumns_eq] at h
    exact h.mono (fun _ h => h) (fun _ h => h) (fun _ h => h) permutation_sub
  · rw [tables_eq]
    simp only [Operations.KeygenRegistered, List.Forall, Operation.KeygenRegistered]
    rw [← fixedColumns_eq]
    decide +kernel

theorem main_lookup (G : MultiBlock.Generated n) (self : RegionIndex) : ((main n).operations self).LookupActivationsWellFormed := by
  rw [main_split n]
  refine Operations.LookupActivationsWellFormed.append (Structural.lookup (synthesize_ok n G self)) ?_
  rw [tables_eq]
  simp [Operations.LookupActivationsWellFormed, List.Forall, Operation.LookupActivationsWellFormed]

theorem main_adviceWritesDistinct (G : MultiBlock.Generated n) (self : RegionIndex) :
    ((main n).operations self).AdviceWritesDistinct := by
  rw [main_split n, Operations.AdviceWritesDistinct, List.forall_append]
  refine ⟨Structural.adviceWritesDistinct (synthesize_ok n G self), ?_⟩
  rw [tables_eq]
  simp [List.Forall, Operation.AdviceWritesDistinct]

theorem main_fixed (G : MultiBlock.Generated n) (self : RegionIndex) : ((main n).operations self).FixedWritesLawful [] := by
  have ok := synthesize_ok n G self
  have loaded : ∀ n, (tableOps n).loadedTableColumns = [⟨11⟩, ⟨12⟩, ⟨13⟩, ⟨14⟩, ⟨15⟩] := by
    intro n
    have range : byteRangeRows ≠ [] := List.ne_nil_of_length_pos (by
      rw [SHA256.WitnessInitial.range_length]; decide)
    have spread : spreadRows ≠ [] := List.ne_nil_of_length_pos (by
      rw [SHA256.WitnessInitial.spread_length]; decide)
    rw [tables_eq]
    simp [Operations.loadedTableColumns, range, spread]
  have noFixed : ∀ n, (tableOps n).regionFixedColumns = [] := by
    intro n; rw [tables_eq]; rfl
  rw [main_split n]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.forall_append]
    refine ⟨Structural.fixedAgree ok, ?_⟩
    rw [tables_eq]
    simp [List.Forall, Operation.FixedAssignmentsAgree]
  · rw [Operations.loadedTableColumns_append, Structural.noLoads ok, List.nil_append, loaded]
    decide
  · rw [Operations.loadedTableColumns_append, Structural.noLoads ok, List.nil_append, loaded,
      Operations.regionFixedColumns_append, noFixed, List.append_nil]
    intro column hloaded hregion
    have low := Structural.fixedColumns_low ok column hregion
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hloaded
    rcases hloaded with rfl | rfl | rfl | rfl | rfl <;> simp at low
  · exact List.disjoint_nil_right _

theorem main_regions (G : MultiBlock.Generated n) (self : RegionIndex) :
    ((main n).operations self).regionCount = G.regionCount := by
  rw [main_split n, Operations.regionCount_append, G.regions, tables_eq]
  rfl

theorem blank_regions (G : MultiBlock.Generated n) :
    ConfiguredBaseline.regionCount n = G.regionCount := G.regions 0

theorem main_consumed (self : RegionIndex) : ((main n).operations self).ConsumedCellsAssigned self [] := by
  rw [main_split n]
  exact Semantics.Consumption.consumed n self

/-- Clean's elaborated structure, from any proof of the data path's copy and read provenance. -/
@[implicit_reducible] noncomputable def elaboratedOf (G : MultiBlock.Generated n)
    (consumed : ∀ self, ((main n).operations self).ConsumedCellsAssigned self []) :
    ElaboratedCircuit F Unit ConfigureCounts Interface.Input Interface.Output
      SHA256.Semantics.Preimage.configure (synthesizeFrom n) where
  configureInfo _ := inferInstance
  registered := by
    rintro ⟨⟩ counts _ input self
    simp only [SHA256.Semantics.Preimage.configure_output]
    by_cases hstart : counts = {}
    · rw [hstart, synthesizeFrom_empty]
      refine ((main_registered n G) self).mono ?_ ?_ ?_ ?_
      · intro gate hgate
        exact List.mem_append_right _ (by rw [SHA256.Semantics.Preimage.configure_gates]; exact hgate)
      · intro argument hargument
        exact List.mem_append_right _
          (by rw [SHA256.Semantics.Preimage.configure_lookups]; exact hargument)
      · intro column hcolumn
        exact List.mem_append_right _
          (by rw [SHA256.Semantics.Preimage.configure_fixedColumns]; exact hcolumn)
      · intro column hcolumn
        exact List.mem_append_left _
          (List.mem_append_right _ (SHA256.Semantics.Preimage.configure_permutation column hcolumn))
    · rw [show synthesizeFrom n counts input = blank n by simp [synthesizeFrom, hstart],
        Operations.KeygenRegistered, List.forall_iff_forall_mem]
      intro operation hoperation
      rw [mem_blank hoperation]
      trivial
  consumedCellsAssigned := by
    rintro ⟨⟩ counts _ input self
    simp only [SHA256.Semantics.Preimage.configure_output]
    by_cases hstart : counts = {}
    · rw [hstart, synthesizeFrom_empty]
      exact consumed self
    · rw [show synthesizeFrom n counts input = blank n by simp [synthesizeFrom, hstart]]
      exact replicate_consumedCellsAssigned _ self
  adviceWritesConsistent := by
    rintro ⟨⟩ counts _ _ input self
    simp only [SHA256.Semantics.Preimage.configure_output]
    by_cases hstart : counts = {}
    · rw [hstart, synthesizeFrom_empty]
      exact Operations.AdviceWritesDistinct.toConsistent self ((main_adviceWritesDistinct n G) self)
    · rw [show synthesizeFrom n counts input = blank n by simp [synthesizeFrom, hstart]]
      apply Operations.AdviceWritesDistinct.toConsistent self
      rw [Operations.AdviceWritesDistinct, List.forall_iff_forall_mem]
      intro operation hoperation
      rw [mem_blank hoperation]
      exact List.nodup_nil
  fixedWritesLawful := by
    rintro ⟨⟩ counts _ input self
    simp only [SHA256.Semantics.Preimage.configure_output]
    change ((synthesizeFrom n counts input).operations self).FixedWritesLawful
      ([] ++ ((SHA256.Semantics.Preimage.configure ()).delta counts).constants)
    by_cases hstart : counts = {}
    · rw [hstart, synthesizeFrom_empty, SHA256.Semantics.Preimage.configure_constants]
      exact (main_fixed n G) self
    · rw [show synthesizeFrom n counts input = blank n by simp [synthesizeFrom, hstart]]
      apply Operations.HasNoFixedWrites.fixedWritesLawful
      rw [Operations.HasNoFixedWrites, List.forall_iff_forall_mem]
      intro operation hoperation
      rw [mem_blank hoperation]
      trivial
  lookupActivationsWellFormed := by
    intro start input self
    by_cases hstart : start = {}
    · rw [hstart, synthesizeFrom_empty]
      exact (main_lookup n G) self
    · rw [show synthesizeFrom n start input = blank n by simp [synthesizeFrom, hstart],
        Operations.LookupActivationsWellFormed, List.forall_iff_forall_mem]
      intro operation hoperation
      rw [mem_blank hoperation]
      trivial
  lookupSelectorAssignmentsAgree_of_registered := by
    rintro ⟨⟩ counts _ input self
    simp only [SHA256.Semantics.Preimage.configure_output]
    intro _
    by_cases hstart : counts = {}
    · rw [hstart, synthesizeFrom_empty]
      exact Operations.lookupSelectorAssignmentsAgree_of_keygenRegistered_auxiliarySelectors_nil
        ((main_registered n G) self)
        (List.forall_iff_forall_mem.mpr Semantics.StructuralBase.noAuxiliary)
    · rw [show synthesizeFrom n counts input = blank n by simp [synthesizeFrom, hstart],
        Operations.LookupSelectorAssignmentsAgree, List.forall_iff_forall_mem]
      intro operation hoperation
      rw [mem_blank hoperation]
      exact RegionOperations.lookupSelectorAssignmentsAgree_nil
  lookupSelectorsAnchoredBy_of_registered := by
    rintro ⟨⟩ counts _ input self anchor _ _
    rw [SHA256.Semantics.Preimage.configure_output]
    by_cases hstart : counts = {}
    · rw [hstart, synthesizeFrom_empty]
      exact Operations.LookupSelectorsAnchoredBy.of_registered_auxiliarySelectors_nil
        ((main_registered n G) self)
        (List.forall_iff_forall_mem.mpr Semantics.StructuralBase.noAuxiliary) anchor
    · rw [show synthesizeFrom n counts input = blank n by simp [synthesizeFrom, hstart],
        Operations.LookupSelectorsAnchoredBy, List.forall_iff_forall_mem]
      intro operation hoperation
      rw [mem_blank hoperation]
      exact fun argument enabled row hmember => (List.not_mem_nil hmember).elim
  regionCount _ := G.regionCount
  regionCount_eq := by
    intro start input self
    show G.regionCount = _
    by_cases hstart : start = {}
    · rw [hstart, synthesizeFrom_empty, (main_regions n G)]
    · rw [show synthesizeFrom n start input = blank n by simp [synthesizeFrom, hstart]]
      exact (regionCount_replicate _).trans (blank_regions n G) |>.symm
  synthesisSummary start input i :=
    FloorPlanner.synthesisSummary ((synthesizeFrom n start input).operations i)
  synthesisSummary_eq _ _ _ := rfl

@[implicit_reducible] noncomputable def elaborated (G : MultiBlock.Generated n) :
    ElaboratedCircuit F Unit ConfigureCounts Interface.Input Interface.Output
      SHA256.Semantics.Preimage.configure (synthesizeFrom n) :=
  elaboratedOf n G (main_consumed n)

end Challenge.MidnightSHA256MultiBlock.Elaborated
