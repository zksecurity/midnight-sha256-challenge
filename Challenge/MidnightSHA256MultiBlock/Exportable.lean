import Challenge.MidnightSHA256MultiBlock.ConfiguredBaseline

/-! Every witness program of the stock multi-block circuit, at any length, is structured IR, by the 24-byte board's
compositional argument (`MidnightSHA256Pareto.Baseline`) extended to the block loop. -/
namespace Challenge.MidnightSHA256MultiBlock.Exportable
open Halo2 Midnight Midnight.SHA256 Midnight.SHA256.MultiBlock
open Challenge.MidnightSHA256Pareto.Rust


private theorem exportable_enable (s row : ℕ) (self : RegionIndex) :
    exportableRegion ((WitnessCircuit.enable s row).operations self) = true := by
  simp [WitnessCircuit.enable, RegionCircuit.operations, SHA256.activation, exportableRegion]

private theorem exportable_sa (index row : ℕ) (value : U64Expr F) (self : RegionIndex) :
    exportableRegion ((WitnessCircuit.sa index row value).operations self) = true := rfl

private theorem exportable_scopy (source : WitnessCircuit.Cell) (index row : ℕ)
    (self : RegionIndex) :
    exportableRegion ((WitnessCircuit.scopy source index row).operations self) = true := rfl

private theorem exportable_region {α : Type} (name : String) (body : WitnessCircuit.Region α)
    (cache : WitnessCircuit.Cache) (i : RegionIndex) :
    MidnightSHA256Pareto.Rust.exportable (((WitnessCircuit.region name body).run cache).operations i) =
      exportableRegion (body.operations i) := by
  simp [WitnessCircuit.region]

private theorem exportable_constant (n : ℕ) (cache : WitnessCircuit.Cache) (i : RegionIndex) :
    MidnightSHA256Pareto.Rust.exportable (((WitnessCircuit.constant n).run cache).operations i) = true := by
  unfold WitnessCircuit.constant
  simp only [exportable_stateT_bind, exportable_stateT_get, Bool.true_and]
  split <;> simp [exportable_region]

private theorem exportable_constantWord (n : ℕ) (widths : Array ℕ) (cache : WitnessCircuit.Cache)
    (i : RegionIndex) :
    MidnightSHA256Pareto.Rust.exportable (((WitnessCircuit.constantWord n widths).run cache).operations i) = true := by
  simp only [WitnessCircuit.constantWord, WitnessCircuit.constantPair, exportable_stateT_bind,
    exportable_constant, exportable_stateT_pure, Bool.true_and, Bool.and_true]
  exact exportable_stateT_forIn_array widths _ _ _ _ fun _ _ _ _ _ => by simp [exportable_constant]

private theorem exportable_linearAux (terms : Array (F × FExpr F)) (init : FExpr F)
    (colsUsed : ℕ) (self : RegionIndex) :
    exportableRegion ((WitnessCircuit.linearAux terms init colsUsed).operations self) = true := by
  have hcustom : ∀ coeffs next row,
      exportableRegion ((WitnessCircuit.custom coeffs next row).operations self) = true := by
    intro coeffs next row
    simp only [WitnessCircuit.custom, exportableRegion_bind, exportable_enable,
      exportableRegion_assignFixed, exportableRegion_pure, Bool.true_and, Bool.and_true]
    exact Bool.and_eq_true_iff.mpr
      ⟨exportableRegion_forIn_range _ _ _ _ fun _ _ => by simp,
       exportableRegion_forIn_list _ _ _ _ fun _ _ _ => by simp⟩
  simp only [WitnessCircuit.linearAux, exportableRegion_bind, exportableRegion_pure, Bool.and_true]
  refine exportableRegion_forIn_range _ _ _ _ fun row acc => ?_
  simp only [exportableRegion_bind, exportableRegion_assignAdvice, exportableProgram_ofFExpr,
    Bool.true_and]
  split <;> simp only [exportableRegion_bind, exportableRegion_pure, hcustom, Bool.and_true] <;>
    exact exportableRegion_forIn_range _ _ _ _ fun _ _ => by simp

private theorem exportable_linearCombination (input : Array (F × WitnessCircuit.Cell))
    (cache : WitnessCircuit.Cache) (i : RegionIndex) :
    MidnightSHA256Pareto.Rust.exportable (((WitnessCircuit.linearCombination input).run cache).operations i) = true := by
  unfold WitnessCircuit.linearCombination
  simp only [exportable_stateT_bind, exportable_constant, Bool.true_and]
  split
  · rfl
  · split
    · rfl
    · simp only [exportable_region, exportableRegion_bind, exportable_linearAux,
        exportableRegion_pure, Bool.true_and, Bool.and_true]
      exact exportableRegion_forIn_range _ _ _ _ fun _ _ => by simp

private theorem exportable_plainAndSpread (width offset index : ℕ) (value : U64Expr F)
    (self : RegionIndex) :
    exportableRegion ((WitnessCircuit.plainAndSpread width offset index value).operations self) =
      true := by
  simp [WitnessCircuit.plainAndSpread, exportable_enable, exportable_sa]

private theorem exportable_addMod (summands : Array WitnessCircuit.Cell)
    (zero : WitnessCircuit.Cell) (self : RegionIndex) :
    exportableRegion ((WitnessCircuit.addMod summands zero).operations self) = true := by
  simp only [WitnessCircuit.addMod, exportableRegion_bind, exportable_enable,
    exportable_plainAndSpread, exportable_sa, Bool.true_and, Bool.and_true]
  exact exportableRegion_forIn_range _ _ _ _ fun _ _ => by simp [exportable_scopy]

private theorem exportable_prepare (name : String) (selector : ℕ) (widths : Array ℕ)
    (summands : Array WitnessCircuit.Cell) (cache : WitnessCircuit.Cache) (i : RegionIndex) :
    MidnightSHA256Pareto.Rust.exportable (((WitnessCircuit.prepare name selector widths summands).run cache).operations i) =
      true := by
  simp only [WitnessCircuit.prepare, WitnessCircuit.prepareRegion, exportable_stateT_bind,
    exportable_constant, exportable_region, exportableRegion_bind, exportable_enable,
    exportable_addMod, exportable_sa, exportableRegion_pure, Bool.true_and, Bool.and_true]
  exact exportableRegion_forIn_range _ _ _ _ fun _ _ => by simp [exportable_plainAndSpread]

private theorem exportable_spread111110 (odd : Bool) (offset : ℕ) (value : U64Expr F)
    (self : RegionIndex) :
    exportableRegion ((WitnessCircuit.spread111110 odd offset value).operations self) = true := by
  simp only [WitnessCircuit.spread111110, exportableRegion_bind, exportable_enable,
    exportable_sa, Bool.true_and, Bool.and_true]
  exact Bool.and_eq_true_iff.mpr
    ⟨exportableRegion_forIn_range _ _ _ _ fun _ _ => by simp [exportable_plainAndSpread],
     exportableRegion_forIn_range _ _ _ _ fun _ _ => by simp [exportable_plainAndSpread]⟩

private theorem exportable_sigma {n : ℕ} (name : String) (selector : ℕ)
    (word : WitnessCircuit.Word) (targets : Vector (ℕ × ℕ) n) (recipe : Witness.Recipe n)
    (cache : WitnessCircuit.Cache) (i : RegionIndex) :
    MidnightSHA256Pareto.Rust.exportable (((WitnessCircuit.sigma name selector word targets recipe).run cache).operations i) =
      true := by
  simp only [WitnessCircuit.sigma, exportable_region, exportableRegion_bind, exportable_enable,
    exportable_spread111110, Bool.true_and, Bool.and_true]
  exact exportableRegion_forIn_range _ _ _ _ fun _ _ => by simp [exportable_scopy]

private theorem exportable_prepareA (summands : Array WitnessCircuit.Cell)
    (cache : WitnessCircuit.Cache) (i : RegionIndex) :
    MidnightSHA256Pareto.Rust.exportable
      (((WitnessCircuit.prepareA summands).run cache).operations i) = true := by
  simp [WitnessCircuit.prepareA, exportable_prepare]

private theorem exportable_prepareE (summands : Array WitnessCircuit.Cell)
    (cache : WitnessCircuit.Cache) (i : RegionIndex) :
    MidnightSHA256Pareto.Rust.exportable
      (((WitnessCircuit.prepareE summands).run cache).operations i) = true := by
  simp [WitnessCircuit.prepareE, exportable_prepare]

private theorem exportable_compress (state : WitnessCircuit.Compression)
    (block : Array WitnessCircuit.Cell) (cache : WitnessCircuit.Cache) (j : RegionIndex) :
    MidnightSHA256Pareto.Rust.exportable
      (((MultiBlock.WitnessCircuit.compress state block).run cache).operations j) = true := by
  have hsched : ∀ block cache j, MidnightSHA256Pareto.Rust.exportable
      (((WitnessCircuit.messageSchedule block).run cache).operations j) = true := by
    intro block cache j
    have hmsg : ∀ s c k, MidnightSHA256Pareto.Rust.exportable
        (((WitnessCircuit.prepareMessage s).run c).operations k) = true := by
      intro s c k
      simp [WitnessCircuit.prepareMessage, WitnessCircuit.prepareMessageRegion, exportable_constant,
        exportable_region, exportable_enable, exportable_addMod, exportable_plainAndSpread,
        exportable_sa]
    simp only [WitnessCircuit.messageSchedule, exportable_stateT_bind, exportable_stateT_pure,
      Bool.and_true]
    exact Bool.and_eq_true_iff.mpr
      ⟨exportable_stateT_forIn_range _ _ _ _ _ fun _ _ _ _ => by simp [hmsg],
       exportable_stateT_forIn_range _ _ _ _ _ fun _ _ _ _ => by
         simp [WitnessCircuit.sigma0, WitnessCircuit.sigma1, exportable_sigma, hmsg]⟩
  have hround : ∀ state k w cache j, MidnightSHA256Pareto.Rust.exportable
      (((WitnessCircuit.compressionRound state k w).run cache).operations j) = true := by
    intro state k w cache j
    simp [WitnessCircuit.compressionRound, WitnessCircuit.bigSigma0, WitnessCircuit.bigSigma1,
      WitnessCircuit.majority, WitnessCircuit.choice, WitnessCircuit.prepareA,
      WitnessCircuit.prepareE, exportable_constant, exportable_region, exportable_enable,
      exportable_scopy, exportable_sa, exportable_spread111110, exportable_sigma,
      exportable_prepare]
  have hadd : ∀ initial final cache j, MidnightSHA256Pareto.Rust.exportable
      (((MultiBlock.WitnessCircuit.addStatesFull initial final).run cache).operations j) = true := by
    intro initial final cache j
    simp [MultiBlock.WitnessCircuit.addStatesFull, exportable_prepareA, exportable_prepareE]
  simp only [MultiBlock.WitnessCircuit.compress, exportable_stateT_bind, hsched, hadd,
    Bool.true_and, Bool.and_true]
  exact exportable_stateT_forIn_range _ _ _ _ _ fun _ _ _ _ => by simp [hround]

private theorem exportable_synthesize {m : Nat} (input : Vector (WitgenIR F 1) m)
    (hinput : ∀ p ∈ input.toArray.toList, exportableProgram p = true) (i : RegionIndex) :
    MidnightSHA256Pareto.Rust.exportable
      ((MultiBlock.WitnessCircuit.synthesize input).operations i) = true := by
  have hbytes : ∀ cache j, MidnightSHA256Pareto.Rust.exportable
      (((MultiBlock.WitnessCircuit.assignBytes input).run cache).operations j) = true := by
    intro cache j
    simp only [MultiBlock.WitnessCircuit.assignBytes, exportable_stateT_bind,
      exportable_stateT_pure, Bool.and_true]
    exact exportable_stateT_forIn_array input.toArray _ _ _ _ fun p hp _ _ _ => by
      simp [exportable_region, exportable_enable, hinput p hp]
  have hinit : ∀ cache j, MidnightSHA256Pareto.Rust.exportable
      (((WitnessCircuit.initialState).run cache).operations j) = true := by
    intro cache j
    simp [WitnessCircuit.initialState, WitnessCircuit.constantPair, exportable_constant,
      exportable_constantWord]
  have hpad : ∀ bytes cache j, MidnightSHA256Pareto.Rust.exportable
      (((MultiBlock.WitnessCircuit.pad bytes).run cache).operations j) = true := by
    intro bytes cache j
    simp only [MultiBlock.WitnessCircuit.pad, exportable_stateT_bind, exportable_constant,
      exportable_stateT_pure, Bool.true_and, Bool.and_true]
    exact exportable_stateT_forIn_array _ _ _ _ _ fun _ _ _ _ _ => by simp [exportable_constant]
  have hblock : ∀ bytes cache j, MidnightSHA256Pareto.Rust.exportable
      (((WitnessCircuit.blockFromBytes bytes).run cache).operations j) = true := by
    intro bytes cache j
    simp only [WitnessCircuit.blockFromBytes, exportable_stateT_bind, exportable_stateT_pure,
      Bool.and_true]
    exact exportable_stateT_forIn_range _ _ _ _ _ fun _ _ _ _ => by
      simp [exportable_linearCombination]
  have hword : ∀ word cache j, MidnightSHA256Pareto.Rust.exportable
      (((WitnessCircuit.wordToBytes word).run cache).operations j) = true := by
    intro word cache j
    simp only [WitnessCircuit.wordToBytes, WitnessCircuit.wordToBytesRegion, exportable_stateT_bind,
      exportable_region, exportableRegion_bind, exportable_linearAux,
      exportableRegion_constrainEqual, exportableRegion_pure, exportable_stateT_pure,
      Bool.true_and, Bool.and_true]
    exact exportableRegion_forIn_array _ _ _ _ fun _ _ _ => by simp [exportable_enable]
  simp only [MultiBlock.WitnessCircuit.synthesize, MultiBlock.WitnessCircuit.body, exportable_bind,
    exportable_pure, exportable_stateT_bind, hbytes, hinit, hpad, exportable_stateT_pure,
    Bool.true_and, Bool.and_true]
  exact Bool.and_eq_true_iff.mpr
    ⟨exportable_stateT_forIn_range _ _ _ _ _ fun _ _ _ _ => by
      simp [hblock, exportable_compress],
     exportable_stateT_forIn_array _ _ _ _ _ fun _ _ _ _ _ => by simp [hword]⟩

private theorem exportable_publish (main : Circuit F (Var Instances.MidnightSHA256MultiBlock.Interface.Output F))
    (i : RegionIndex) (h : MidnightSHA256Pareto.Rust.exportable (main.operations i) = true) :
    MidnightSHA256Pareto.Rust.exportable ((MidnightSHA256Pareto.Configured.publish main).operations i) =
      true := by
  unfold MidnightSHA256Pareto.Configured.publish MidnightSHA256Pareto.Rust.exportable at *
  simp only [Circuit.operations, List.all_append, List.all_filter, Bool.and_eq_true]
  refine ⟨?_, ?_, ?_⟩
  · exact List.all_eq_true.mpr fun op member => by
      have := List.all_eq_true.mp h op member
      cases op <;> simp_all
  · show List.all ((SHA256.Semantics.Preimage.expose (main.output i).toArray).operations
      (main.nextRegionIndex i)) _ = true
    rw [SHA256.Semantics.Preimage.expose_operations]
    simp
  · exact List.all_eq_true.mpr fun op member => by
      have := List.all_eq_true.mp h op member
      cases op <;> simp_all

variable (n : Nat)

theorem exportable :
    MidnightSHA256Pareto.Rust.Exportable (ConfiguredBaseline.candidate n).compiled := by
  unfold MidnightSHA256Pareto.Rust.Exportable MidnightSHA256Pareto.Rust.operations
  show MidnightSHA256Pareto.Rust.exportable ((MidnightSHA256Pareto.Configured.publish
    (ConfiguredBaseline.synthesizeFrom n (ConfiguredBaseline.candidate n).config ())).operations 0) = true
  rw [ConfiguredBaseline.config_eq, ConfiguredBaseline.synthesizeFrom_empty]
  apply exportable_publish
  unfold ConfiguredBaseline.main
  simp only [exportable_bind, SHA256.Semantics.Preimage.tables, shaTables, exportable_loadTable,
    exportable_pure, Bool.and_true]
  refine exportable_synthesize _ ?_ 0
  intro p hp
  rw [Vector.toList_toArray] at hp
  obtain ⟨idx, _, rfl⟩ := List.mem_iff_getElem.mp hp
  simp [Preimage.privatePrograms]

end Challenge.MidnightSHA256MultiBlock.Exportable
