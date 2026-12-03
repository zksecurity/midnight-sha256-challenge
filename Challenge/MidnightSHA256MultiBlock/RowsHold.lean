import Challenge.MidnightSHA256MultiBlock.Baseline
import Midnight.SHA256.Admission.Certificate

/-! The stock multi-block candidate's every-row obligation. SHA has no `rows` gate and only stated
lookups once its five tables are its only loads (`Admission.satisfied`), and the data path loads
no table: every gadget emits only regions. -/
namespace Challenge.MidnightSHA256MultiBlock.RowsHold
open Halo2 Midnight Midnight.SHA256 Midnight.SHA256.MultiBlock
open Challenge.MidnightSHA256Pareto.Configured (isLoad)

/-- No operation loads a table. -/
def noLoads (ops : Operations F) : Bool := ops.all (!isLoad ·)

abbrev Build := WitnessCircuit.Build

theorem noLoads_append (xs ys : Operations F) :
    noLoads (xs ++ ys) = (noLoads xs && noLoads ys) := List.all_append

theorem noLoads_stateT_bind {α β : Type} (x : Build α) (f : α → Build β)
    (s : WitnessCircuit.Cache) (i : RegionIndex) :
    noLoads (((x >>= f).run s).operations i) =
      (noLoads ((x.run s).operations i) &&
        noLoads (((f ((x.run s).output i).1).run ((x.run s).output i).2).operations
          ((x.run s).nextRegionIndex i))) := by
  change noLoads (((x.run s) >>= fun p => (f p.1).run p.2).operations i) = _
  exact noLoads_append _ _

@[simp] theorem noLoads_stateT_pure {α : Type} (a : α) (s : WitnessCircuit.Cache)
    (i : RegionIndex) : noLoads (((pure a : Build α).run s).operations i) = true := rfl

@[simp] theorem noLoads_stateT_get (s : WitnessCircuit.Cache) (i : RegionIndex) :
    noLoads (((get : Build WitnessCircuit.Cache).run s).operations i) = true := rfl

@[simp] theorem noLoads_stateT_set (s s' : WitnessCircuit.Cache) (i : RegionIndex) :
    noLoads (((set s' : Build PUnit).run s).operations i) = true := rfl

@[simp] theorem noLoads_stateT_modify (g : WitnessCircuit.Cache → WitnessCircuit.Cache)
    (s : WitnessCircuit.Cache) (i : RegionIndex) :
    noLoads (((modify g : Build PUnit).run s).operations i) = true := rfl

@[simp] theorem noLoads_region {α : Type} (name : String) (body : WitnessCircuit.Region α)
    (s : WitnessCircuit.Cache) (i : RegionIndex) :
    noLoads (((WitnessCircuit.region name body).run s).operations i) = true := rfl

theorem noLoads_stateT_forIn_list {α β : Type} (xs : List α) (init : β)
    (step : α → β → Build (ForInStep β)) (s : WitnessCircuit.Cache) (i : RegionIndex)
    (hstep : ∀ x ∈ xs, ∀ acc s' j, noLoads (((step x acc).run s').operations j) = true) :
    noLoads (((forIn xs init step).run s).operations i) = true := by
  induction xs generalizing init s i with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, noLoads_stateT_bind, hstep x List.mem_cons_self init s i,
      Bool.true_and]
    cases ((step x init).run s).output i with
    | mk res s' =>
      cases res with
      | done b => rfl
      | yield b =>
        exact ih b s' (((step x init).run s).nextRegionIndex i) fun y hy =>
          hstep y (List.mem_cons_of_mem _ hy)

theorem noLoads_stateT_forIn_array {α β : Type} (xs : Array α) (init : β)
    (step : α → β → Build (ForInStep β)) (s : WitnessCircuit.Cache) (i : RegionIndex)
    (hstep : ∀ x ∈ xs.toList, ∀ acc s' j, noLoads (((step x acc).run s').operations j) = true) :
    noLoads (((forIn xs init step).run s).operations i) = true := by
  rw [← Array.forIn_toList]
  exact noLoads_stateT_forIn_list xs.toList init step s i hstep

theorem noLoads_stateT_forIn_range {β : Type} (r : Std.Legacy.Range) (init : β)
    (step : ℕ → β → Build (ForInStep β)) (s : WitnessCircuit.Cache) (i : RegionIndex)
    (hstep : ∀ k, ∀ acc s' j, noLoads (((step k acc).run s').operations j) = true) :
    noLoads (((forIn r init step).run s).operations i) = true := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact noLoads_stateT_forIn_list _ init step s i fun k _ acc s' j => hstep k acc s' j

/-- An action built from regions and the cache, inductively over the gadgets below. -/
def Regions {α : Type} (x : Build α) : Prop :=
  ∀ s i, noLoads ((x.run s).operations i) = true

theorem Regions.bind {α β : Type} {x : Build α} {f : α → Build β} (hx : Regions x)
    (hf : ∀ a, Regions (f a)) : Regions (x >>= f) := by
  intro s i
  rw [noLoads_stateT_bind, hx, hf]
  rfl

theorem Regions.pure {α : Type} (a : α) : Regions (Pure.pure a : Build α) := fun _ _ => rfl

theorem Regions.region {α : Type} (name : String) (body : WitnessCircuit.Region α) :
    Regions (WitnessCircuit.region name body) := fun _ _ => rfl

theorem Regions.get : Regions (get : Build WitnessCircuit.Cache) := fun _ _ => rfl

theorem Regions.modify (g : WitnessCircuit.Cache → WitnessCircuit.Cache) :
    Regions (modify g : Build PUnit) := fun _ _ => rfl

theorem Regions.forIn_list {α β : Type} (xs : List α) (init : β)
    (step : α → β → Build (ForInStep β)) (h : ∀ x acc, Regions (step x acc)) :
    Regions (forIn xs init step) :=
  fun s i => noLoads_stateT_forIn_list xs init step s i fun x _ acc s' j => h x acc s' j

theorem Regions.forIn_array {α β : Type} (xs : Array α) (init : β)
    (step : α → β → Build (ForInStep β)) (h : ∀ x acc, Regions (step x acc)) :
    Regions (forIn xs init step) :=
  fun s i => noLoads_stateT_forIn_array xs init step s i fun x _ acc s' j => h x acc s' j

theorem Regions.forIn_range {β : Type} (r : Std.Legacy.Range) (init : β)
    (step : ℕ → β → Build (ForInStep β)) (h : ∀ k acc, Regions (step k acc)) :
    Regions (forIn r init step) :=
  fun s i => noLoads_stateT_forIn_range r init step s i fun k acc s' j => h k acc s' j

/-- Peels binds, loops and branches down to regions, cache reads and writes and the given
gadget lemmas. -/
macro "regions_step" : tactic => `(tactic| first | with_reducible exact Regions.pure _ | with_reducible exact Regions.region _ _ | with_reducible exact Regions.get | with_reducible exact Regions.modify _ | apply Regions.bind | apply Regions.forIn_list | apply Regions.forIn_array | apply Regions.forIn_range | (dsimp (config := { proj := false, iota := false }) only) | (split) | (intro))

syntax "regions" ("[" term,* "]")? : tactic

macro_rules
  | `(tactic| regions) => `(tactic| repeat regions_step)
  | `(tactic| regions [$ts,*]) => do
    let mut step ← `(tactic| regions_step)
    for t in ts.getElems do
      step ← `(tactic| first | (focus (with_reducible apply $t; done)) | $step:tactic)
    `(tactic| repeat $step:tactic)

theorem constant (n : ℕ) : Regions (WitnessCircuit.constant n) := by
  unfold WitnessCircuit.constant
  regions

theorem constantPair (n : ℕ) : Regions (WitnessCircuit.constantPair n) := by
  unfold WitnessCircuit.constantPair
  regions [constant]

theorem constantWord (n : ℕ) (widths : Array ℕ) : Regions (WitnessCircuit.constantWord n widths) := by
  unfold WitnessCircuit.constantWord
  regions [constant, constantPair]

theorem linearCombination (input : Array (F × WitnessCircuit.Cell)) :
    Regions (WitnessCircuit.linearCombination input) := by
  unfold WitnessCircuit.linearCombination
  regions [constant]

theorem prepare (name : String) (selector : ℕ) (widths : Array ℕ)
    (summands : Array WitnessCircuit.Cell) :
    Regions (WitnessCircuit.prepare name selector widths summands) := by
  unfold WitnessCircuit.prepare
  regions [constant]

theorem prepareA (summands : Array WitnessCircuit.Cell) :
    Regions (WitnessCircuit.prepareA summands) := by
  unfold WitnessCircuit.prepareA
  regions [prepare]

theorem prepareE (summands : Array WitnessCircuit.Cell) :
    Regions (WitnessCircuit.prepareE summands) := by
  unfold WitnessCircuit.prepareE
  regions [prepare]

theorem sigma {n : ℕ} (name : String) (selector : ℕ) (word : WitnessCircuit.Word)
    (targets : Vector (ℕ × ℕ) n) (recipe : Witness.Recipe n) :
    Regions (WitnessCircuit.sigma name selector word targets recipe) := by
  unfold WitnessCircuit.sigma
  regions

theorem prepareMessage (summands : Array WitnessCircuit.Cell) :
    Regions (WitnessCircuit.prepareMessage summands) := by
  unfold WitnessCircuit.prepareMessage
  regions [constant]

theorem messageSchedule (block : Array WitnessCircuit.Cell) :
    Regions (WitnessCircuit.messageSchedule block) := by
  unfold WitnessCircuit.messageSchedule WitnessCircuit.sigma0 WitnessCircuit.sigma1
  regions [prepareMessage, sigma]

theorem compressionRound (state : WitnessCircuit.Compression) (k : ℕ) (w : WitnessCircuit.Cell) :
    Regions (WitnessCircuit.compressionRound state k w) := by
  unfold WitnessCircuit.compressionRound WitnessCircuit.bigSigma0 WitnessCircuit.bigSigma1
    WitnessCircuit.majority WitnessCircuit.choice
  regions [constant, prepareA, prepareE, sigma]

theorem compress (state : WitnessCircuit.Compression) (block : Array WitnessCircuit.Cell) :
    Regions (MultiBlock.WitnessCircuit.compress state block) := by
  unfold MultiBlock.WitnessCircuit.compress MultiBlock.WitnessCircuit.addStatesFull
  regions [messageSchedule, compressionRound, prepareA, prepareE]

theorem wordToBytes (word : WitnessCircuit.Cell) : Regions (WitnessCircuit.wordToBytes word) := by
  unfold WitnessCircuit.wordToBytes
  regions

theorem serialize (digest : Array WitnessCircuit.Cell) :
    Regions (SHA256.Semantics.Digest.serialize digest) := by
  rw [SHA256.Semantics.Digest.source_loop]
  unfold SHA256.Semantics.Digest.loop SHA256.Semantics.Digest.appendBytes
  regions [wordToBytes]

theorem body {m : Nat} (input : Vector (WitgenIR F 1) m) :
    Regions (MultiBlock.WitnessCircuit.body input) := by
  rw [MultiBlock.Body.source_body]
  unfold MultiBlock.Body.suffix MultiBlock.Body.blocks MultiBlock.Body.step
    MultiBlock.WitnessCircuit.assignBytes WitnessCircuit.initialState MultiBlock.WitnessCircuit.pad
    WitnessCircuit.blockFromBytes
  regions [constant, constantPair, constantWord, linearCombination, compress, serialize]

private theorem tableColumns_noLoads {ops : Operations F} (h : noLoads ops = true) :
    Chips.OperationsLawful.tableColumns ops = [] := by
  unfold Chips.OperationsLawful.tableColumns
  refine List.filterMap_eq_nil_iff.mpr fun op member => ?_
  have := List.all_eq_true.mp h op member
  cases op <;> simp_all [isLoad]

private theorem noLoads_filter (ops : Operations F) : noLoads (ops.filter (!isLoad ·)) = true :=
  List.all_eq_true.mpr fun _ member => (List.mem_filter.mp member).2

private theorem filter_isLoad {ops : Operations F} (h : noLoads ops = true) :
    ops.filter isLoad = [] :=
  List.filter_eq_nil_iff.mpr fun op member => by
    have := List.all_eq_true.mp h op member
    simpa using this

variable (n : Nat)

theorem tableColumns :
    Chips.OperationsLawful.tableColumns
      (MidnightSHA256Pareto.Rust.operations (ConfiguredBaseline.candidate n).compiled) =
      [11, 12, 13, 14, 15] := by
  unfold MidnightSHA256Pareto.Rust.operations
  show Chips.OperationsLawful.tableColumns ((MidnightSHA256Pareto.Configured.publish
    (ConfiguredBaseline.synthesizeFrom n (ConfiguredBaseline.candidate n).config ())).operations 0) = _
  rw [ConfiguredBaseline.config_eq, ConfiguredBaseline.synthesizeFrom_empty]
  have synth : noLoads ((MultiBlock.WitnessCircuit.synthesize (Preimage.privatePrograms n)).operations
      0) = true := by
    rw [Preimage.synthesize_operations]
    exact body (Preimage.privatePrograms n) [] 0
  show Chips.OperationsLawful.tableColumns
    (List.filter (!isLoad ·) ((ConfiguredBaseline.main n).operations 0) ++
      ((SHA256.Semantics.Preimage.expose ((ConfiguredBaseline.main n).output 0).toArray).operations
          ((ConfiguredBaseline.main n).nextRegionIndex 0) ++
        List.filter isLoad ((ConfiguredBaseline.main n).operations 0))) = _
  unfold Chips.OperationsLawful.tableColumns
  rw [List.filterMap_append, List.filterMap_append, ← Chips.OperationsLawful.tableColumns,
    tableColumns_noLoads (noLoads_filter _), SHA256.Semantics.Preimage.expose_operations,
    ConfiguredBaseline.main_operations, List.filter_append, filter_isLoad synth]
  have loads : ∀ n, List.filter isLoad (SHA256.Semantics.Preimage.tables.operations n : Operations F) =
      SHA256.Semantics.Preimage.tables.operations n := fun _ => rfl
  have ops : ∀ n, (SHA256.Semantics.Preimage.tables.operations n : Operations F) =
      [.loadTable ⟨⟨11⟩⟩ (byteRangeRows.map fun x => (x.1 : F)),
        .loadTable ⟨⟨12⟩⟩ (byteRangeRows.map fun x => (x.2 : F)),
        .loadTable ⟨⟨13⟩⟩ (spreadRows.map fun x => (x.1 : F)),
        .loadTable ⟨⟨14⟩⟩ (spreadRows.map fun x => (x.2.1 : F)),
        .loadTable ⟨⟨15⟩⟩ (spreadRows.map fun x => (x.2.2 : F))] := fun _ => rfl
  have range : byteRangeRows ≠ [] := List.ne_nil_of_length_pos (by
    rw [SHA256.WitnessInitial.range_length]; decide)
  have spread : spreadRows ≠ [] := List.ne_nil_of_length_pos (by
    rw [SHA256.WitnessInitial.spread_length]; decide)
  rw [List.nil_append, loads, ops]
  simp [range, spread]

theorem rowsHold : Rust.RowsHold n (ConfiguredBaseline.candidate n).compiled := by
  intro env _ _ _ _ _
  have transport : ∀ source, source = configured →
      Chips.CertifiedCircuit.RowGatesHold source
          (MidnightSHA256Pareto.Rust.operations (ConfiguredBaseline.candidate n).compiled)
          (ConfiguredBaseline.candidate n).compiled.k env.toEnvironment ∧
        Chips.CertifiedCircuit.RowLookupsHold source
          (MidnightSHA256Pareto.Rust.operations (ConfiguredBaseline.candidate n).compiled)
          (ConfiguredBaseline.candidate n).compiled.k env.toEnvironment := by
    rintro _ rfl
    exact ⟨Chips.CertifiedCircuit.RowGatesHold.of_owned SHA256.Admission.gatesOwned _ _ _,
      Chips.CertifiedCircuit.RowLookupsHold.of_stated
        (SHA256.Admission.lookupsStated (tableColumns n)) _ _⟩
  exact transport _ (ConfiguredBaseline.source_eq n)

end Challenge.MidnightSHA256MultiBlock.RowsHold
