import Challenge.MidnightSHA256Pareto.Admitted
import Midnight.SHA256.WitnessPlacementCertificate
import Midnight.SHA256.Admission.Certificate

/-! The native SHA-256 assertion as a Rust candidate, with every obligation Rust adds to Clean's
statements discharged for it at the baseline counts. -/
namespace Challenge.MidnightSHA256Pareto.Baseline
open Halo2 Halo2.FloorPlanner Midnight Midnight.SHA256 Midnight.SHA256.Semantics
open Midnight.Math.FloorPlanner Rust

attribute [local irreducible] configured Preimage.assertion Synthesis.operations
  WitnessCircuit.preimageCircuit Preimage.circuit

def candidate : Candidate := { source := configured, k := 13, circuit := Preimage.assertion }

theorem operations_eq : operations candidate = (Preimage.formal.synthesize () ()).operations 0 := rfl

/-- SHA has no constants column, so Rust's Simple planner places regions as `starts`. -/
theorem candidate_starts :
    Rust.starts candidate = SimpleFloorPlanner.starts (operations candidate) := by
  change Chips.Layout.Planner.simple.starts configured.constantColumn (operations candidate) = _
  rw [Admission.constantColumn]
  rfl

theorem usable_eq : usableRows candidate = 8183 := by
  exact Admission.usableRows

theorem capacity (env : Environment F) (rows : env.usableRows = usableRows candidate) :
    Preimage.Capacity env := by
  unfold Preimage.Capacity
  rw [WitnessInitial.range_length, WitnessInitial.spread_length, rows, usable_eq]
  decide

theorem noConstantColumns : configured.constantColumns = #[] := by decide +kernel

theorem tableColumns :
    Chips.OperationsLawful.tableColumns (operations candidate) = [11, 12, 13, 14, 15] := by
  have erased := congrArg Chips.OperationsLawful.tableColumns Admission.assertion_erased
  rw [Admission.Erasure.tableColumns] at erased
  exact erased.trans Admission.source_tableColumns

/-- SHA has no `rows` gate and only stated lookups: `Satisfied` is `Constraints`. -/
theorem satisfied_of {env : Environment F}
    (constraints : Constraints (place candidate) env (operations candidate) 0) :
    Satisfied candidate env :=
  Admission.satisfied tableColumns constraints

/-- SHA has no `rows` gate and only stated lookups. -/
theorem rowsHold : Rust.RowsHold candidate :=
  fun _ _ _ _ _ constraints => (satisfied_of constraints).2

section Exportable
open WitnessCircuit (Region Build Cache PlainSpread Word Compression plainState region
  constant constantPair constantWord initialState linearAux linearCombination assignBytes pad
  blockFromBytes plainAndSpread addMod prepareRegion prepare prepareMessageRegion
  prepareMessage spread111110 sigma sigma0 sigma1 bigSigma0 bigSigma1 messageSchedule
  majority choice compressionRound addStates wordToBytesRegion wordToBytes body
  sa scopy custom enable)

private theorem exportable_append (a b : Operations F) :
    exportable (a ++ b) = (exportable a && exportable b) :=
  List.all_append

private theorem exportableRegion_append (a b : RegionOperations F) :
    exportableRegion (a ++ b) = (exportableRegion a && exportableRegion b) :=
  List.all_append

private theorem exportableFExpr_add {x y : FExpr F}
    (hx : exportableFExpr x = true) (hy : exportableFExpr y = true) :
    exportableFExpr (x + y) = true := by
  change (exportableFExpr x && exportableFExpr y) = true
  simp [hx, hy]

private theorem exportableFExpr_mul {x y : FExpr F}
    (hx : exportableFExpr x = true) (hy : exportableFExpr y = true) :
    exportableFExpr (x * y) = true := by
  change (exportableFExpr x && exportableFExpr y) = true
  simp [hx, hy]

private theorem exportableFExpr_sub {x y : FExpr F}
    (hx : exportableFExpr x = true) (hy : exportableFExpr y = true) :
    exportableFExpr (x - y) = true :=
  exportableFExpr_add hx (exportableFExpr_mul rfl hy)

private theorem exportableU64Expr_spread32 {v : U64Expr F} (hv : exportableU64Expr v = true) :
    exportableU64Expr (WitnessIR.spread32 v) = true := by
  unfold WitnessIR.spread32
  suffices ∀ (xs : List Nat) (acc : U64Expr F), exportableU64Expr acc = true →
      exportableU64Expr (xs.foldl (fun acc i =>
        .lor acc (.shiftL (.land (.shiftR v (.const (UInt64.ofNat i))) (.const 1))
          (.const (UInt64.ofNat (2 * i))))) acc) = true from
    this (List.range 32) (.const 0) rfl
  intro xs
  induction xs with
  | nil => intro _ h; exact h
  | cons _ _ ih =>
    intro acc hacc
    exact ih _ (by simp [exportableU64Expr, hacc, hv])

private theorem exportableU64Expr_compactEven {v : U64Expr F} (hv : exportableU64Expr v = true) :
    exportableU64Expr (WitnessIR.compactEven v) = true := by
  have step : ∀ {x : U64Expr F} (s m : UInt64), exportableU64Expr x = true →
      exportableU64Expr (.land (.lor x (.shiftR x (.const s))) (.const m)) = true :=
    fun _ _ hx => by simp [exportableU64Expr, hx]
  unfold WitnessIR.compactEven
  exact step _ _ (step _ _ (step _ _ (step _ _ (step _ _ (by simp [exportableU64Expr, hv])))))

private theorem exportableU64Expr_limb {v : U64Expr F} (hv : exportableU64Expr v = true)
    (slice : Witness.Slice) : exportableU64Expr (WitnessIR.limb v slice) = true := by
  simp [WitnessIR.limb, exportableU64Expr, hv]

private theorem exportableU64Expr_limbs_getElem {n : Nat} (layout : Vector Witness.Slice n)
    {v : U64Expr F} (hv : exportableU64Expr v = true) (i : Nat) (hi : i < n) :
    exportableU64Expr (WitnessIR.limbs layout v)[i] = true := by
  simp only [WitnessIR.limbs, Vector.getElem_map]
  exact exportableU64Expr_limb hv layout[i]

private theorem exportableU64Expr_limbs_getElem! {n : Nat} (layout : Vector Witness.Slice n)
    {v : U64Expr F} (hv : exportableU64Expr v = true) (i : Nat) :
    exportableU64Expr (WitnessIR.limbs layout v)[i]! = true := by
  by_cases hi : i < n
  · rw [getElem!_pos _ i hi]; exact exportableU64Expr_limbs_getElem layout hv i hi
  · rw [getElem!_neg _ i hi]; rfl

private theorem exportableU64Expr_weighted {n : Nat} (recipe : Witness.Recipe n)
    {vs : Vector (U64Expr F) n} (hvs : ∀ i : Fin n, exportableU64Expr vs[i] = true) :
    exportableU64Expr (WitnessIR.weighted recipe vs) = true := by
  induction recipe with
  | nil => rfl
  | cons term rest ih =>
    rcases term with ⟨_, idx⟩
    change (exportableU64Expr (.mul (.const _) vs[idx]) && exportableU64Expr (WitnessIR.weighted rest vs)) = true
    simp only [exportableU64Expr, hvs idx, ih, Bool.and_self]

private theorem exportableU64Expr_sum {vs : List (U64Expr F)}
    (hvs : ∀ v ∈ vs, exportableU64Expr v = true) :
    exportableU64Expr (WitnessIR.sum vs) = true := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    change (exportableU64Expr v && exportableU64Expr (WitnessIR.sum rest)) = true
    rw [hvs v List.mem_cons_self, ih fun w hw => hvs w (List.mem_cons_of_mem _ hw)]
    rfl

private def RegExp {α : Type} (body : Region α) : Prop :=
  ∀ self, exportableRegion (body.operations self) = true

private theorem regExp_pure {α : Type} (v : α) : RegExp (pure v) := fun _ => rfl

private theorem regExp_bind {α β : Type} {first : Region α} {next : α → Region β}
    (hfirst : RegExp first) (hnext : ∀ x, RegExp (next x)) : RegExp (first >>= next) := by
  intro self
  change exportableRegion (first.operations self ++ (next (first.output self)).operations self) = true
  rw [exportableRegion_append, hfirst self, hnext (first.output self) self]
  rfl

private theorem regExp_forIn_list {α β : Type} (items : List α) (initial : β)
    {step : α → β → Region (ForInStep β)}
    (hstep : ∀ item state, item ∈ items → RegExp (step item state)) :
    RegExp (forIn items initial step) := by
  induction items generalizing initial with
  | nil => exact regExp_pure initial
  | cons item rest ih =>
    simp only [List.forIn_cons]
    refine regExp_bind (hstep item initial List.mem_cons_self) fun res => ?_
    cases res with
    | done next => exact regExp_pure next
    | yield next => exact ih next fun x st hx => hstep x st (List.mem_cons_of_mem _ hx)

private theorem regExp_forIn_array {α β : Type} (items : Array α) (initial : β)
    {step : α → β → Region (ForInStep β)}
    (hstep : ∀ item state, item ∈ items.toList → RegExp (step item state)) :
    RegExp (forIn items initial step) := by
  rw [← Array.forIn_toList]
  exact regExp_forIn_list items.toList initial hstep

private theorem regExp_forIn_range {β : Type} (r : Std.Legacy.Range) (initial : β)
    {step : Nat → β → Region (ForInStep β)}
    (hstep : ∀ item state, item ∈ List.range' r.start r.size r.step → RegExp (step item state)) :
    RegExp (forIn r initial step) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact regExp_forIn_list (List.range' r.start r.size r.step) initial hstep

private theorem regExp_enable (selector row : Nat) : RegExp (enable selector row) := by
  intro _
  show exportableRegion (SHA256.activation selector row) = true
  rw [exportableRegion, List.all_eq_true]
  intro op hop
  simp only [SHA256.activation, List.mem_append, List.mem_map, List.mem_filter] at hop
  rcases hop with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

private theorem regExp_assignFixed (col : Column .fixed) (row : Nat) (val : F) :
    RegExp (Halo2.assignFixed col row val) := fun _ => rfl

private theorem regExp_constrainEqual (l r : AssignedCell F) :
    RegExp (Halo2.constrainEqual l r) := fun _ => rfl

private theorem regExp_assignAdvice_prog (col : Column .advice) (row : Nat) (prog : WitgenIR F 1)
    (hprog : exportableProgram prog = true) :
    RegExp (Halo2.assignAdvice col row prog) := by
  intro _
  change (exportableProgram prog && true) = true
  simp [hprog]

private theorem regExp_assignAdvice (col : Column .advice) (row : Nat) (e : FExpr F)
    (he : exportableFExpr e = true) :
    RegExp (Halo2.assignAdvice col row (.ofFExpr e)) :=
  regExp_assignAdvice_prog col row (.ofFExpr e) (by simp [exportableProgram, Witgen.WitgenIROver.ofFExpr, he])

private theorem regExp_sa (index row : Nat) (v : U64Expr F) (hv : exportableU64Expr v = true) :
    RegExp (sa index row v) :=
  regExp_assignAdvice _ _ (.ofU64 v) hv

private theorem regExp_scopy (source : WitnessCircuit.Cell) (index row : Nat) :
    RegExp (scopy source index row) := fun _ => rfl

private theorem regExp_custom (coeffs : Array F) (next : F) (row : Nat) :
    RegExp (custom coeffs next row) := by
  unfold custom
  refine regExp_bind (regExp_enable 0 row) fun _ =>
    regExp_bind (regExp_forIn_range [:5] _ fun _ _ _ =>
      regExp_bind (regExp_assignFixed _ _ _) fun _ => regExp_pure _) fun _ =>
    regExp_bind (regExp_assignFixed _ _ _) fun _ =>
    regExp_bind (regExp_forIn_list [1, 2, 3] _ fun _ _ _ =>
      regExp_bind (regExp_assignFixed _ _ _) fun _ => regExp_pure _) fun _ => regExp_pure _

private def RegProp {α : Type} (Post : α → Prop) (body : Region α) : Prop :=
  ∀ self, exportableRegion (body.operations self) = true ∧ Post (body.output self)

private theorem regProp_pure {α : Type} {Post : α → Prop} {v : α} (hv : Post v) :
    RegProp Post (pure v) := fun _ => ⟨rfl, hv⟩

private theorem regProp_bind {α β : Type} {Mid : α → Prop} {Post : β → Prop}
    {f : Region α} {g : α → Region β}
    (hf : RegProp Mid f) (hg : ∀ x, Mid x → RegProp Post (g x)) : RegProp Post (f >>= g) := by
  intro self
  obtain ⟨hfe, hfm⟩ := hf self
  obtain ⟨hge, hgp⟩ := hg (f.output self) hfm self
  refine ⟨?_, hgp⟩
  change exportableRegion (f.operations self ++ (g (f.output self)).operations self) = true
  rw [exportableRegion_append, hfe, hge]; rfl

private theorem regProp_forIn_list {α β : Type} (items : List α) (Inv : List α → β → Prop)
    {init : β} {step : α → β → Region (ForInStep β)}
    (hinit : Inv items init)
    (hstep : ∀ item rest st, Inv (item :: rest) st →
      RegProp (fun res => match res with | .yield n => Inv rest n | .done n => Inv [] n) (step item st)) :
    RegProp (Inv []) (forIn items init step) := by
  induction items generalizing init with
  | nil => exact regProp_pure hinit
  | cons item rest ih =>
    simp only [List.forIn_cons]
    refine regProp_bind (hstep item rest init hinit) fun res hres => ?_
    cases res with
    | done next => exact regProp_pure hres
    | yield next => exact ih hres

private theorem regProp_forIn_range {β : Type} (r : Std.Legacy.Range) (Inv : List Nat → β → Prop)
    {init : β} {step : Nat → β → Region (ForInStep β)}
    (hinit : Inv (List.range' r.start r.size r.step) init)
    (hstep : ∀ item rest st, Inv (item :: rest) st →
      RegProp (fun res => match res with | .yield n => Inv rest n | .done n => Inv [] n) (step item st)) :
    RegProp (Inv []) (forIn r init step) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact regProp_forIn_list (List.range' r.start r.size r.step) Inv hinit hstep

private theorem regExp_linearAux (terms : Array (F × FExpr F)) (initial : FExpr F) (colsUsed : Nat)
    (hinit : exportableFExpr initial = true)
    (hterms : ∀ t ∈ terms.toList, exportableFExpr t.2 = true) :
    RegExp (linearAux terms initial colsUsed) := by
  unfold linearAux
  let rows := (terms.size + colsUsed - 1) / colsUsed
  have hAssign : ∀ (col : Column .advice) (row : Nat) (e : FExpr F),
      exportableFExpr e = true → RegProp (fun _ => True) (assignAdvice col row (.ofFExpr e)) :=
    fun col row e he self => ⟨regExp_assignAdvice col row e he self, trivial⟩
  have hCustom : ∀ (cs : Array F) (nxt : F) (row : Nat),
      RegProp (fun _ => True) (custom cs nxt row) :=
    fun cs nxt row self => ⟨regExp_custom cs nxt row self, trivial⟩
  have hmain : RegProp (fun _ => True) (do
      let mut assigned := #[]
      let mut output := default
      let mut resultValue := initial
      for row in [:rows] do
        let result ← assignAdvice ⟨0⟩ row (.ofFExpr resultValue)
        if row == 0 then output := result
        let mut coeffs : Array F := #[-1, 0, 0, 0, 0]
        let mut chunk : FExpr F := .const 0
        let count := min colsUsed (terms.size - row * colsUsed)
        for i in [:count] do
          let (coefficient, value) := terms[row * colsUsed + i]!
          assigned := assigned.push (← assignAdvice ⟨i + 1⟩ row (.ofFExpr value))
          coeffs := coeffs.set! (i + 1) coefficient
          chunk := chunk + .const coefficient * value
        custom coeffs (if row + 1 < rows then 1 else 0) row
        resultValue := resultValue - chunk
      return (output, assigned)) := by
    refine regProp_bind (Mid := fun (st : Array WitnessCircuit.Cell × WitnessCircuit.Cell × FExpr F) =>
        exportableFExpr st.2.2 = true) ?_ (fun _ _ => regProp_pure trivial)
    refine regProp_forIn_range [:rows]
      (fun _ (st : Array WitnessCircuit.Cell × WitnessCircuit.Cell × FExpr F) => exportableFExpr st.2.2 = true)
      hinit fun r _ st hst => ?_
    refine regProp_bind (hAssign ⟨0⟩ r st.2.2 hst) fun result _ => ?_
    suffices hjp : ∀ (output : WitnessCircuit.Cell),
        RegProp (fun res => match res with | .yield n => exportableFExpr n.2.2 = true | .done n => exportableFExpr n.2.2 = true)
          (let coeffs : Array F := #[-1, 0, 0, 0, 0]
           let chunk : FExpr F := .const 0
           let count := min colsUsed (terms.size - r * colsUsed)
           do
             let (assigned, coeffs, chunk) ←
               forIn [:count] (st.1, coeffs, chunk) fun i (assigned, coeffs, chunk) => do
                 let (coefficient, value) := terms[r * colsUsed + i]!
                 let assigned := assigned.push (← assignAdvice ⟨i + 1⟩ r (.ofFExpr value))
                 let coeffs := coeffs.set! (i + 1) coefficient
                 let chunk := chunk + .const coefficient * value
                 pure (ForInStep.yield (assigned, coeffs, chunk))
             custom coeffs (if r + 1 < rows then 1 else 0) r
             pure (ForInStep.yield (assigned, output, st.2.2 - chunk))) by
      dsimp only
      split <;> exact hjp _
    intro output
    let count := min colsUsed (terms.size - r * colsUsed)
    refine regProp_bind (Mid := fun (ist : Array WitnessCircuit.Cell × Array F × FExpr F) =>
        exportableFExpr ist.2.2 = true ∧ ∀ j ∈ ([] : List Nat), r * colsUsed + j < terms.size)
      ?_ fun ist hist =>
        regProp_bind (hCustom ist.2.1 _ r) fun _ _ => regProp_pure (exportableFExpr_sub hst hist.1)
    refine regProp_forIn_range [:count]
      (fun rem (ist : Array WitnessCircuit.Cell × Array F × FExpr F) =>
        exportableFExpr ist.2.2 = true ∧ ∀ j ∈ rem, r * colsUsed + j < terms.size)
      (init := (st.1, #[-1, 0, 0, 0, 0], .const 0))
      ⟨rfl, fun j hj => by
        change j ∈ List.range' 0 [:count].size 1 at hj
        rw [List.mem_range'_1] at hj
        have hc : j < count := by simpa [Std.Legacy.Range.size] using hj.2
        omega⟩
      fun i irest ist ⟨hist, hbd⟩ => ?_
    have hlt : r * colsUsed + i < terms.size := hbd i List.mem_cons_self
    have hv : exportableFExpr (terms[r * colsUsed + i]!).2 = true := by
      rw [getElem!_pos terms _ hlt]
      exact hterms _ (Array.getElem_mem_toList hlt)
    exact regProp_bind (hAssign ⟨i + 1⟩ r (terms[r * colsUsed + i]!).2 hv) fun _ _ =>
      regProp_pure ⟨exportableFExpr_add hist (exportableFExpr_mul rfl hv),
        fun j hj => hbd j (List.mem_cons_of_mem _ hj)⟩
  exact fun self => (hmain self).1

private theorem regExp_plainAndSpread (width offset index : Nat) (v : U64Expr F)
    (hv : exportableU64Expr v = true) : RegExp (plainAndSpread width offset index v) := by
  unfold plainAndSpread
  exact regExp_bind (regExp_enable 4 offset) fun _ =>
    regExp_bind (regExp_assignFixed _ _ _) fun _ =>
    regExp_bind (regExp_sa _ _ _ hv) fun _ =>
    regExp_bind (regExp_sa _ _ _ (exportableU64Expr_spread32 rfl)) fun _ => regExp_pure _

private theorem regExp_addMod (summands : Array WitnessCircuit.Cell) (zero : WitnessCircuit.Cell) :
    RegExp (addMod summands zero) := by
  unfold addMod
  have hsum : exportableU64Expr
      (WitnessIR.sum ((summands ++ Array.replicate (7 - summands.size) zero).toList.map WitnessIR.readNat)) = true := by
    apply exportableU64Expr_sum
    intro v hv
    rcases List.mem_map.mp hv with ⟨_, _, rfl⟩
    rfl
  exact regExp_bind (regExp_enable 15 1) fun _ =>
    regExp_bind (regExp_forIn_range [:7] _ fun _ _ _ =>
      regExp_bind (regExp_scopy _ _ _) fun _ => regExp_pure _) fun _ =>
    regExp_bind (regExp_plainAndSpread 3 2 1 _ (by simp only [WitnessIR.carry32, exportableU64Expr, hsum, Bool.and_self])) fun _ =>
    regExp_sa 4 0 _ (by simp only [WitnessIR.sum32, exportableU64Expr, hsum, Bool.and_self])

private theorem regExp_prepareRegion (selector : Nat) (widths : Array Nat)
    (summands : Array WitnessCircuit.Cell) (zero : WitnessCircuit.Cell) :
    RegExp (prepareRegion selector widths summands zero) := by
  unfold prepareRegion
  exact regExp_bind (regExp_enable selector 1) fun _ =>
    regExp_bind (regExp_addMod summands zero) fun _ =>
    regExp_bind (regExp_sa 4 1 _ (exportableU64Expr_spread32 rfl)) fun _ =>
    regExp_bind (regExp_forIn_range [:widths.size] _ fun _ _ _ =>
      regExp_bind (regExp_plainAndSpread _ _ _ _ (exportableU64Expr_limb rfl _)) fun _ =>
        regExp_pure _) fun _ => regExp_pure _

private theorem regExp_prepareMessageRegion (summands : Array WitnessCircuit.Cell)
    (zero : WitnessCircuit.Cell) : RegExp (prepareMessageRegion summands zero) := by
  unfold prepareMessageRegion
  refine regExp_bind (regExp_enable 14 1) fun _ =>
    regExp_bind (regExp_addMod summands zero) fun plain => ?_
  have hl : ∀ (i : Nat) (hi : i < 8),
      exportableU64Expr (WitnessIR.limbs Witness.messageLayout (WitnessIR.readNat plain))[i] = true :=
    fun i hi => exportableU64Expr_limbs_getElem Witness.messageLayout rfl i hi
  exact regExp_bind (regExp_plainAndSpread 12 0 0 _ (hl 0 (by decide))) fun _ =>
    regExp_bind (regExp_plainAndSpread 7 0 1 _ (hl 4 (by decide))) fun _ =>
    regExp_bind (regExp_plainAndSpread 3 1 0 _ (hl 5 (by decide))) fun _ =>
    regExp_bind (regExp_plainAndSpread 4 1 1 _ (hl 6 (by decide))) fun _ =>
    regExp_bind (regExp_plainAndSpread 3 2 0 _ (hl 7 (by decide))) fun _ =>
    regExp_bind (regExp_sa 7 0 _ (hl 1 (by decide))) fun _ =>
    regExp_bind (regExp_sa 7 1 _ (hl 2 (by decide))) fun _ =>
    regExp_bind (regExp_sa 7 2 _ (hl 3 (by decide))) fun _ => regExp_pure _

private theorem regExp_spread111110 (odd : Bool) (offset : Nat) (v : U64Expr F)
    (hv : exportableU64Expr v = true) : RegExp (spread111110 odd offset v) := by
  unfold spread111110
  have hev : exportableU64Expr (WitnessIR.evenBits v) = true := exportableU64Expr_compactEven hv
  have hod : exportableU64Expr (WitnessIR.oddBits v) = true :=
    exportableU64Expr_compactEven (by simp [exportableU64Expr, hv])
  exact regExp_bind (regExp_enable 11 (offset + 1)) fun _ =>
    regExp_bind (regExp_forIn_range [:3] _ fun i _ _ =>
      regExp_bind (regExp_plainAndSpread _ _ _ _ (exportableU64Expr_limbs_getElem! Witness.parityLayout hev i)) fun _ =>
        regExp_pure _) fun _ =>
    regExp_bind (regExp_forIn_range [:3] _ fun i _ _ =>
      regExp_bind (regExp_plainAndSpread _ _ _ _ (exportableU64Expr_limbs_getElem! Witness.parityLayout hod i)) fun _ =>
        regExp_pure _) fun _ =>
    regExp_sa 4 offset _ (by cases odd <;> simp [hev, hod])

private theorem regExp_wordToBytesRegion (word : WitnessCircuit.Cell) :
    RegExp (wordToBytesRegion word) := by
  unfold wordToBytesRegion
  refine regExp_bind (regExp_linearAux _ (.expr word) 1 rfl fun t ht => ?_) fun _ =>
    regExp_bind (regExp_forIn_array #[3, 2, 1, 0] _ fun _ _ _ =>
      regExp_bind (regExp_enable 3 _) fun _ =>
      regExp_bind (regExp_assignFixed _ _ _) fun _ => regExp_pure _) fun _ => regExp_pure _
  simp only [Array.toList_map, List.mem_map] at ht
  rcases ht with ⟨_, _, rfl⟩
  exact exportableU64Expr_limb rfl _

private def BuildExp {α : Type} (b : Build α) : Prop :=
  ∀ cache self, exportable ((b.run cache).operations self) = true

private theorem buildExp_pure {α : Type} (v : α) : BuildExp (pure v) := fun _ _ => rfl

private theorem buildExp_bind {α β : Type} {first : Build α} {next : α → Build β}
    (hfirst : BuildExp first) (hnext : ∀ x, BuildExp (next x)) : BuildExp (first >>= next) := by
  intro cache self
  change exportable ((first.run cache).operations self ++
    (((next ((first.run cache).output self).1).run ((first.run cache).output self).2).operations _)) = true
  rw [exportable_append, hfirst cache self, hnext _ _ _]
  rfl

private theorem buildExp_region {α : Type} (name : String) {body : Region α} (h : RegExp body) :
    BuildExp (region name body) := by
  intro _ self
  change (exportableRegion (body.operations self) && true) = true
  simp [h self]

private theorem buildExp_forIn_list {α β : Type} (items : List α) (initial : β)
    {step : α → β → Build (ForInStep β)}
    (hstep : ∀ item state, item ∈ items → BuildExp (step item state)) :
    BuildExp (forIn items initial step) := by
  induction items generalizing initial with
  | nil => exact buildExp_pure initial
  | cons item rest ih =>
    simp only [List.forIn_cons]
    refine buildExp_bind (hstep item initial List.mem_cons_self) fun res => ?_
    cases res with
    | done next => exact buildExp_pure next
    | yield next => exact ih next fun x st hx => hstep x st (List.mem_cons_of_mem _ hx)

private theorem buildExp_forIn_array {α β : Type} (items : Array α) (initial : β)
    {step : α → β → Build (ForInStep β)}
    (hstep : ∀ item state, item ∈ items.toList → BuildExp (step item state)) :
    BuildExp (forIn items initial step) := by
  rw [← Array.forIn_toList]
  exact buildExp_forIn_list items.toList initial hstep

private theorem buildExp_forIn_range {β : Type} (r : Std.Legacy.Range) (initial : β)
    {step : Nat → β → Build (ForInStep β)}
    (hstep : ∀ item state, item ∈ List.range' r.start r.size r.step → BuildExp (step item state)) :
    BuildExp (forIn r initial step) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact buildExp_forIn_list (List.range' r.start r.size r.step) initial hstep

private theorem buildExp_constant (n : Nat) : BuildExp (constant n) := by
  unfold constant
  refine buildExp_bind (fun _ _ => rfl) fun cache => ?_
  cases cache.find? (fun entry => entry.1 == (n : F).val) with
  | some entry => exact buildExp_pure entry.2
  | none =>
    exact buildExp_bind (buildExp_region "Assign fixed" (regExp_assignFixed _ _ _)) fun cell =>
      buildExp_bind (fun _ _ => rfl) fun _ => buildExp_pure cell

private theorem buildExp_constantPair (n : Nat) : BuildExp (constantPair n) := by
  unfold constantPair
  exact buildExp_bind (buildExp_constant _) fun _ =>
    buildExp_bind (buildExp_constant _) fun _ => buildExp_pure _

private theorem buildExp_constantWord (n : Nat) (widths : Array Nat) : BuildExp (constantWord n widths) := by
  unfold constantWord
  exact buildExp_bind (buildExp_constantPair n) fun _ =>
    buildExp_bind (buildExp_forIn_array widths _ fun _ _ _ =>
      buildExp_bind (buildExp_constant _) fun _ => buildExp_pure _) fun _ => buildExp_pure _

private theorem buildExp_initialState : BuildExp initialState := by
  unfold initialState
  exact buildExp_bind (buildExp_constantWord _ _) fun _ =>
    buildExp_bind (buildExp_constantPair _) fun _ =>
    buildExp_bind (buildExp_constantPair _) fun _ =>
    buildExp_bind (buildExp_constant _) fun _ =>
    buildExp_bind (buildExp_constantWord _ _) fun _ =>
    buildExp_bind (buildExp_constantPair _) fun _ =>
    buildExp_bind (buildExp_constantPair _) fun _ =>
    buildExp_bind (buildExp_constant _) fun _ => buildExp_pure _

private theorem buildExp_linearCombination (input : Array (F × WitnessCircuit.Cell)) :
    BuildExp (linearCombination input) := by
  unfold linearCombination
  refine buildExp_bind (buildExp_constant 0) fun zero => ?_
  dsimp only
  split
  · exact buildExp_pure zero
  · split
    · exact buildExp_pure _
    · refine buildExp_region "Linear combination" ?_
      let terms := input.filter fun (coeff, cell) => coeff != 0 && cell != zero
      let values := terms.map fun (coefficient, cell) => (coefficient, (.expr cell : FExpr F))
      have hvals : ∀ t ∈ values.toList, exportableFExpr t.2 = true := by
        intro t ht
        simp only [values, Array.toList_map, List.mem_map] at ht
        rcases ht with ⟨_, _, rfl⟩
        rfl
      have hres : exportableFExpr
          (values.foldl (fun acc (coeff, value) => acc + .const coeff * value) (.const 0)) = true := by
        rw [← Array.foldl_toList]
        suffices ∀ (xs : List (F × FExpr F)) (acc : FExpr F), exportableFExpr acc = true →
            (∀ x ∈ xs, exportableFExpr x.2 = true) →
            exportableFExpr (xs.foldl (fun acc (c, v) => acc + .const c * v) acc) = true from
          this values.toList (.const 0) rfl hvals
        intro xs
        induction xs with
        | nil => intro _ h _; exact h
        | cons x _ ih =>
          intro acc hacc hxs
          exact ih _ (exportableFExpr_add hacc (exportableFExpr_mul rfl (hxs x List.mem_cons_self)))
            fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      exact regExp_bind (regExp_linearAux values _ 4 hres hvals) fun _ =>
        regExp_bind (regExp_forIn_range [:terms.size] _ fun _ _ _ =>
          regExp_bind (regExp_constrainEqual _ _) fun _ => regExp_pure _) fun _ => regExp_pure _

private theorem buildExp_assignBytes (input : Vector (WitgenIR F 1) 24)
    (hinput : ∀ p ∈ input.toArray.toList, exportableProgram p = true) :
    BuildExp (assignBytes input) := by
  unfold assignBytes
  refine buildExp_bind (buildExp_forIn_array input.toArray #[] fun p _ hp => ?_) fun _ => buildExp_pure _
  exact buildExp_bind (buildExp_region "assign_many_small"
    (regExp_bind (regExp_enable 3 0) fun _ =>
      regExp_bind (regExp_assignFixed _ _ _) fun _ =>
      regExp_assignAdvice_prog _ _ p (hinput p hp))) fun _ => buildExp_pure _

private theorem buildExp_pad (bytes : Array WitnessCircuit.Cell) : BuildExp (pad bytes) := by
  unfold pad
  exact buildExp_bind (buildExp_constant 128) fun _ =>
    buildExp_bind (buildExp_constant 0) fun _ =>
    buildExp_bind (buildExp_forIn_array #[0, 0, 0, 0, 0, 0, 0, 192] _ fun _ _ _ =>
      buildExp_bind (buildExp_constant _) fun _ => buildExp_pure _) fun _ => buildExp_pure _

private theorem buildExp_blockFromBytes (bytes : Array WitnessCircuit.Cell) :
    BuildExp (blockFromBytes bytes) := by
  unfold blockFromBytes
  exact buildExp_bind (buildExp_forIn_range [:16] #[] fun _ _ _ =>
    buildExp_bind (buildExp_linearCombination _) fun _ => buildExp_pure _) fun _ => buildExp_pure _

private theorem buildExp_prepare (name : String) (selector : Nat) (widths : Array Nat)
    (summands : Array WitnessCircuit.Cell) : BuildExp (prepare name selector widths summands) := by
  unfold prepare
  exact buildExp_bind (buildExp_constant 0) fun zero =>
    buildExp_region name (regExp_prepareRegion selector widths summands zero)

private theorem buildExp_prepareMessage (summands : Array WitnessCircuit.Cell) :
    BuildExp (prepareMessage summands) := by
  unfold prepareMessage
  exact buildExp_bind (buildExp_constant 0) fun zero =>
    buildExp_region "prepare message word" (regExp_prepareMessageRegion summands zero)

private theorem buildExp_sigma {n : Nat} (name : String) (selector : Nat) (word : Word)
    (targets : Vector (Nat × Nat) n) (recipe : Witness.Recipe n) :
    BuildExp (sigma name selector word targets recipe) := by
  unfold sigma
  refine buildExp_region name ?_
  exact regExp_bind (regExp_enable selector 1) fun _ =>
    regExp_bind (regExp_forIn_range [:n] _ fun _ _ _ =>
      regExp_bind (regExp_scopy _ _ _) fun _ => regExp_pure _) fun _ =>
    regExp_spread111110 false 0 _ (exportableU64Expr_weighted recipe fun _ => by simp [Vector.getElem_ofFn]; rfl)

private theorem buildExp_messageSchedule (block : Array WitnessCircuit.Cell) :
    BuildExp (messageSchedule block) := by
  unfold messageSchedule
  exact buildExp_bind (buildExp_forIn_range [:16] #[] fun _ _ _ =>
      buildExp_bind (buildExp_prepareMessage _) fun _ => buildExp_pure _) fun _ =>
    buildExp_bind (buildExp_forIn_range [16:64] _ fun _ _ _ =>
      buildExp_bind (buildExp_sigma _ _ _ _ _) fun _ =>
      buildExp_bind (buildExp_sigma _ _ _ _ _) fun _ =>
      buildExp_bind (buildExp_prepareMessage _) fun _ => buildExp_pure _) fun _ => buildExp_pure _

private theorem buildExp_majority (a b c : WitnessCircuit.Cell) : BuildExp (majority a b c) := by
  unfold majority
  exact buildExp_region "Maj(A, B, C)"
    (regExp_bind (regExp_enable 5 1) fun _ =>
      regExp_bind (regExp_scopy _ _ _) fun _ =>
      regExp_bind (regExp_scopy _ _ _) fun _ =>
      regExp_bind (regExp_scopy _ _ _) fun _ =>
      regExp_spread111110 true 0 _ rfl)

private theorem buildExp_choice (e f g : WitnessCircuit.Cell) : BuildExp (choice e f g) := by
  unfold choice
  exact buildExp_bind (buildExp_constant 0x5555555555555555) fun _ =>
    buildExp_region "Ch(E, F, G)"
      (regExp_bind (regExp_enable 6 1) fun _ =>
        regExp_bind (regExp_enable 6 4) fun _ =>
        regExp_bind (regExp_scopy _ _ _) fun _ =>
        regExp_bind (regExp_scopy _ _ _) fun _ =>
        regExp_bind (regExp_scopy _ _ _) fun _ =>
        regExp_bind (regExp_scopy _ _ _) fun _ =>
        regExp_bind (regExp_sa 5 3 _ rfl) fun _ =>
        regExp_bind (regExp_scopy _ _ _) fun _ =>
        regExp_bind (regExp_scopy _ _ _) fun _ =>
        regExp_bind (regExp_spread111110 true 0 _ rfl) fun _ =>
        regExp_bind (regExp_scopy _ _ _) fun _ =>
        regExp_bind (regExp_spread111110 true 3 _ rfl) fun _ =>
        regExp_bind (regExp_scopy _ _ _) fun _ =>
        regExp_sa 6 1 _ rfl)

private theorem buildExp_compressionRound (state : Compression) (k : Nat) (w : WitnessCircuit.Cell) :
    BuildExp (compressionRound state k w) := by
  unfold compressionRound
  exact buildExp_bind (buildExp_constant k) fun _ =>
    buildExp_bind (buildExp_sigma _ _ _ _ _) fun _ =>
    buildExp_bind (buildExp_majority _ _ _) fun _ =>
    buildExp_bind (buildExp_sigma _ _ _ _ _) fun _ =>
    buildExp_bind (buildExp_choice _ _ _) fun _ =>
    buildExp_bind (buildExp_prepare _ _ _ _) fun _ =>
    buildExp_bind (buildExp_prepare _ _ _ _) fun _ => buildExp_pure _

private theorem buildExp_addStates (initial final : Compression) :
    BuildExp (addStates initial final) := by
  unfold addStates
  exact buildExp_bind (buildExp_forIn_range [:8] #[] fun i _ _ =>
    if hi : i < 4 then by
      simp only [hi, ↓reduceIte]
      exact buildExp_bind (buildExp_prepare _ _ _ _) fun _ => buildExp_pure _
    else by
      simp only [hi, ↓reduceIte]
      exact buildExp_bind (buildExp_prepare _ _ _ _) fun _ => buildExp_pure _) fun _ => buildExp_pure _

private theorem buildExp_wordToBytes (word : WitnessCircuit.Cell) : BuildExp (wordToBytes word) := by
  unfold wordToBytes
  exact buildExp_bind (buildExp_region "decompose core" (regExp_wordToBytesRegion word)) fun _ =>
    buildExp_bind (buildExp_region "copy" (regExp_constrainEqual _ _)) fun _ => buildExp_pure _

private theorem buildExp_body_private : BuildExp (body Preimage.privatePrograms) := by
  unfold body
  have hpriv : ∀ p ∈ Preimage.privatePrograms.toArray.toList, exportableProgram p = true := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hi' : i < 24 := by simpa using hi
    change exportableProgram Preimage.privatePrograms[i] = true
    simp [Preimage.privatePrograms, exportableProgram, Witgen.WitgenIROver.ofFExpr, exportableFExpr, exportableU64Expr]
  exact buildExp_bind (buildExp_assignBytes Preimage.privatePrograms hpriv) fun _ =>
    buildExp_bind buildExp_initialState fun _ =>
    buildExp_bind (buildExp_pad _) fun _ =>
    buildExp_bind (buildExp_blockFromBytes _) fun _ =>
    buildExp_bind (buildExp_messageSchedule _) fun _ =>
    buildExp_bind (buildExp_forIn_range [:64] _ fun _ _ _ =>
      buildExp_bind (buildExp_compressionRound _ _ _) fun _ => buildExp_pure _) fun _ =>
    buildExp_bind (buildExp_addStates _ _) fun digest =>
    buildExp_bind (buildExp_forIn_array digest #[] fun word _ _ =>
      buildExp_bind (buildExp_wordToBytes word) fun _ => buildExp_pure _) fun _ => buildExp_pure _

private theorem exportable_expose (outputs : Array WitnessCircuit.Cell) (self : RegionIndex) :
    exportable ((Preimage.expose outputs).operations self) = true := by
  rw [Preimage.expose_operations]
  suffices ∀ xs : List Nat,
      exportable (xs.map fun i => Operation.constrainInstance outputs[i]!.cell ⟨1⟩ i) = true from
    this _
  intro xs
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem exportable_tables (self : RegionIndex) :
    exportable (Preimage.tables.operations self) = true := by
  simp only [Preimage.tables, shaTables, circuit_norm]
  rfl

end Exportable

attribute [local irreducible] WitnessCircuit.body WitnessCircuit.synthesize in
theorem exportable : Rust.Exportable candidate := by
  unfold Rust.Exportable
  rw [operations_eq, Preimage.formal_operations]
  unfold Preimage.circuit
  have hbody : Rust.exportable ((WitnessCircuit.body Preimage.privatePrograms []).operations 0) = true :=
    buildExp_body_private [] 0
  rw [Preimage.preimage_source, Circuit.operations_bind, exportable_append,
    Preimage.synthesize_operations, Preimage.finish_operations, exportable_append,
    hbody, exportable_expose, exportable_tables]
  rfl

def resources : Resources.Vector := ⟨8192, 8, 41, 4, 2, 2, 13, 3, 0, 335⟩

theorem resources_eq : Resources.measure candidate.source candidate.k = resources := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem placedRows_eq : V1.slottedSummaryEndFrom StructuralPlacementShapes.shapes
    StructuralPlacementData.starts.toList = 1911 := by
  decide +kernel

private theorem shapes : SimpleShapes.observe (operations candidate) =
    StructuralPlacementShapes.shapes := by
  rw [operations_eq, Preimage.formal_operations]
  unfold Preimage.circuit
  rw [SimpleShapes.observe_eq, Structural.summary, ← SimpleShapes.observe_eq,
    StructuralPlacement.source_shapes, StructuralPlacementShapes.shapes_eq]

theorem usedRows_eq : RowResources.usedRows candidate = 1911 := by
  unfold RowResources.usedRows
  rw [candidate_starts, ← SimpleShapes.starts_observe_native, ← SimpleShapes.observe_eq, shapes,
    StructuralPlacementData.starts_eq]
  exact placedRows_eq

def expected : RowResources.Vector :=
  { resources with
    queryEvaluations := 85, expressionMultiplications := 148, lookupInputTuples := 3,
    permutationColumns := 9, openedPolynomials := 59, instanceQueries := 2, blindingFactors := 8,
    usedRows := 1911 }

theorem measure_eq : RowResources.measure candidate = expected := by
  have queries : QueryResources.queryEvaluations candidate.source candidate.k = 85 := by
    decide +kernel
  have work : WorkResources.counts candidate.source candidate.k = ⟨148, 3, 9, 59, 2, 8⟩ := by
    decide +kernel
  unfold RowResources.measure expected
  rw [resources_eq, queries, work, usedRows_eq]

theorem admitted : Admitted candidate where
  supportedDomain := by decide +kernel
  publicColumns := by decide +kernel
  digestRows := by rw [usable_eq]; decide
  lookupCounts := by rw [usable_eq]; decide +kernel
  admission := Admission.native_admission
  v1Stated := by intro h; cases h
  constantsApart := by simp [candidate, noConstantColumns]
  points := by decide +kernel
  fits := by rw [usedRows_eq, usable_eq]; decide

end Challenge.MidnightSHA256Pareto.Baseline
