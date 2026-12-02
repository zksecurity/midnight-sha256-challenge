import Midnight.SHA256.Semantics.Formal
import Midnight.SHA256.WitnessInitialTables
import Clean.Halo2.WitnessExecution
import Clean.Halo2.WitnessExecution.Bridge
import Midnight.Chips.CertifiedCircuit

/-! What Rust's keygen and prover make of a candidate: its source configuration, placement,
initial environment, generated witness, exportability and every-row meaning. The relation,
extractor and public digest coordinates are fixed in the instance `Interface`; source
configuration, tables, selectors, layout and Rust's floor planner (Simple or V1) may change. -/
namespace Challenge.MidnightSHA256Pareto.Rust
open Halo2 Midnight Midnight.SHA256 Midnight.SHA256.Semantics

/-- Rust's floor planners. V1 fills the source's constants columns. -/
inductive Planner where
  | simple
  | v1
  deriving DecidableEq, Repr

structure Candidate where
  source : Keygen.CS
  k : Nat
  circuit : Circuit F Unit
  planner : Planner := .simple

abbrev Message := Spec.Message

def operations (candidate : Candidate) : Operations F := candidate.circuit.operations 0

def layoutPlanner (candidate : Candidate) : Chips.Layout.Planner :=
  match candidate.planner with
  | .simple => .simple
  | .v1 => .v1 candidate.source.constantColumns.toList

/-- Region starts as Rust's planner places them, deferred constants included. -/
def starts (candidate : Candidate) : List Nat :=
  (layoutPlanner candidate).starts candidate.source.constantColumn (operations candidate)

def place (candidate : Candidate) (region : RegionIndex) : Nat :=
  (starts candidate).toArray[region]!

def usableRows (candidate : Candidate) : Nat :=
  2 ^ candidate.k - candidate.source.blindingFactors - 1

/-- Table initialization comes only from actual load operations. An empty load writes
nothing in Rust; duplicate nonempty loads and table bounds are rejected by admission. -/
def tableValues : Operations F → Nat → List F
  | [], _ => []
  | .loadTable table values :: rest, column =>
      if table.inner.index = column ∧ values ≠ [] then values else tableValues rest column
  | _ :: rest, column => tableValues rest column

/-- Value assigned to `(column, row)` by a region's `assignFixed` at placement `place`, or `0` if
none. Under `FixedWritesLawful` and planner disjointness, every `assignFixed` targeting a physical
cell agrees on its value. -/
def regionFixedValue (place : RegionIndex → Nat) :
    Operations F → RegionIndex → Nat → Nat → F
  | [], _, _, _ => 0
  | .region _ body :: rest, self, column, row =>
      match body.findSome? fun
        | .assignFixed c r v =>
            if c.index = column ∧ place self + r = row then some v else none
        | _ => none with
      | some v => v
      | none => regionFixedValue place rest (self + 1) column row
  | _ :: rest, self, column, row => regionFixedValue place rest self column row

/-- The prover's initial environment after keygen: zero advice, frozen fixed columns (loaded tables
with row-0 default fill, and explicit `assignFixed` constants on non-table fixed columns), `digest`
on instance column 1, and `hint`. Only these two depend on the message, so other message lengths
reuse it. -/
def initialWith (candidate : Candidate) (digest : Vector Nat 32) (hint : ProverHint F) :
    ProverEnvironment F where
  get column row := match column.kind with
    | .advice => 0
    | .fixed =>
      if row < 0 then 0 else
        let values := tableValues (operations candidate) column.index
        if values.isEmpty then
          regionFixedValue (place candidate) (operations candidate) 0 column.index row.toNat
        else if row.toNat < values.length then values[row.toNat]! else values[0]!
    | .instance => if column.index = 1 ∧ 0 ≤ row ∧ row.toNat < 32 then
        (digest.toArray[row.toNat]! : F) else 0
  usableRows := usableRows candidate
  hint := hint

/-- The 24-byte message's digest and hint. -/
def initial (candidate : Candidate) (message : Message) : ProverEnvironment F :=
  initialWith candidate (Spec.digest message) (WitnessInitial.hintFor message)

def assignments (candidate : Candidate) : List (Assignment F) :=
  Operations.assignments (place candidate) (operations candidate) 0

/-- Whether a gate, additive gate or lookup of `source` reads fixed column `column`. -/
def readsFixed (source : Keygen.CS) (column : Nat) : Bool :=
  let reads (e : Keygen.E) := e.queryAtoms.any fun
    | .fixed c _ => c.index == column
    | _ => false
  (source.gates ++ source.trashcans).any (fun g => g.constraints.any fun (_, p) => reads p) ||
    source.lookups.any fun l => reads l.selector || l.inputs.any (·.any reads) || l.table.any reads

/-- Whether a copy endpoint lies in fixed column `column` at a cell its own region does not
`assignFixed`. -/
def copiesUnwritten (ops : Operations F) (column : Nat) : Bool :=
  let written (cell : Cell) := (indexedRegions ops 0).1.any fun (region, body) =>
    region == cell.regionIndex && body.any fun
      | .assignFixed fixed row _ => fixed.index == column && row == cell.rowOffset
      | _ => false
  (operationDeclaredCopies ops).any fun (left, right) => [left, right].any fun
    | .cell cell => cell.column == ⟨.fixed, column⟩ && !written cell
    | _ => false

def generatedWith (candidate : Candidate) (digest : Vector Nat 32) (hint : ProverHint F) :
    ProverEnvironment F :=
  Execute.run (place candidate) (assignments candidate) (initialWith candidate digest hint)

def generated (candidate : Candidate) (message : Message) : ProverEnvironment F :=
  Execute.run (place candidate) (assignments candidate) (initial candidate message)

/-- Clean's constraints, plus Rust's every-row meaning of `rows` gates and of lookups no Clean
operation states (`CertifiedCircuit.Satisfied`). `Constraints` still reads Clean's environment,
not Rust's wrapped and blinded columns. -/
def Satisfied (candidate : Candidate) (env : Environment F) : Prop :=
  Chips.CertifiedCircuit.Satisfied candidate.source (operations candidate) candidate.k
    (place candidate) env

/-- Rust's every-row meaning that no Clean operation states: `rows` gates and unstated lookups. It
is owed for every honest witness and never assumed by soundness: these constraints cost and must
hold, but cannot carry the relation. -/
def RowsHold (candidate : Candidate) : Prop :=
  ∀ (env : ProverEnvironment F), env.usableRows = usableRows candidate →
    Spec.Bytes (Preimage.hintMessage env.hint) →
    Preimage.publicDigest env.toEnvironment = Spec.digest (Preimage.hintMessage env.hint) →
    ExtendsWitnesses (place candidate) env (operations candidate) 0 →
    Constraints (place candidate) env.toEnvironment (operations candidate) 0 →
    Chips.CertifiedCircuit.RowGatesHold candidate.source (operations candidate) candidate.k
        env.toEnvironment ∧
      Chips.CertifiedCircuit.RowLookupsHold candidate.source (operations candidate) candidate.k
        env.toEnvironment

/-- Whether a single-cell witness program is structured IR (`vk-export --witgen` and
`examples/prove.rs` execute every `.ir` program; only `.native` Lean closures are rejected). -/
def exportableProgram : WitgenIR F 1 → Bool
  | .ir _ _ => true
  | .native _ => false

/-- Whether every `assignAdvice` in a region body has an exportable witness program. -/
def exportableRegion (body : RegionOperations F) : Bool :=
  body.all fun
    | .assignAdvice _ _ prog => exportableProgram prog
    | _ => true

/-- Whether every `assignAdvice` in an operation stream has an exportable witness program. -/
def exportable (ops : Operations F) : Bool :=
  ops.all fun
    | .region _ body => exportableRegion body
    | _ => true

/-- Every witness assignment is a structured `.ir` program that `vk-export --witgen` exports and
`examples/prove.rs` executes (no `.native` Lean closures). -/
def Exportable (candidate : Candidate) : Prop :=
  exportable (operations candidate) = true

/-! ## Compositional exportability lemmas -/

@[simp] theorem exportableProgram_ir (steps : List (Witgen.StepOver F (AssignedCell F)))
    (out : Witgen.VExprOver F (AssignedCell F) 1) :
    exportableProgram (.ir steps out) = true := rfl

@[simp] theorem exportableProgram_ofFExpr (e : FExpr F) :
    exportableProgram (.ofFExpr e) = true := rfl

@[simp] theorem exportableRegion_nil : exportableRegion [] = true := rfl

@[simp] theorem exportableRegion_cons_assignAdvice (col : Column .advice) (row : ℕ)
    (prog : WitgenIR F 1) (rest : RegionOperations F) :
    exportableRegion (.assignAdvice col row prog :: rest) =
      (exportableProgram prog && exportableRegion rest) := rfl

@[simp] theorem exportableRegion_cons_assignFixed (col : Column .fixed) (row : ℕ) (v : F)
    (rest : RegionOperations F) :
    exportableRegion (.assignFixed col row v :: rest) = exportableRegion rest := rfl

@[simp] theorem exportableRegion_cons_enableGate (gate : Gate F) (row : ℕ)
    (rest : RegionOperations F) :
    exportableRegion (.enableGate gate row :: rest) = exportableRegion rest := rfl

@[simp] theorem exportableRegion_cons_enableLookup (arg : LookupArgument F)
    (enabled : List Selector) (row : ℕ) (rest : RegionOperations F) :
    exportableRegion (.enableLookup arg enabled row :: rest) = exportableRegion rest := rfl

@[simp] theorem exportableRegion_cons_constrainEqual (a b : Cell) (rest : RegionOperations F) :
    exportableRegion (.constrainEqual a b :: rest) = exportableRegion rest := rfl

@[simp] theorem exportableRegion_cons_constrainConstant (c : Cell) (v : F)
    (rest : RegionOperations F) :
    exportableRegion (.constrainConstant c v :: rest) = exportableRegion rest := rfl

@[simp] theorem exportableRegion_cons_constrainInstance (c : Cell) (col : Column .instance)
    (row : ℕ) (rest : RegionOperations F) :
    exportableRegion (.constrainInstance c col row :: rest) = exportableRegion rest := rfl

@[simp] theorem exportableRegion_append (xs ys : RegionOperations F) :
    exportableRegion (xs ++ ys) = (exportableRegion xs && exportableRegion ys) :=
  List.all_append

@[simp] theorem exportableRegion_pure {α : Type} (a : α) (self : RegionIndex) :
    exportableRegion ((pure a : RegionCircuit F α).operations self) = true := rfl

@[simp] theorem exportableRegion_bind {α β : Type} (x : RegionCircuit F α)
    (f : α → RegionCircuit F β) (self : RegionIndex) :
    exportableRegion ((x >>= f).operations self) =
      (exportableRegion (x.operations self) &&
        exportableRegion ((f (x.output self)).operations self)) :=
  exportableRegion_append _ _

@[simp] theorem exportableRegion_seqRight {α β : Type} (x : RegionCircuit F α)
    (y : RegionCircuit F β) (self : RegionIndex) :
    exportableRegion ((x *> y).operations self) =
      (exportableRegion (x.operations self) && exportableRegion (y.operations self)) :=
  exportableRegion_append _ _

@[simp] theorem exportableRegion_assignAdvice (col : Column .advice) (row : ℕ)
    (prog : WitgenIR F 1) (self : RegionIndex) :
    exportableRegion ((assignAdvice col row prog).operations self) = exportableProgram prog := by
  simp [assignAdvice, RegionCircuit.operations]

@[simp] theorem exportableRegion_assignFixed (col : Column .fixed) (row : ℕ) (v : F)
    (self : RegionIndex) :
    exportableRegion ((assignFixed col row v).operations self) = true := rfl

@[simp] theorem exportableRegion_copyAdvice (src : AssignedCell F) (col : Column .advice) (row : ℕ)
    (self : RegionIndex) :
    exportableRegion ((copyAdvice src col row).operations self) = true := rfl

@[simp] theorem exportableRegion_constrainEqual (a b : AssignedCell F) (self : RegionIndex) :
    exportableRegion ((constrainEqual a b).operations self) = true := rfl

@[simp] theorem exportableRegion_constrainConstant (a : AssignedCell F) (v : F)
    (self : RegionIndex) :
    exportableRegion ((constrainConstant a v).operations self) = true := rfl

@[simp] theorem exportableRegion_assignAdviceFromInstance (instCol : Column .instance)
    (instRow : ℕ) (col : Column .advice) (row : ℕ) (self : RegionIndex) :
    exportableRegion ((assignAdviceFromInstance instCol instRow col row).operations self) = true :=
  rfl

@[simp] theorem exportableRegion_assignAdviceFromConstant (col : Column .advice) (row : ℕ) (v : F)
    (self : RegionIndex) :
    exportableRegion ((assignAdviceFromConstant col row v).operations self) = true := rfl

@[simp] theorem exportableRegion_enableGate (gate : Gate F) (row : ℕ) (self : RegionIndex) :
    exportableRegion ((gate.enable row).operations self) = true := rfl

@[simp] theorem exportableRegion_enableLookup (arg : LookupArgument F)
    (aux : List Selector) (row : ℕ) (self : RegionIndex) :
    exportableRegion ((arg.enable aux row).operations self) = true := rfl

theorem exportableRegion_forIn_list {α β : Type} (xs : List α) (init : β)
    (step : α → β → RegionCircuit F (ForInStep β)) (self : RegionIndex)
    (hstep : ∀ x ∈ xs, ∀ acc, exportableRegion ((step x acc).operations self) = true) :
    exportableRegion ((forIn xs init step).operations self) = true := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, exportableRegion_bind,
      hstep x List.mem_cons_self init, Bool.true_and]
    cases (step x init).output self with
    | done b => rfl
    | yield b => exact ih b fun y hy => hstep y (List.mem_cons_of_mem _ hy)

theorem exportableRegion_forIn_array {α β : Type} (xs : Array α) (init : β)
    (step : α → β → RegionCircuit F (ForInStep β)) (self : RegionIndex)
    (hstep : ∀ x ∈ xs.toList, ∀ acc, exportableRegion ((step x acc).operations self) = true) :
    exportableRegion ((forIn xs init step).operations self) = true := by
  rw [← Array.forIn_toList]
  exact exportableRegion_forIn_list xs.toList init step self hstep

theorem exportableRegion_forIn_range {β : Type} (r : Std.Legacy.Range) (init : β)
    (step : ℕ → β → RegionCircuit F (ForInStep β)) (self : RegionIndex)
    (hstep : ∀ i, ∀ acc, exportableRegion ((step i acc).operations self) = true) :
    exportableRegion ((forIn r init step).operations self) = true := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact exportableRegion_forIn_list _ init step self fun i _ acc => hstep i acc

@[simp] theorem exportable_nil : exportable [] = true := rfl

@[simp] theorem exportable_cons_region (name : String) (body : RegionOperations F)
    (rest : Operations F) :
    exportable (.region name body :: rest) = (exportableRegion body && exportable rest) := rfl

@[simp] theorem exportable_cons_constrainInstance (c : Cell) (col : Column .instance)
    (row : ℕ) (rest : Operations F) :
    exportable (.constrainInstance c col row :: rest) = exportable rest := rfl

@[simp] theorem exportable_cons_loadTable (table : TableColumn) (values : List F)
    (rest : Operations F) :
    exportable (.loadTable table values :: rest) = exportable rest := rfl

@[simp] theorem exportable_append (xs ys : Operations F) :
    exportable (xs ++ ys) = (exportable xs && exportable ys) :=
  List.all_append

@[simp] theorem exportable_pure {α : Type} (a : α) (i : RegionIndex) :
    exportable ((pure a : Circuit F α).operations i) = true := rfl

@[simp] theorem exportable_bind {α β : Type} (x : Circuit F α) (f : α → Circuit F β)
    (i : RegionIndex) :
    exportable ((x >>= f).operations i) =
      (exportable (x.operations i) &&
        exportable ((f (x.output i)).operations (x.nextRegionIndex i))) :=
  exportable_append _ _

@[simp] theorem exportable_seqRight {α β : Type} (x : Circuit F α) (y : Circuit F β)
    (i : RegionIndex) :
    exportable ((x *> y).operations i) =
      (exportable (x.operations i) && exportable (y.operations (x.nextRegionIndex i))) :=
  exportable_append _ _

@[simp] theorem exportable_assignRegion {α : Type} (name : String) (body : RegionCircuit F α)
    (i : RegionIndex) :
    exportable ((assignRegion name body).operations i) = exportableRegion (body.operations i) := by
  simp [assignRegion, Circuit.operations, RegionCircuit.operations]

@[simp] theorem exportable_constrainInstance (cell : AssignedCell F) (col : Column .instance)
    (row : ℕ) (i : RegionIndex) :
    exportable ((constrainInstance cell col row).operations i) = true := rfl

@[simp] theorem exportable_loadTable (table : TableColumn) (values : List F) (i : RegionIndex) :
    exportable ((loadTable table values).operations i) = true := rfl

theorem exportable_forIn_list {α β : Type} (xs : List α) (init : β)
    (step : α → β → Circuit F (ForInStep β)) (i : RegionIndex)
    (hstep : ∀ x ∈ xs, ∀ acc j, exportable ((step x acc).operations j) = true) :
    exportable ((forIn xs init step).operations i) = true := by
  induction xs generalizing init i with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, exportable_bind,
      hstep x List.mem_cons_self init i, Bool.true_and]
    cases (step x init).output i with
    | done b => rfl
    | yield b =>
      exact ih b ((step x init).nextRegionIndex i) fun y hy =>
        hstep y (List.mem_cons_of_mem _ hy)

theorem exportable_forIn_array {α β : Type} (xs : Array α) (init : β)
    (step : α → β → Circuit F (ForInStep β)) (i : RegionIndex)
    (hstep : ∀ x ∈ xs.toList, ∀ acc j, exportable ((step x acc).operations j) = true) :
    exportable ((forIn xs init step).operations i) = true := by
  rw [← Array.forIn_toList]
  exact exportable_forIn_list xs.toList init step i hstep

theorem exportable_forIn_range {β : Type} (r : Std.Legacy.Range) (init : β)
    (step : ℕ → β → Circuit F (ForInStep β)) (i : RegionIndex)
    (hstep : ∀ k, ∀ acc j, exportable ((step k acc).operations j) = true) :
    exportable ((forIn r init step).operations i) = true := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact exportable_forIn_list _ init step i fun k _ acc j => hstep k acc j

@[simp] theorem exportable_stateT_pure {σ α : Type} (a : α) (s : σ) (i : RegionIndex) :
    exportable (((pure a : StateT σ (Circuit F) α).run s).operations i) = true := rfl

@[simp] theorem exportable_stateT_bind {σ α β : Type} (x : StateT σ (Circuit F) α)
    (f : α → StateT σ (Circuit F) β) (s : σ) (i : RegionIndex) :
    exportable (((x >>= f).run s).operations i) =
      (exportable ((x.run s).operations i) &&
        exportable (((f ((x.run s).output i).1).run ((x.run s).output i).2).operations
          ((x.run s).nextRegionIndex i))) := by
  change exportable (((x.run s) >>= fun p => (f p.1).run p.2).operations i) = _
  rw [exportable_bind]

@[simp] theorem exportable_stateT_get {σ : Type} (s : σ) (i : RegionIndex) :
    exportable (((get : StateT σ (Circuit F) σ).run s).operations i) = true := rfl

@[simp] theorem exportable_stateT_modify {σ : Type} (g : σ → σ) (s : σ) (i : RegionIndex) :
    exportable (((modify g : StateT σ (Circuit F) PUnit).run s).operations i) = true := rfl

@[simp] theorem exportable_stateT_lift {σ α : Type} (c : Circuit F α) (s : σ) (i : RegionIndex) :
    exportable (((liftM c : StateT σ (Circuit F) α).run s).operations i) =
      exportable (c.operations i) := by
  change exportable ((c >>= fun a => pure (a, s)).operations i) = _
  simp

theorem exportable_stateT_forIn_list {σ α β : Type} (xs : List α) (init : β)
    (step : α → β → StateT σ (Circuit F) (ForInStep β)) (s : σ) (i : RegionIndex)
    (hstep : ∀ x ∈ xs, ∀ acc s' j, exportable (((step x acc).run s').operations j) = true) :
    exportable (((forIn xs init step).run s).operations i) = true := by
  induction xs generalizing init s i with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, exportable_stateT_bind,
      hstep x List.mem_cons_self init s i, Bool.true_and]
    cases ((step x init).run s).output i with
    | mk res s' =>
      cases res with
      | done b => rfl
      | yield b =>
        exact ih b s' (((step x init).run s).nextRegionIndex i) fun y hy =>
          hstep y (List.mem_cons_of_mem _ hy)

theorem exportable_stateT_forIn_array {σ α β : Type} (xs : Array α) (init : β)
    (step : α → β → StateT σ (Circuit F) (ForInStep β)) (s : σ) (i : RegionIndex)
    (hstep : ∀ x ∈ xs.toList, ∀ acc s' j, exportable (((step x acc).run s').operations j) = true) :
    exportable (((forIn xs init step).run s).operations i) = true := by
  rw [← Array.forIn_toList]
  exact exportable_stateT_forIn_list xs.toList init step s i hstep

theorem exportable_stateT_forIn_range {σ β : Type} (r : Std.Legacy.Range) (init : β)
    (step : ℕ → β → StateT σ (Circuit F) (ForInStep β)) (s : σ) (i : RegionIndex)
    (hstep : ∀ k, ∀ acc s' j, exportable (((step k acc).run s').operations j) = true) :
    exportable (((forIn r init step).run s).operations i) = true := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact exportable_stateT_forIn_list _ init step s i fun k _ acc s' j => hstep k acc s' j

/-! ## Placement disjointness and fixed-column agreement -/

theorem place_eq_getD (candidate : Candidate) :
    place candidate = fun r => (starts candidate).getD r 0 := by
  funext r
  unfold place
  by_cases h : r < (starts candidate).length
  · rw [getElem!_pos _ r (by simpa using h), List.getElem_toArray, List.getD_eq_getElem _ _ h]
  · rw [getElem!_neg _ r (by simpa using h), List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
    rfl

section Disjointness
open FloorPlanner

private theorem le_foldl_max_cols (cols : Std.HashMap RegionColumn ℕ) (cs : List RegionColumn)
    (init : ℕ) :
    init ≤ cs.foldl (fun row c => max row (cols.getD c 0)) init ∧
      ∀ c ∈ cs, cols.getD c 0 ≤ cs.foldl (fun row c => max row (cols.getD c 0)) init := by
  induction cs generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have hrest := ih (max init (cols.getD x 0))
    refine ⟨(Nat.le_max_left _ _).trans hrest.1, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | htail
    · exact (Nat.le_max_right _ _).trans hrest.1
    · exact hrest.2 c htail

private theorem foldl_insert_ge (cs : List RegionColumn) (val : ℕ)
    (cols : Std.HashMap RegionColumn ℕ)
    (hge : ∀ c ∈ cs, cols.getD c 0 ≤ val) :
    (∀ x, cols.getD x 0 ≤ (cs.foldl (fun m c => m.insert c val) cols).getD x 0) ∧
      (∀ c ∈ cs, val ≤ (cs.foldl (fun m c => m.insert c val) cols).getD c 0) := by
  induction cs generalizing cols with
  | nil => exact ⟨fun _ => Nat.le_refl _, fun _ h => nomatch h⟩
  | cons a rest ih =>
    simp only [List.foldl_cons]
    have hstep : ∀ x, cols.getD x 0 ≤ (cols.insert a val).getD x 0 := by
      intro x
      rw [Std.HashMap.getD_insert]
      by_cases hax : (a == x) = true
      · simp only [hax, ↓reduceIte]
        have hEq : a = x := eq_of_beq hax
        subst hEq
        exact hge a List.mem_cons_self
      · simp only [hax, Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_refl _
    have hrestGe : ∀ c ∈ rest, (cols.insert a val).getD c 0 ≤ val := by
      intro c hc
      rw [Std.HashMap.getD_insert]
      by_cases hac : (a == c) = true
      · simp only [hac, ↓reduceIte]
        exact Nat.le_refl _
      · simp only [hac, Bool.false_eq_true, ↓reduceIte]
        exact hge c (List.mem_cons_of_mem _ hc)
    have hih := ih (cols.insert a val) hrestGe
    refine ⟨fun x => (hstep x).trans (hih.1 x), fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | htail
    · have ha : val ≤ (cols.insert c val).getD c 0 := by
        rw [Std.HashMap.getD_insert, beq_self_eq_true]
        exact Nat.le_refl _
      exact ha.trans (hih.1 c)
    · exact hih.2 c htail

/-- Invariant for sequential greedy column-high-water-mark planners (`SimpleFloorPlanner.starts` and
`SimpleFloorPlanner.plan`): every already-placed shape lies below `cols`'s watermark on all its
columns, and any two already-placed shapes sharing a column have disjoint row intervals. -/
private structure GreedyInv (cols : Std.HashMap RegionColumn ℕ) (starts : List ℕ)
    (placed : List RegionShape) : Prop where
  bounded : ∀ s ∈ placed, s.index < starts.length ∧
    ∀ c ∈ s.columns, starts.getD s.index 0 + s.rowCount ≤ cols.getD c 0
  disjoint : SharedColumnIntervalsDisjoint placed starts

private theorem greedyInv_step
    (updateCols : Std.HashMap RegionColumn ℕ → ℕ → RegionShape → RegionOperations F →
      Std.HashMap RegionColumn ℕ)
    (hmono : ∀ cols rstart shape body,
      (∀ c ∈ shape.columns, cols.getD c 0 ≤ rstart) →
      ∀ x, cols.getD x 0 ≤ (updateCols cols rstart shape body).getD x 0)
    (hcover : ∀ cols rstart shape body,
      (∀ c ∈ shape.columns, cols.getD c 0 ≤ rstart) →
      ∀ c ∈ shape.columns,
        rstart + shape.rowCount ≤ (updateCols cols rstart shape body).getD c 0)
    (regions : List (ℕ × RegionOperations F))
    (cols : Std.HashMap RegionColumn ℕ) (starts : List ℕ) (placed : List RegionShape)
    (hinv : GreedyInv cols starts placed)
    (hindices : regions.map Prod.fst = List.range' starts.length regions.length) :
    let res := regions.foldl (fun (st : Std.HashMap RegionColumn ℕ × List ℕ) reg =>
      let shape := measureRegion reg.1 reg.2
      let rstart := shape.columns.foldl (fun row c => max row (st.1.getD c 0)) 0
      (updateCols st.1 rstart shape reg.2, st.2 ++ [rstart])) (cols, starts)
    SharedColumnIntervalsDisjoint
      (placed ++ regions.map fun (idx, body) => measureRegion idx body) res.2 := by
  induction regions generalizing cols starts placed with
  | nil =>
    simpa only [List.foldl_nil, List.map_nil, List.append_nil] using hinv.disjoint
  | cons reg rest ih =>
    rcases reg with ⟨idx, body⟩
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hindices
    rcases hindices with ⟨rfl, hrestIdx⟩
    let shape := measureRegion starts.length body
    let rstart := shape.columns.foldl (fun row c => max row (cols.getD c 0)) 0
    have hrstart : ∀ c ∈ shape.columns, cols.getD c 0 ≤ rstart :=
      (le_foldl_max_cols cols shape.columns 0).2
    let cols' := updateCols cols rstart shape body
    let starts' := starts ++ [rstart]
    have hstarts_old : ∀ i < starts.length, starts'.getD i 0 = starts.getD i 0 := by
      intro i hi
      rw [List.getD_eq_getElem _ _ (by simp [starts']; omega),
        List.getElem_append_left hi, List.getD_eq_getElem _ _ hi]
    have hstarts_new : starts'.getD starts.length 0 = rstart := by
      rw [List.getD_eq_getElem _ _ (by simp [starts']), List.getElem_append_right (Nat.le_refl _)]
      simp
    have hinv' : GreedyInv cols' starts' (placed ++ [shape]) := by
      constructor
      · intro s hs
        rw [List.mem_append, List.mem_singleton] at hs
        rcases hs with hold | rfl
        · obtain ⟨hlt, hbd⟩ := hinv.bounded s hold
          refine ⟨by simp [starts']; omega, fun c hc => ?_⟩
          rw [hstarts_old s.index hlt]
          exact (hbd c hc).trans (hmono cols rstart shape body hrstart c)
        · refine ⟨by simp [starts', shape, measureRegion], fun c hc => ?_⟩
          have hidx : shape.index = starts.length := rfl
          rw [hidx, hstarts_new]
          exact hcover cols rstart shape body hrstart c hc
      · intro left right hleft hright hne c hlc hrc
        rw [List.mem_append, List.mem_singleton] at hleft hright
        rcases hleft with hl | rfl <;> rcases hright with hr | rfl
        · obtain ⟨hltL, _⟩ := hinv.bounded left hl
          obtain ⟨hltR, _⟩ := hinv.bounded right hr
          rw [hstarts_old left.index hltL, hstarts_old right.index hltR]
          exact hinv.disjoint hl hr hne hlc hrc
        · obtain ⟨hltL, hbdL⟩ := hinv.bounded left hl
          have hidx : shape.index = starts.length := rfl
          rw [hstarts_old left.index hltL, hidx, hstarts_new]
          exact Or.inl ((hbdL c hlc).trans (hrstart c hrc))
        · obtain ⟨hltR, hbdR⟩ := hinv.bounded right hr
          have hidx : shape.index = starts.length := rfl
          rw [hstarts_old right.index hltR, hidx, hstarts_new]
          exact Or.inr ((hbdR c hrc).trans (hrstart c hlc))
        · exact absurd rfl hne
    have hrestIdx' : rest.map Prod.fst = List.range' starts'.length rest.length := by
      simpa [starts'] using hrestIdx
    have hfinal := ih cols' starts' (placed ++ [shape]) hinv' hrestIdx'
    simpa only [List.foldl_cons, List.map_cons, List.append_assoc, List.singleton_append] using hfinal

private theorem simpleStarts_eq_foldl (ops : Operations F) :
    SimpleFloorPlanner.starts ops =
      ((indexedRegions ops 0).1.foldl (fun (st : Std.HashMap RegionColumn ℕ × List ℕ) reg =>
        let shape := measureRegion reg.1 reg.2
        let rstart := shape.columns.foldl (fun row c => max row (st.1.getD c 0)) 0
        let cols := shape.columns.foldl (fun m c => m.insert c (rstart + shape.rowCount)) st.1
        (cols, st.2 ++ [rstart])) (∅, [])).2 := by
  have hmax : ∀ (cs : List RegionColumn) (cols : Std.HashMap RegionColumn ℕ) (init : ℕ),
      (Id.run do
        let mut rstart := init
        for c in cs do rstart := max rstart (cols.getD c 0)
        return rstart) = cs.foldl (fun row c => max row (cols.getD c 0)) init := by
    intro cs cols init
    induction cs generalizing init with
    | nil => rfl
    | cons c rest ih =>
      simpa only [Id.run, List.forIn_cons, List.foldl_cons, bind, pure] using
        ih (max init (cols.getD c 0))
  have hins : ∀ (cs : List RegionColumn) (val : ℕ) (cols : Std.HashMap RegionColumn ℕ),
      (Id.run do
        let mut cols := cols
        for c in cs do cols := cols.insert c val
        return cols) = cs.foldl (fun m c => m.insert c val) cols := by
    intro cs val cols
    induction cs generalizing cols with
    | nil => rfl
    | cons c rest ih =>
      simpa only [Id.run, List.forIn_cons, List.foldl_cons, bind, pure] using
        ih (cols.insert c val)
  suffices ∀ (regs : List (ℕ × RegionOperations F)) (cols : Std.HashMap RegionColumn ℕ)
      (out : List ℕ),
      (Id.run do
        let mut cols := cols
        let mut out := out
        for (idx, body) in regs do
          let shape := measureRegion idx body
          let mut rstart := 0
          for c in shape.columns do rstart := max rstart (cols.getD c 0)
          out := out ++ [rstart]
          for c in shape.columns do cols := cols.insert c (rstart + shape.rowCount)
        return out) =
      (regs.foldl (fun (st : Std.HashMap RegionColumn ℕ × List ℕ) reg =>
        let shape := measureRegion reg.1 reg.2
        let rstart := shape.columns.foldl (fun row c => max row (st.1.getD c 0)) 0
        let cols := shape.columns.foldl (fun m c => m.insert c (rstart + shape.rowCount)) st.1
        (cols, st.2 ++ [rstart])) (cols, out)).2 from
    this (indexedRegions ops 0).1 ∅ []
  intro regs
  induction regs with
  | nil => intro _ _; rfl
  | cons reg rest ih =>
    intro cols out
    rcases reg with ⟨idx, body⟩
    simp only [Id.run, List.forIn_cons, List.foldl_cons, bind, pure]
    have h1 := hmax (measureRegion idx body).columns cols 0
    have h2 := hins (measureRegion idx body).columns
      ((measureRegion idx body).columns.foldl (fun row c => max row (cols.getD c 0)) 0 +
        (measureRegion idx body).rowCount) cols
    simp only [Id.run, bind, pure] at h1 h2
    rw [h1, h2]
    exact ih _ _

private theorem simpleStarts_disjoint (ops : Operations F) :
    SharedColumnIntervalsDisjoint (measureRegions ops) (SimpleFloorPlanner.starts ops) := by
  rw [simpleStarts_eq_foldl]
  have hinv0 : GreedyInv (∅ : Std.HashMap RegionColumn ℕ) [] [] :=
    { bounded := fun _ h => (List.not_mem_nil h).elim
      disjoint := fun _ _ h => (List.not_mem_nil h).elim }
  have hidx : (indexedRegions ops 0).1.map Prod.fst =
      List.range' ([] : List ℕ).length (indexedRegions ops 0).1.length := by
    rw [indexedRegions_indices_eq_range]
    have hlen : (indexedRegions ops 0).1.length = ops.regionCount := by
      simpa using congrArg List.length (indexedRegions_indices_eq_range ops 0)
    rw [hlen]
    rfl
  have hres := greedyInv_step
    (fun cols rstart shape _ =>
      shape.columns.foldl (fun m c => m.insert c (rstart + shape.rowCount)) cols)
    (fun cols rstart shape _ hle x =>
      (foldl_insert_ge shape.columns (rstart + shape.rowCount) cols
        (fun c hc => (hle c hc).trans (Nat.le_add_right _ _))).1 x)
    (fun cols rstart shape _ hle c hc =>
      (foldl_insert_ge shape.columns (rstart + shape.rowCount) cols
        (fun c hc => (hle c hc).trans (Nat.le_add_right _ _))).2 c hc)
    (indexedRegions ops 0).1 ∅ [] [] hinv0 hidx
  simpa only [List.nil_append, measureRegions] using hres

private theorem simplePlan_starts_eq_foldl (constant : ℕ) (ops : Operations F) :
    (SimpleFloorPlanner.plan constant ops).starts =
      ((indexedRegions ops 0).1.foldl (fun (st : Std.HashMap RegionColumn ℕ × List ℕ) reg =>
        let shape := measureRegion reg.1 reg.2
        let rstart := shape.columns.foldl (fun row c => max row (st.1.getD c 0)) 0
        let cols := shape.columns.foldl (fun m c => m.insert c (rstart + shape.rowCount)) st.1
        let key := RegionColumn.column .fixed constant
        let next := cols.getD key 0
        (cols.insert key (next + (regionConstantValues reg.2).length), st.2 ++ [rstart]))
        (∅, [])).2 := by
  suffices ∀ (regs : List (ℕ × RegionOperations F)) (plan : SimpleFloorPlanner.Plan F),
      (regs.foldl (SimpleFloorPlanner.planStep constant) plan).starts =
        (regs.foldl (fun (st : Std.HashMap RegionColumn ℕ × List ℕ) reg =>
          let shape := measureRegion reg.1 reg.2
          let rstart := shape.columns.foldl (fun row c => max row (st.1.getD c 0)) 0
          let cols := shape.columns.foldl (fun m c => m.insert c (rstart + shape.rowCount)) st.1
          let key := RegionColumn.column .fixed constant
          let next := cols.getD key 0
          (cols.insert key (next + (regionConstantValues reg.2).length), st.2 ++ [rstart]))
          (plan.columns, plan.starts)).2 from
    this (indexedRegions ops 0).1 {}
  intro regs
  induction regs with
  | nil => intro _; rfl
  | cons reg rest ih =>
    intro plan
    exact ih (SimpleFloorPlanner.planStep constant plan reg)

private theorem simplePlan_disjoint (constant : ℕ) (ops : Operations F) :
    SharedColumnIntervalsDisjoint (measureRegions ops)
      (SimpleFloorPlanner.plan constant ops).starts := by
  rw [simplePlan_starts_eq_foldl]
  have hinv0 : GreedyInv (∅ : Std.HashMap RegionColumn ℕ) [] [] :=
    { bounded := fun _ h => (List.not_mem_nil h).elim
      disjoint := fun _ _ h => (List.not_mem_nil h).elim }
  have hidx : (indexedRegions ops 0).1.map Prod.fst =
      List.range' ([] : List ℕ).length (indexedRegions ops 0).1.length := by
    rw [indexedRegions_indices_eq_range]
    have hlen : (indexedRegions ops 0).1.length = ops.regionCount := by
      simpa using congrArg List.length (indexedRegions_indices_eq_range ops 0)
    rw [hlen]
    rfl
  let key := RegionColumn.column .fixed constant
  have hbump : ∀ (m : Std.HashMap RegionColumn ℕ) (k : ℕ) (x : RegionColumn),
      m.getD x 0 ≤ (m.insert key (m.getD key 0 + k)).getD x 0 := by
    intro m k x
    rw [Std.HashMap.getD_insert]
    by_cases hkx : (key == x) = true
    · simp only [hkx, ↓reduceIte]
      have hEq : key = x := eq_of_beq hkx
      subst hEq
      exact Nat.le_add_right _ _
    · simp only [hkx, Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_refl _
  have hres := greedyInv_step
    (fun cols rstart shape body =>
      let cols₁ := shape.columns.foldl (fun m c => m.insert c (rstart + shape.rowCount)) cols
      cols₁.insert key (cols₁.getD key 0 + (regionConstantValues body).length))
    (fun cols rstart shape body hle x =>
      ((foldl_insert_ge shape.columns (rstart + shape.rowCount) cols
        (fun c hc => (hle c hc).trans (Nat.le_add_right _ _))).1 x).trans
        (hbump _ _ x))
    (fun cols rstart shape body hle c hc =>
      ((foldl_insert_ge shape.columns (rstart + shape.rowCount) cols
        (fun c hc => (hle c hc).trans (Nat.le_add_right _ _))).2 c hc).trans
        (hbump _ _ c))
    (indexedRegions ops 0).1 ∅ [] [] hinv0 hidx
  simpa only [List.nil_append, measureRegions] using hres

private theorem v1Starts_disjoint (ops : Operations F) :
    SharedColumnIntervalsDisjoint (measureRegions ops) (Chips.V1.starts ops) := by
  apply V1.slotIn_measureRegions_sharedColumnIntervalsDisjoint ops (Chips.V1.sortedShapes ops)
  exact (List.reverse_perm _).trans (List.mergeSort_perm _ _)

/-- Both Rust floor planners (Simple with or without a constants column, and Midnight's V1) place
regions sharing any column into disjoint row intervals. -/
theorem starts_sharedColumnIntervalsDisjoint (candidate : Candidate) :
    SharedColumnIntervalsDisjoint (measureRegions (operations candidate)) (starts candidate) := by
  unfold starts layoutPlanner
  cases candidate.planner with
  | simple =>
    cases candidate.source.constantColumn with
    | none => exact simpleStarts_disjoint (operations candidate)
    | some col => exact simplePlan_disjoint col (operations candidate)
  | v1 => exact v1Starts_disjoint (operations candidate)

end Disjointness

/-! ## Fixed-column initialization and uniqueness -/

section FixedAgreement

private theorem mem_regionAssignments_fixed
    (place : RegionIndex → ℕ) (self : RegionIndex) (body : RegionOperations F)
    {a : Assignment F} (ha : a ∈ body.assignments place self)
    (hfixed : a.destination.1.kind = .fixed) :
    ∃ (col : Column .fixed) (localRow : ℕ) (v : F),
      a.destination = (col.toAny, ((place self + localRow : ℕ) : ℤ)) ∧
      (∀ env : ProverEnvironment F, (a.program.eval ⟨place, env⟩)[0] = v) ∧
      .assignFixed col localRow v ∈ body := by
  induction body with
  | nil => simp [RegionOperations.assignments] at ha
  | cons op rest ih =>
    cases op with
    | assignAdvice _ _ _ =>
      rcases List.mem_cons.mp ha with rfl | htail
      · cases hfixed
      · obtain ⟨c, lr, val, hdest, hval, hmem⟩ := ih htail
        exact ⟨c, lr, val, hdest, hval, List.mem_cons_of_mem _ hmem⟩
    | assignFixed col localRow v =>
      rcases List.mem_cons.mp ha with rfl | htail
      · refine ⟨col, localRow, v, rfl, ?_, List.mem_cons_self⟩
        intro env
        simp [eval_ofFExpr_zero, Witgen.FExprOver.eval]
      · obtain ⟨c, lr, val, hdest, hval, hmem⟩ := ih htail
        exact ⟨c, lr, val, hdest, hval, List.mem_cons_of_mem _ hmem⟩
    | enableGate _ _ | enableLookup _ _ _ | constrainEqual _ _
    | constrainConstant _ _ | constrainInstance _ _ _ =>
      obtain ⟨c, lr, val, hdest, hval, hmem⟩ := ih ha
      exact ⟨c, lr, val, hdest, hval, List.mem_cons_of_mem _ hmem⟩

private theorem mem_operationsAssignments_fixed
    (place : RegionIndex → ℕ) (ops : Operations F) (i : RegionIndex)
    {a : Assignment F} (ha : a ∈ ops.assignments place i)
    (hfixed : a.destination.1.kind = .fixed) :
    ∃ (region : RegionIndex) (body : RegionOperations F) (col : Column .fixed)
      (localRow : ℕ) (v : F),
      (region, body) ∈ (indexedRegions ops i).1 ∧
      .assignFixed col localRow v ∈ body ∧
      a.destination = (col.toAny, ((place region + localRow : ℕ) : ℤ)) ∧
      (∀ env : ProverEnvironment F, (a.program.eval ⟨place, env⟩)[0] = v) := by
  induction ops generalizing i with
  | nil => simp [Operations.assignments] at ha
  | cons op rest ih =>
    cases op with
    | region _ body =>
      simp only [Operations.assignments, List.mem_append] at ha
      rcases ha with hbody | htail
      · obtain ⟨col, localRow, v, hdest, hval, hmem⟩ :=
          mem_regionAssignments_fixed place i body hbody hfixed
        exact ⟨i, body, col, localRow, v, List.mem_cons_self, hmem, hdest, hval⟩
      · obtain ⟨region, rbody, col, localRow, v, hreg, hmem, hdest, hval⟩ := ih (i + 1) htail
        exact ⟨region, rbody, col, localRow, v, List.mem_cons_of_mem _ hreg, hmem, hdest, hval⟩
    | constrainInstance _ _ _ | loadTable _ _ =>
      exact ih i ha

private theorem assignFixed_lt_rowCount
    (body : RegionOperations F) {col : Column .fixed} {row : ℕ} {v : F}
    (hmem : .assignFixed col row v ∈ body) :
    row < (FloorPlanner.regionSynthesisSummary body).rowCount := by
  induction body with
  | nil => cases hmem
  | cons op rest ih =>
    rcases List.mem_cons.mp hmem with rfl | htail
    · rw [FloorPlanner.regionSynthesisSummary_assignFixed_cons_rowCount]
      omega
    · rw [FloorPlanner.regionSynthesisSummary_cons_rowCount]
      exact Nat.lt_of_lt_of_le (ih htail) (Nat.le_max_right _ _)

/-- Under `FixedWritesLawful` and `SharedColumnIntervalsDisjoint`, any two `assignFixed` operations
in `ops` landing on the same physical cell `(col, absRow)` belong to the same region and assign the
same value. -/
private theorem assignFixed_unique
    (starts : List ℕ) (ops : Operations F)
    (hlawful : ops.FixedWritesLawful [])
    (hdisjoint : FloorPlanner.SharedColumnIntervalsDisjoint (FloorPlanner.measureRegions ops) starts)
    {r₁ r₂ : RegionIndex} {body₁ body₂ : RegionOperations F}
    {col : Column .fixed} {row₁ row₂ : ℕ} {v₁ v₂ : F}
    (hr₁ : (r₁, body₁) ∈ (indexedRegions ops 0).1)
    (hr₂ : (r₂, body₂) ∈ (indexedRegions ops 0).1)
    (hm₁ : .assignFixed col row₁ v₁ ∈ body₁)
    (hm₂ : .assignFixed col row₂ v₂ ∈ body₂)
    (hsame : starts.getD r₁ 0 + row₁ = starts.getD r₂ 0 + row₂) :
    v₁ = v₂ := by
  by_cases hreq : r₁ = r₂
  · subst hreq
    have hbodyEq : body₁ = body₂ :=
      congrArg Prod.snd (FloorPlanner.indexedRegions_eq_of_index_eq ops 0 hr₁ hr₂ rfl)
    subst hbodyEq
    have hrowEq : row₁ = row₂ := by omega
    subst hrowEq
    obtain ⟨name, hregMem⟩ := exists_region_mem_of_mem_indexedRegions ops 0 hr₁
    have hagree := List.forall_iff_forall_mem.mp hlawful.regionAssignmentsAgree (.region name body₁) hregMem
    exact hagree col row₁ v₁ v₂ hm₁ hm₂
  · exfalso
    have hshape₁ : FloorPlanner.measureRegion r₁ body₁ ∈ FloorPlanner.measureRegions ops :=
      List.mem_map.mpr ⟨(r₁, body₁), hr₁, rfl⟩
    have hshape₂ : FloorPlanner.measureRegion r₂ body₂ ∈ FloorPlanner.measureRegions ops :=
      List.mem_map.mpr ⟨(r₂, body₂), hr₂, rfl⟩
    have hc₁ : FloorPlanner.RegionColumn.column .fixed col.index ∈
        (FloorPlanner.measureRegion r₁ body₁).columns :=
      FloorPlanner.mem_regionSynthesisSummary_columns_of_mem body₁ _ hm₁ _
        (by simp [FloorPlanner.regionOperationShapeColumns])
    have hc₂ : FloorPlanner.RegionColumn.column .fixed col.index ∈
        (FloorPlanner.measureRegion r₂ body₂).columns :=
      FloorPlanner.mem_regionSynthesisSummary_columns_of_mem body₂ _ hm₂ _
        (by simp [FloorPlanner.regionOperationShapeColumns])
    have hlt₁ : row₁ < (FloorPlanner.measureRegion r₁ body₁).rowCount := assignFixed_lt_rowCount body₁ hm₁
    have hlt₂ : row₂ < (FloorPlanner.measureRegion r₂ body₂).rowCount := assignFixed_lt_rowCount body₂ hm₂
    have hsep := hdisjoint hshape₁ hshape₂ hreq hc₁ hc₂
    simp only [FloorPlanner.measureRegion, FloorPlanner.RowIntervalsDisjoint] at hsep
    simp only [FloorPlanner.measureRegion] at hlt₁ hlt₂
    omega

private theorem regionFixedValue_mem_findSome_some
    (place : RegionIndex → ℕ) (body : RegionOperations F) (self column row : ℕ) (v : F)
    (h : (body.findSome? fun
        | .assignFixed c r val => if c.index = column ∧ place self + r = row then some val else none
        | _ => none) = some v) :
    ∃ localRow, .assignFixed ⟨column⟩ localRow v ∈ body ∧ place self + localRow = row := by
  induction body with
  | nil => simp [List.findSome?] at h
  | cons op rest ih =>
    cases op with
    | assignFixed c r val =>
      simp only [List.findSome?] at h
      by_cases hcond : c.index = column ∧ place self + r = row
      · simp only [hcond, and_self, ↓reduceIte] at h
        injection h with hv
        subst hv
        cases c with | mk idx =>
        rcases hcond with ⟨rfl, hrow⟩
        exact ⟨r, List.mem_cons_self, hrow⟩
      · simp only [hcond, ↓reduceIte] at h
        obtain ⟨lr, hmem, hrow⟩ := ih h
        exact ⟨lr, List.mem_cons_of_mem _ hmem, hrow⟩
    | _ =>
      obtain ⟨lr, hmem, hrow⟩ := ih (by simpa [List.findSome?] using h)
      exact ⟨lr, List.mem_cons_of_mem _ hmem, hrow⟩

private theorem regionFixedValue_findSome_eq_some_of_mem
    (place : RegionIndex → ℕ) (body : RegionOperations F) (self : RegionIndex)
    (col : Column .fixed) (localRow : ℕ) (val : F)
    (hmem : .assignFixed col localRow val ∈ body) :
    ∃ v, (body.findSome? fun
        | .assignFixed c r v' =>
            if c.index = col.index ∧ place self + r = place self + localRow then some v' else none
        | _ => none) = some v := by
  induction body with
  | nil => cases hmem
  | cons op rest ih =>
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact ⟨val, by simp [List.findSome?]⟩
    · cases op with
      | assignFixed c r v' =>
        simp only [List.findSome?]
        by_cases hcond : c.index = col.index ∧ place self + r = place self + localRow
        · exact ⟨v', by simp [hcond]⟩
        · simp only [hcond, ↓reduceIte]
          exact ih htail
      | _ => simpa [List.findSome?] using ih htail

private theorem regionFixedValue_mem_of_exists
    (place : RegionIndex → ℕ) (ops : Operations F) (i : RegionIndex)
    (col : Column .fixed) (absRow : ℕ)
    (hex : ∃ region body localRow val,
      (region, body) ∈ (indexedRegions ops i).1 ∧
      .assignFixed col localRow val ∈ body ∧
      place region + localRow = absRow) :
    ∃ region body localRow,
      (region, body) ∈ (indexedRegions ops i).1 ∧
      .assignFixed col localRow (regionFixedValue place ops i col.index absRow) ∈ body ∧
      place region + localRow = absRow := by
  induction ops generalizing i with
  | nil =>
    obtain ⟨_, _, _, _, hreg, _, _⟩ := hex
    simp [indexedRegions] at hreg
  | cons op rest ih =>
    cases op with
    | region _ body =>
      simp only [regionFixedValue]
      cases hfind : body.findSome? (fun
          | .assignFixed c r v =>
              if c.index = col.index ∧ place i + r = absRow then some v else none
          | _ => none) with
      | some v =>
        obtain ⟨lr, hmem, hrow⟩ := regionFixedValue_mem_findSome_some place body i col.index absRow v hfind
        cases col with | mk idx =>
        exact ⟨i, body, lr, List.mem_cons_self, hmem, hrow⟩
      | none =>
        obtain ⟨region, rbody, localRow, val, hreg, hmem, hrow⟩ := hex
        simp only [indexedRegions, List.mem_cons] at hreg
        rcases hreg with hhead | htail
        · cases hhead
          rw [← hrow] at hfind
          obtain ⟨v, hv⟩ := regionFixedValue_findSome_eq_some_of_mem place body i col localRow val hmem
          rw [hfind] at hv
          cases hv
        · obtain ⟨r', b', lr', hreg', hmem', hrow'⟩ :=
            ih (i + 1) ⟨region, rbody, localRow, val, htail, hmem, hrow⟩
          exact ⟨r', b', lr', List.mem_cons_of_mem _ hreg', hmem', hrow'⟩
    | constrainInstance _ _ _ | loadTable _ _ =>
      exact ih i hex

private theorem tableValues_eq_nil_of_not_mem_loaded
    (ops : Operations F) (col : Column .fixed)
    (hnot : col ∉ ops.loadedTableColumns) :
    tableValues ops col.index = [] := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | loadTable table values =>
      rw [Operations.loadedTableColumns_loadTable_cons] at hnot
      by_cases hempty : values = []
      · simp [tableValues, hempty]
        exact ih (by simpa [hempty] using hnot)
      · simp only [hempty, ↓reduceIte, List.singleton_append, List.mem_cons, not_or] at hnot
        have hne : table.inner.index ≠ col.index := by
          intro heq
          apply hnot.1
          rcases table with ⟨⟨tidx⟩⟩
          rcases col with ⟨cidx⟩
          cases heq
          rfl
        simp only [tableValues, hne, false_and, ↓reduceIte]
        exact ih hnot.2
    | region _ _ | constrainInstance _ _ _ =>
      exact ih hnot

private theorem tableValues_eq_of_mem_nodup
    (ops : Operations F) (table : TableColumn) (values : List F)
    (hnodup : ops.loadedTableColumns.Nodup)
    (hmem : .loadTable table values ∈ ops) (hne : values ≠ []) :
    tableValues ops table.inner.index = values := by
  induction ops with
  | nil => cases hmem
  | cons op rest ih =>
    cases op with
    | loadTable t vs =>
      rw [Operations.loadedTableColumns_loadTable_cons] at hnodup
      rcases List.mem_cons.mp hmem with hhead | htail
      · injection hhead with ht hvs
        subst ht; subst hvs
        simp [tableValues, hne]
      · by_cases hv : vs = []
        · simp only [tableValues, hv, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
          exact ih (by simpa [hv] using hnodup) htail
        · simp only [hv, ↓reduceIte, List.singleton_append, List.nodup_cons] at hnodup
          have hcolNe : t.inner.index ≠ table.inner.index := by
            intro heq
            apply hnodup.1
            have hsame : t.inner = table.inner := by
              rcases t with ⟨⟨tidx⟩⟩
              rcases table with ⟨⟨tabidx⟩⟩
              cases heq
              rfl
            rw [hsame]
            exact List.mem_filterMap.mpr ⟨.loadTable table values, htail, by simp [hne]⟩
          simp only [tableValues, hcolNe, false_and, ↓reduceIte]
          exact ih hnodup.2 htail
    | region _ _ | constrainInstance _ _ _ =>
      rcases List.mem_cons.mp hmem with hhead | htail
      · cases hhead
      · exact ih hnodup htail

/-- Under `FixedWritesLawful`, repeated `assignFixed` assignments to the same physical cell compute
the same value. -/
theorem fixed_assignments_agree (candidate : Candidate)
    (hlawful : (operations candidate).FixedWritesLawful []) :
    ∀ a ∈ assignments candidate, ∀ b ∈ assignments candidate,
      a.destination = b.destination → a.destination.1.kind = .fixed →
      ∀ env : ProverEnvironment F,
        (a.program.eval ⟨place candidate, env⟩)[0] =
          (b.program.eval ⟨place candidate, env⟩)[0] := by
  intro a ha b hb hdest hkind env
  have hkindB : b.destination.1.kind = .fixed := hdest ▸ hkind
  obtain ⟨r₁, body₁, col₁, row₁, v₁, hr₁, hm₁, hdest₁, hval₁⟩ :=
    mem_operationsAssignments_fixed (place candidate) (operations candidate) 0 ha hkind
  obtain ⟨r₂, body₂, col₂, row₂, v₂, hr₂, hm₂, hdest₂, hval₂⟩ :=
    mem_operationsAssignments_fixed (place candidate) (operations candidate) 0 hb hkindB
  rw [hdest₁, hdest₂, Prod.mk.injEq] at hdest
  have hcolEq : col₁ = col₂ := by
    cases col₁; cases col₂; simpa [Column.toAny] using hdest.1
  subst hcolEq
  have hrowEq : place candidate r₁ + row₁ = place candidate r₂ + row₂ := Int.ofNat.inj hdest.2
  rw [place_eq_getD] at hrowEq
  rw [hval₁ env, hval₂ env]
  exact assignFixed_unique (starts candidate) (operations candidate) hlawful
    (starts_sharedColumnIntervalsDisjoint candidate) hr₁ hr₂ hm₁ hm₂ hrowEq

/-- Under `FixedWritesLawful`, every `assignFixed` in `operations candidate` agrees with the
pre-loaded fixed column in `Rust.initialWith`. -/
theorem initialWith_fixed_agree (candidate : Candidate) (digest : Vector Nat 32)
    (hint : ProverHint F)
    (hlawful : (operations candidate).FixedWritesLawful []) :
    ∀ a ∈ assignments candidate, Determined.nonAdvice a.destination →
      ∀ env : ProverEnvironment F, AgreesOn Determined.nonAdvice (initialWith candidate digest hint) env →
        (a.program.eval ⟨place candidate, env⟩)[0] =
          (initialWith candidate digest hint).read a.destination := by
  intro a ha hnonAdv env _
  have hnotInst := (operations candidate).assignments_not_instance (place candidate) 0 a ha
  have hkind : a.destination.1.kind = .fixed := by
    cases hk : a.destination.1.kind
    · exact absurd hk hnonAdv
    · rfl
    · exact absurd hk hnotInst
  obtain ⟨r₁, body₁, col₁, row₁, v₁, hr₁, hm₁, hdest₁, hval₁⟩ :=
    mem_operationsAssignments_fixed (place candidate) (operations candidate) 0 ha hkind
  rw [hval₁ env, hdest₁]
  have hcolRegion : col₁ ∈ (operations candidate).regionFixedColumns := by
    obtain ⟨name, hregMem⟩ := exists_region_mem_of_mem_indexedRegions (operations candidate) 0 hr₁
    exact List.mem_flatMap.mpr ⟨.region name body₁, hregMem,
      List.mem_filterMap.mpr ⟨.assignFixed col₁ row₁ v₁, hm₁, rfl⟩⟩
  have hnotTable : col₁ ∉ (operations candidate).loadedTableColumns :=
    fun ht => List.disjoint_left.mp hlawful.loadedTableColumns_disjoint_regionFixedColumns ht hcolRegion
  have htv : tableValues (operations candidate) col₁.index = [] :=
    tableValues_eq_nil_of_not_mem_loaded (operations candidate) col₁ hnotTable
  simp only [ProverEnvironment.read, initialWith, Column.toAny, htv, List.isEmpty_nil, ↓reduceIte,
    Int.not_lt.mpr (Int.natCast_nonneg _), Int.toNat_natCast]
  obtain ⟨r₂, body₂, row₂, hr₂, hm₂, hrow₂⟩ := regionFixedValue_mem_of_exists
    (place candidate) (operations candidate) 0 col₁ (place candidate r₁ + row₁)
    ⟨r₁, body₁, row₁, v₁, hr₁, hm₁, rfl⟩
  have hrowEq : (starts candidate).getD r₁ 0 + row₁ = (starts candidate).getD r₂ 0 + row₂ := by
    rw [place_eq_getD] at hrow₂
    exact hrow₂.symm
  exact assignFixed_unique (starts candidate) (operations candidate) hlawful
    (starts_sharedColumnIntervalsDisjoint candidate) hr₁ hr₂ hm₁ hm₂ hrowEq

/-- Under `FixedWritesLawful`, every `loadTable` in `operations candidate` is already satisfied by
`Rust.initialWith`. -/
theorem initialWith_tablesLoaded (candidate : Candidate) (digest : Vector Nat 32)
    (hint : ProverHint F)
    (hlawful : (operations candidate).FixedWritesLawful []) :
    (operations candidate).TablesLoaded (initialWith candidate digest hint).toEnvironment := by
  suffices ∀ (ops : Operations F),
      (∀ t vs, .loadTable t vs ∈ ops → .loadTable t vs ∈ operations candidate) →
      ops.TablesLoaded (initialWith candidate digest hint).toEnvironment from
    this (operations candidate) (fun _ _ h => h)
  intro ops hsub
  induction ops with
  | nil => trivial
  | cons op rest ih =>
    cases op with
    | region _ _ | constrainInstance _ _ _ =>
      exact ih fun t vs hm => hsub t vs (List.mem_cons_of_mem _ hm)
    | loadTable table values =>
      refine ⟨?_, ih fun t vs hm => hsub t vs (List.mem_cons_of_mem _ hm)⟩
      by_cases hempty : values = []
      · subst hempty
        exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun hne => absurd rfl hne⟩
      · have htv := tableValues_eq_of_mem_nodup (operations candidate) table values
          hlawful.loadedTableColumns_nodup (hsub table values List.mem_cons_self) hempty
        constructor
        · intro r hr
          simp [Environment.fixed, initialWith, Column.toAny, htv, hempty, hr,
            Int.not_lt.mpr (Int.natCast_nonneg r)]
        · intro _ r hge _
          have hnotlt : ¬ r < values.length := Nat.not_lt.mpr hge
          simp [Environment.fixed, initialWith, Column.toAny, htv, hempty, hnotlt,
            Int.not_lt.mpr (Int.natCast_nonneg r)]

theorem initial_fixed_agree (candidate : Candidate) (message : Message)
    (hlawful : (operations candidate).FixedWritesLawful []) :
    ∀ a ∈ assignments candidate, Determined.nonAdvice a.destination →
      ∀ env : ProverEnvironment F, AgreesOn Determined.nonAdvice (initial candidate message) env →
        (a.program.eval ⟨place candidate, env⟩)[0] =
          (initial candidate message).read a.destination :=
  initialWith_fixed_agree candidate _ _ hlawful

theorem initial_tablesLoaded (candidate : Candidate) (message : Message)
    (hlawful : (operations candidate).FixedWritesLawful []) :
    (operations candidate).TablesLoaded (initial candidate message).toEnvironment :=
  initialWith_tablesLoaded candidate _ _ hlawful

end FixedAgreement

end Challenge.MidnightSHA256Pareto.Rust
