import Midnight.SHA256.Semantics.Formal
import Midnight.SHA256.WitnessInitialTables
import Clean.Halo2.WitnessExecution
import Midnight.Chips.CertifiedCircuit

/-! What Rust's keygen and prover make of a candidate: its source configuration, placement,
initial environment, generated witness and every-row meaning. The relation, extractor and public
digest coordinates are fixed in the instance `Interface`; source configuration, tables, selectors,
layout and Rust's floor planner (Simple or V1) may change. -/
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

def initial (candidate : Candidate) (message : Message) : ProverEnvironment F where
  get column row := match column.kind with
    | .advice => 0
    | .fixed =>
      if row < 0 then 0 else
        let values := tableValues (operations candidate) column.index
        if row.toNat < values.length then values[row.toNat]! else values[0]!
    | .instance => if column.index = 1 ∧ 0 ≤ row ∧ row.toNat < 32 then
        ((Spec.digest message).toArray[row.toNat]! : F) else 0
  usableRows := usableRows candidate
  hint := WitnessInitial.hintFor message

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

def generated (candidate : Candidate) (message : Message) : ProverEnvironment F :=
  Execute.run (place candidate) (assignments candidate) (initial candidate message)

/-- Clean's constraints, plus Rust's every-row meaning of `rows` gates and of lookups no Clean
operation states (`CertifiedCircuit.Satisfied`). `Constraints` still reads Clean's environment,
not Rust's wrapped and blinded columns. -/
def Satisfied (candidate : Candidate) (env : Environment F) : Prop :=
  Chips.CertifiedCircuit.Satisfied candidate.source (operations candidate) candidate.k
    (place candidate) env

/-- Constructive completeness executes the submitted witness IR from a fixed, zero-advice initial
environment, with no contestant-selected witness oracle. The execution must extend the operations'
witnesses; `Configured.Checked.generated` derives the rest from completeness and `RowsHold`. A
structure, so that elaborating a proof of it never unfolds `ExtendsWitnesses` over the operations. -/
structure Generates (candidate : Candidate) : Prop where
  witnesses : ∀ (message : Message), Spec.Bytes message →
    ExtendsWitnesses (place candidate) (generated candidate message) (operations candidate) 0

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

/-- Witness assignments read only cells written before them, so `generated` is Rust's witness. -/
def Ordered (candidate : Candidate) : Prop :=
  Fast.ordered (place candidate) ∅ (assignments candidate) = true

end Challenge.MidnightSHA256Pareto.Rust
