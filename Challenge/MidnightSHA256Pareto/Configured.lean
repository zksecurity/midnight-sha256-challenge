import Challenge.Instances.MidnightSHA256Pareto.Interface
import Challenge.MidnightSHA256Pareto.Admitted
import Midnight.Backend.Compile
import Clean.Halo2.WitnessExecution

/-! A candidate is a Clean configure/synthesize pair plus Rust's `k` and floor planner. Its
synthesis returns the digest cells; the contract publishes them on instance column 1 (`publish`), so
the Rust circuit is the candidate's synthesis followed by the fixed public copies. `Checked` is the
contract: Clean's own soundness and completeness with every challenge parameter fixed, plus Rust's
obligations on the published circuit, none of which soundness assumes. `Checked.sound`,
`Checked.complete` and `Checked.generated` are what they give the verifier and the prover. The
contract checks no key; vk-export derives it outside. -/
namespace Challenge.MidnightSHA256Pareto.Configured
open Halo2 Midnight Midnight.SHA256 Midnight.SHA256.Semantics
open Challenge.Instances.MidnightSHA256Pareto

/-! ## Publishing the digest -/

def isLoad : Operation F → Bool
  | .loadTable _ _ => true
  | _ => false

/-- `main`, then `Preimage.expose` of its output, midnight-zk's loop of `constrain_instance` onto
instance column 1, with `main`'s table loads moved after it, where the native preimage circuit
loads its tables. A load takes no region index and reads no cell, so the move changes no
constraint, and the native circuit compiles to its own operations. -/
def publish (main : Circuit F (Var Interface.Output F)) : Circuit F Unit := fun i =>
  let ops := main.operations i
  ((), ops.filter (!isLoad ·) ++
      ((Preimage.expose (main.output i).toArray).operations (main.nextRegionIndex i) ++
        ops.filter isLoad),
    main.nextRegionIndex i)

/-- The digest cells, as the vector they are. -/
abbrev cells (digest : Var Interface.Output F) : Vector (AssignedCell F) 32 := digest

/-- The digest values, as the vector they are. -/
abbrev values (digest : Value Interface.Output F) : Vector F 32 := digest

section Publish
variable (place : RegionIndex → ℕ)

private theorem isLoad_region (name : String) (body : RegionOperations F) :
    isLoad (.region name body) = false := rfl
private theorem isLoad_instance (cell : Cell) (column : Column .instance) (row : ℕ) :
    isLoad (.constrainInstance cell column row : Operation F) = false := rfl
private theorem isLoad_load (table : TableColumn) (values : List F) :
    isLoad (.loadTable table values) = true := rfl

private theorem regionCount_kept (ops : Operations F) :
    Operations.regionCount (ops.filter (!isLoad ·)) = Operations.regionCount ops := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    cases op <;> simp only [List.filter_cons, isLoad_region, isLoad_instance, isLoad_load,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Operations.regionCount, ih]

private theorem constraints_loads (env : Environment F) (ops : Operations F) (i j : RegionIndex) :
    Constraints place env (ops.filter isLoad) i ↔
      Constraints place env (ops.filter isLoad) j := by
  induction ops with
  | nil => exact Iff.rfl
  | cons op rest ih =>
    cases op <;> simp only [List.filter_cons, isLoad_region, isLoad_instance, isLoad_load,
      Bool.false_eq_true, ↓reduceIte, Constraints, ih]

private theorem constraints_split (env : Environment F) (ops : Operations F) (i : RegionIndex) :
    Constraints place env ops i ↔
      Constraints place env (ops.filter (!isLoad ·)) i ∧
        Constraints place env (ops.filter isLoad) i := by
  induction ops generalizing i with
  | nil => simp only [List.filter_nil, Constraints, and_self]
  | cons op rest ih =>
    cases op <;> simp only [List.filter_cons, isLoad_region, isLoad_instance, isLoad_load,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Constraints, ih,
      constraints_loads place env rest (i + 1) i]
    all_goals tauto

private theorem witnesses_loads (env : ProverEnvironment F) (ops : Operations F)
    (i j : RegionIndex) :
    ExtendsWitnesses place env (ops.filter isLoad) i ↔
      ExtendsWitnesses place env (ops.filter isLoad) j := by
  induction ops with
  | nil => exact Iff.rfl
  | cons op rest ih =>
    cases op <;> simp only [List.filter_cons, isLoad_region, isLoad_instance, isLoad_load,
      Bool.false_eq_true, ↓reduceIte, ExtendsWitnesses, ih]

private theorem witnesses_split (env : ProverEnvironment F) (ops : Operations F)
    (i : RegionIndex) :
    ExtendsWitnesses place env ops i ↔
      ExtendsWitnesses place env (ops.filter (!isLoad ·)) i ∧
        ExtendsWitnesses place env (ops.filter isLoad) i := by
  induction ops generalizing i with
  | nil => simp only [List.filter_nil, ExtendsWitnesses, and_self]
  | cons op rest ih =>
    cases op <;> simp only [List.filter_cons, isLoad_region, isLoad_instance, isLoad_load,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, ExtendsWitnesses, ih,
      witnesses_loads place env rest (i + 1) i]
    all_goals tauto

/-- The copies are the same from every region index. -/
private theorem expose_at (outputs : Array (AssignedCell F)) (self other : RegionIndex) :
    (Preimage.expose outputs).operations self = (Preimage.expose outputs).operations other := by
  rw [Preimage.expose_operations, Preimage.expose_operations]

/-- `publish main`'s constraints are `main`'s plus the copies of its output to instance column 1. -/
theorem publish_constraints (main : Circuit F (Var Interface.Output F)) (env : Environment F)
    (i : RegionIndex) :
    Constraints place env ((publish main).operations i) i ↔
      Constraints place env (main.operations i) i ∧
        ∀ (j : Nat) (h : j < 32),
          (cells (main.output i))[j].eval place env = env.inst ⟨1⟩ j := by
  change Constraints place env (_ ++ (_ ++ _)) i ↔ _
  rw [constraints_append, constraints_append, Preimage.expose_count, Nat.add_zero,
    expose_at _ (main.nextRegionIndex i) (i + Operations.regionCount (List.filter (!isLoad ·)
      (main.operations i))),
    constraints_loads place env _ _ i, constraints_split place env (main.operations i) i]
  have copies : Constraints place env
      ((Preimage.expose (cells (main.output i)).toArray).operations
        (i + Operations.regionCount (List.filter (!isLoad ·) (main.operations i))))
      (i + Operations.regionCount (List.filter (!isLoad ·) (main.operations i))) ↔
      ∀ (j : Nat) (h : j < 32),
        (cells (main.output i))[j].eval place env = env.inst ⟨1⟩ j := by
    rw [Preimage.expose_constraints (cells (main.output i)).toArray ⟨place, env⟩,
      Vector.size_toArray]
    refine forall_congr' fun j => forall_congr' fun h => ?_
    rw [getElem!_pos (cells (main.output i)).toArray j (by simpa using h), Vector.getElem_toArray]
  rw [copies]
  tauto

/-- The public copies carry no witness. -/
theorem publish_witnesses (main : Circuit F (Var Interface.Output F)) (env : ProverEnvironment F)
    (i : RegionIndex) :
    ExtendsWitnesses place env ((publish main).operations i) i ↔
      ExtendsWitnesses place env (main.operations i) i := by
  change ExtendsWitnesses place env (_ ++ (_ ++ _)) i ↔ _
  rw [extendsWitnesses_append, extendsWitnesses_append, Preimage.expose_count, Nat.add_zero,
    witnesses_loads place env _ _ i, witnesses_split place env (main.operations i) i]
  have copies := Preimage.expose_witnesses (main.output i).toArray ⟨place, env⟩
    (i + Operations.regionCount (List.filter (!isLoad ·) (main.operations i)))
  rw [expose_at _ _ (main.nextRegionIndex i)] at copies
  exact ⟨fun ⟨kept, _, loads⟩ => ⟨kept, loads⟩,
    fun ⟨kept, loads⟩ => ⟨kept, copies, loads⟩⟩

end Publish

/-! ## Candidates -/

structure Candidate where
  Config : Type
  configure : Unit → Configure F Config
  synthesize : Config → Var Interface.Input F → Circuit F (Var Interface.Output F)
  k : Nat
  planner : Rust.Planner := .simple

/-- Rust configures an empty constraint system and synthesizes with the config that returns. -/
def Candidate.config (c : Candidate) : c.Config := ((c.configure ()).run {}).1

/-- Rust discards the config value; the key depends only on what the program registers. -/
def Candidate.program (c : Candidate) : Configure F Unit :=
  ⟨fun counts => ((), ((c.configure ()).plan counts).2)⟩

/-- What Rust synthesizes: the candidate's synthesis at `config`, published. -/
def Candidate.circuit (c : Candidate) : Circuit F Unit := publish (c.synthesize c.config ())

/-- The Rust circuit: the backend's compilation of the program, synthesized as `circuit`. `rows`
gates and supported `lookup_any` batches compile from their entries; what the backend cannot
replay compiles to an error, which `admission` rejects. -/
def Candidate.compiled (c : Candidate) : Rust.Candidate where
  source := Backend.compile c.program
  k := c.k
  circuit := c.circuit
  planner := c.planner

/-- Lets tools written for Rust candidates, such as vk-export, read these. -/
instance : Coe Candidate Rust.Candidate := ⟨Candidate.compiled⟩

/-- `elaborated` is a parameter, not a field: Clean's statements need it, and keeping it out of
`Candidate` keeps the candidate computable for vk-export. Clean quantifies over every region and
placement; the config is fixed to Rust's. -/
structure Checked (c : Candidate)
    (elaborated : ElaboratedCircuit F Unit c.Config Interface.Input Interface.Output
      c.configure c.synthesize)
    (claim : RowResources.Vector) : Prop where
  soundness : FormalCircuit.Soundness (elaborated := elaborated) c.configure c.synthesize c.config
    Interface.extract (Interface.EnvAssumptions (Rust.usableRows c.compiled))
    Interface.Assumptions Interface.Spec
  completeness : FormalCircuit.Completeness (elaborated := elaborated) c.configure c.synthesize
    c.config Interface.extract (Interface.EnvAssumptions (Rust.usableRows c.compiled))
    Interface.Assumptions Interface.ProverAssumptions Interface.ProverSpec
  mainCost : RowResources.measure c.compiled = claim
  admitted : Admitted c.compiled
  rowsHold : Rust.RowsHold c.compiled
  generates : Rust.Generates c.compiled
  dependencies : Rust.Ordered c.compiled

/-! ## What `Checked` gives -/

theorem eval_digest (env : Placed Environment F) (digest : Var Interface.Output F)
    (j : Nat) (h : j < 32) :
    (values (eval env digest))[j] = (cells digest)[j].eval env.place env.env :=
  ProvableType.Halo2.getElem_eval_fields_cells env digest j h

/-- Instance column 1 holds the output exactly when the copies hold. -/
private theorem public_iff (env : Placed Environment F) (digest : Var Interface.Output F)
    (message : SHA256.Spec.Message)
    (spec : SHA256.Spec.digest message = (values (eval env digest)).map ZMod.val) :
    Preimage.publicDigest env.env = SHA256.Spec.digest message ↔
      ∀ (j : Nat) (h : j < 32),
        (cells digest)[j].eval env.place env.env = env.env.inst ⟨1⟩ j := by
  have value (j : Nat) (h : j < 32) :
      (SHA256.Spec.digest message)[j] = ((cells digest)[j].eval env.place env.env).val := by
    rw [spec, Vector.getElem_map, eval_digest env digest j h]
  have published (j : Nat) (h : j < 32) :
      (Preimage.publicDigest env.env)[j] = (env.env.inst ⟨1⟩ j).val := by
    simp only [Preimage.publicDigest, Vector.getElem_ofFn]
  constructor
  · intro same j h
    have at_j := (published j h).symm.trans ((congrArg (·[j]) same).trans (value j h))
    exact (ZMod.val_injective _ at_j).symm
  · intro copies
    apply Vector.ext
    intro j h
    rw [published j h, value j h, copies j h]

/-- For the verifier: Rust's circuit at its placement holds only if instance column 1 carries the
SHA-256 of the byte message the fixed extractor reads from the circuit's own cells. -/
theorem Checked.sound {c : Candidate} {e} {claim : RowResources.Vector} (h : Checked c e claim)
    (env : Environment F) (rows : env.usableRows = Rust.usableRows c.compiled)
    (constraints : Constraints (Rust.place c.compiled) env (Rust.operations c.compiled) 0) :
    Preimage.assertionSpec (Preimage.extractWitness 0 ⟨Rust.place c.compiled, env⟩) := by
  obtain ⟨own, copies⟩ :=
    (publish_constraints (Rust.place c.compiled) (c.synthesize c.config ()) env 0).mp constraints
  have spec := h.soundness 0 ⟨Rust.place c.compiled, env⟩ () rows trivial own
  rw [e.output_eq] at spec
  obtain ⟨bytes, value⟩ := spec
  show SHA256.Spec.Bytes _ ∧ Preimage.publicDigest env = SHA256.Spec.digest _
  exact ⟨bytes, (public_iff ⟨Rust.place c.compiled, env⟩ _ _ value).mpr copies⟩

/-- For the honest prover: from a byte message whose digest is on instance column 1, its witness
satisfies Clean's constraints of Rust's circuit, and the extractor reads its message back. -/
theorem Checked.complete {c : Candidate} {e} {claim : RowResources.Vector}
    (h : Checked c e claim) (env : ProverEnvironment F)
    (rows : env.usableRows = Rust.usableRows c.compiled)
    (bytes : SHA256.Spec.Bytes (Preimage.hintMessage env.hint))
    (digest : Preimage.publicDigest env.toEnvironment =
      SHA256.Spec.digest (Preimage.hintMessage env.hint))
    (witnesses : ExtendsWitnesses (Rust.place c.compiled) env (Rust.operations c.compiled) 0) :
    Constraints (Rust.place c.compiled) env.toEnvironment (Rust.operations c.compiled) 0 ∧
      Preimage.extractedMessage 0 ⟨Rust.place c.compiled, env.toEnvironment⟩ =
        Preimage.hintMessage env.hint ∧
      Preimage.assertionSpec
        (Preimage.extractWitness 0 ⟨Rust.place c.compiled, env.toEnvironment⟩) := by
  have own := (publish_witnesses (Rust.place c.compiled) (c.synthesize c.config ()) env 0).mp
    witnesses
  obtain ⟨constraints, extracted⟩ :=
    h.completeness 0 ⟨Rust.place c.compiled, env⟩ () own rows trivial bytes
  have extracted' : Preimage.extractedMessage 0 ⟨Rust.place c.compiled, env.toEnvironment⟩ =
      Preimage.hintMessage env.hint := extracted
  have constraints' : Constraints (Rust.place c.compiled) env.toEnvironment
      ((c.synthesize c.config ()).operations 0) 0 := constraints
  have spec := h.soundness 0 ⟨Rust.place c.compiled, env.toEnvironment⟩ () rows trivial
    constraints'
  rw [e.output_eq] at spec
  obtain ⟨_, value⟩ := spec
  have copies := (public_iff ⟨Rust.place c.compiled, env.toEnvironment⟩ _ _ value).mp (by
    rw [show Interface.extract () 0 ⟨Rust.place c.compiled, env.toEnvironment⟩ =
      Preimage.hintMessage env.hint from extracted']
    exact digest)
  refine ⟨(publish_constraints (Rust.place c.compiled) (c.synthesize c.config ())
    env.toEnvironment 0).mpr ⟨constraints', copies⟩, extracted', ?_⟩
  show SHA256.Spec.Bytes (Preimage.extractedMessage 0 _) ∧
    Preimage.publicDigest env.toEnvironment = SHA256.Spec.digest (Preimage.extractedMessage 0 _)
  rw [extracted']
  exact ⟨bytes, digest⟩

/-- For the honest prover's tooling: from a byte message, the generated witness extends the
operations', satisfies Rust's circuit with its every-row meaning, reads the message back and
publishes its digest. -/
theorem Checked.generated {c : Candidate} {e} {claim : RowResources.Vector}
    (h : Checked c e claim) (message : SHA256.Spec.Message) (bytes : SHA256.Spec.Bytes message) :
    let env := Rust.generated c.compiled message
    ExtendsWitnesses (Rust.place c.compiled) env (Rust.operations c.compiled) 0 ∧
      Rust.Satisfied c.compiled env.toEnvironment ∧
      Preimage.extractedMessage 0 ⟨Rust.place c.compiled, env.toEnvironment⟩ = message ∧
      Preimage.publicDigest env.toEnvironment = SHA256.Spec.digest message := by
  intro env
  have witnesses := h.generates.witnesses message bytes
  have hint : Preimage.hintMessage env.hint = message := by
    simp only [env, Rust.generated, Halo2.Execute.run_hint, Rust.initial]
    exact WitnessInitial.hintFor_message message bytes
  have rows : env.usableRows = Rust.usableRows c.compiled := by
    simp only [env, Rust.generated, Halo2.Execute.run_usableRows, Rust.initial]
  -- Rust's initial environment publishes the digest on the instance column as the backend's does.
  have digest : Preimage.publicDigest env.toEnvironment = SHA256.Spec.digest message := by
    have initial := WitnessInitial.public_digest (WitnessInitial.hintFor message)
    rw [WitnessInitial.hintFor_message message bytes] at initial
    rw [← initial]
    unfold Preimage.publicDigest
    congr 1
    funext i
    rw [show env.inst ⟨1⟩ i.val = (Rust.initial c.compiled message).inst ⟨1⟩ i.val from
      Halo2.Execute.run_instance (Rust.place c.compiled) 0
        (Rust.operations c.compiled) (Rust.initial c.compiled message) ⟨1⟩ i.val]
    simp only [Rust.initial, WitnessInitial.initial, Environment.inst, Column.toAny,
      WitnessInitial.hintFor_message message bytes]
  have bytes' : SHA256.Spec.Bytes (Preimage.hintMessage env.hint) := by rw [hint]; exact bytes
  have digest' : Preimage.publicDigest env.toEnvironment =
      SHA256.Spec.digest (Preimage.hintMessage env.hint) := by rw [hint]; exact digest
  obtain ⟨constraints, extracted, -⟩ := h.complete env rows bytes' digest' witnesses
  refine ⟨witnesses, ?_, extracted.trans hint, digest⟩
  unfold Rust.Satisfied Chips.CertifiedCircuit.Satisfied
  exact ⟨constraints, h.rowsHold env rows bytes' digest' witnesses constraints⟩

end Challenge.MidnightSHA256Pareto.Configured
