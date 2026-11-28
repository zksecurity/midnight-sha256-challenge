import Challenge.MidnightSHA256Pareto.ConfiguredBaseline

/-! Midnight's stock 24-byte SHA-256 invocation, from assigned message bytes through serialization
of the digest. A wrapper may supply input cells, use copies of output cells and add constraints. -/

namespace Challenge.MidnightSHA256FixedChip

open Halo2 Midnight Midnight.SHA256 Midnight.SHA256.Semantics
open Challenge.MidnightSHA256Pareto
open Challenge.Instances.MidnightSHA256Pareto

/-- The assigned cells read by the challenge extractor. -/
def extractorCells : Array (AssignedCell F) :=
  ((WitnessCircuit.assignBytes Preimage.privatePrograms []).output 0).1

theorem extractMessage_eq (env : Placed Environment F) :
    Preimage.extractedMessage 0 env = BodyInput.extractMessage env extractorCells := rfl

/-- A chain of equality constraints in the submitted operations. Using the cell directly
gives a chain of length zero. -/
def CopyConnected (ops : Operations F) (a b : AssignedCell F) : Prop :=
  Relation.EqvGen (fun x y : CopyEndpoint F => (x, y) ∈ operationDeclaredCopies ops)
    (.cell a.cell) (.cell b.cell)

/-- A wrapper may bind two cells with a copy or establish their equality with its own constraints.
The latter proof must work even when none of the stock hash constraints are assumed. -/
def BoundaryWire (ops : Operations F) (outside : Placed Environment F → Prop)
    (a b : AssignedCell F) : Prop :=
  CopyConnected ops a b ∨
    ∀ env, outside env → a.eval env.place env.env = b.eval env.place env.env

/-- Run the stock hash at the region index reached by the preceding operations. The wrapper
may populate the native constant cache beforehand if its constraints establish those values. -/
def CallsHash (main : Circuit F (Var Interface.Output F)) : Prop :=
  ∃ (before : Circuit F (Array (AssignedCell F) × WitnessCircuit.Cache)) (rest : Operations F),
    let args := before.output 0
    let start := before.nextRegionIndex 0
    let call := Body.suffix args.1 args.2
    let outside := fun env : Placed Environment F =>
      Constraints env.place env.env (before.operations 0) 0 ∧
        Constraints env.place env.env rest (call.nextRegionIndex start)
    start = (before.operations 0).regionCount ∧ args.1.size = 24 ∧
    (∀ env : Placed Environment F, Constraints env.place env.env (main.operations 0) 0 →
      Linear.CacheMeaning env args.2) ∧
    main.operations 0 = before.operations 0 ++ (call.operations start ++ rest) ∧
    (call.output start).1.size = 32 ∧
    (∀ j : Fin 24, BoundaryWire (main.operations 0) outside args.1[j.val]! extractorCells[j.val]!) ∧
    ∀ j : Fin 32, BoundaryWire (main.operations 0) outside
      ((Configured.cells (ConfiguredBaseline.digestOf (call.output start).1)).get j)
      ((Configured.cells (main.output 0)).get j)

/-- Preserve the stock SHA gates, spread lookup, table contents and advice-column equalities.
Additional registrations may appear anywhere in the configuration. -/
structure UsesFixedChip (candidate : Configured.Candidate) : Prop where
  gates : ∀ gate ∈ configured.gates.toList, 5 ≤ gate.selector.index →
    gate ∈ candidate.compiled.source.gates.toList
  lookup : ∀ batch ∈ configured.lookups.toList, batch.name = "plain-spreaded lookup" →
    batch ∈ candidate.compiled.source.lookups.toList
  equality : ∀ column ∈ configured.permutation.toList, column.kind = .advice →
    column ∈ candidate.compiled.source.permutation.toList
  spreadTable : ∀ column ∈ [13, 14, 15],
    Rust.tableValues (Rust.operations candidate.compiled) column =
      Rust.tableValues (Rust.operations Baseline.candidate) column
  invocation : CallsHash (candidate.synthesize candidate.config ())

private abbrev nativeInput : Circuit F (Array (AssignedCell F) × WitnessCircuit.Cache) :=
  WitnessCircuit.assignBytes Preimage.privatePrograms []

private abbrev nativeCall := Body.suffix (nativeInput.output 0).1 (nativeInput.output 0).2

attribute [local irreducible] WitnessCircuit.assignBytes Body.suffix WitnessCircuit.synthesize

private theorem native_operations :
    (WitnessCircuit.synthesize Preimage.privatePrograms).operations 0 = nativeInput.operations 0 ++
      nativeCall.operations (nativeInput.nextRegionIndex 0) := by
  rw [Preimage.synthesize_operations, Body.source_body]
  rfl

private theorem native_output : (WitnessCircuit.synthesize Preimage.privatePrograms).output 0 =
    (nativeCall.output (nativeInput.nextRegionIndex 0)).1 := by
  rw [Preimage.synthesize_output, Body.source_body]
  rfl

theorem baseline_callsHash : CallsHash ConfiguredBaseline.main := by
  refine ⟨nativeInput, Preimage.tables.operations
    (0 + ((WitnessCircuit.synthesize Preimage.privatePrograms).operations 0).regionCount), ?_⟩
  have inputs : nativeInput.output 0 = (WitnessCheckpoints.inputOutput 0, []) :=
    (WitnessCheckpoints.inputReturns 0).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.zero_add] using Inputs.assignBytes_lawful Preimage.privatePrograms [] 0
  · rw [inputs]
    rfl
  · intro env _
    rw [inputs]
    exact Linear.cacheMeaning_nil env
  · rw [ConfiguredBaseline.main_operations, native_operations, List.append_assoc]
  · change (nativeCall.output (nativeInput.nextRegionIndex 0)).1.size = 32
    rw [← native_output, WitnessCheckpoints.synthesize_output]
    rfl
  · intro j
    exact Or.inl (Relation.EqvGen.refl _)
  · intro j
    rw [ConfiguredBaseline.main_output, native_output]
    exact Or.inl (Relation.EqvGen.refl _)

theorem baseline_usesFixedChip : UsesFixedChip ConfiguredBaseline.candidate where
  gates := by
    rw [ConfiguredBaseline.compiled_eq]
    exact fun _ mem _ => mem
  lookup := by
    rw [ConfiguredBaseline.compiled_eq]
    exact fun _ mem _ => mem
  equality := by
    rw [ConfiguredBaseline.compiled_eq]
    exact fun _ mem _ => mem
  spreadTable := by
    rw [ConfiguredBaseline.compiled_eq]
    exact fun _ _ => rfl
  invocation := by
    show CallsHash (ConfiguredBaseline.synthesizeFrom ConfiguredBaseline.candidate.config ())
    rw [ConfiguredBaseline.config_eq, ConfiguredBaseline.synthesizeFrom_empty]
    exact baseline_callsHash

end Challenge.MidnightSHA256FixedChip
