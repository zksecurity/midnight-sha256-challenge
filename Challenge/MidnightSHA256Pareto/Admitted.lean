import Challenge.MidnightSHA256Pareto.RowResources

/-! What Rust's keygen and prover need of a candidate's configuration and layout, beyond what
Clean's statements say: it must be admitted, fit the field and the prover's counters, and keep
constants columns apart. -/
namespace Challenge.MidnightSHA256Pareto
open Halo2 Midnight

structure Admitted (candidate : Rust.Candidate) : Prop where
  /-- BLS12-381 scalar FFT support; a high-degree gate cannot silently exceed it. -/
  supportedDomain : 2 ^ candidate.k * Keygen.nextPowerOfTwo
    (candidate.source.degree - 1) ≤ 2 ^ 32
  publicColumns : candidate.source.numInstance = 2
  /-- The digest's 32 instance values fit the usable rows: `create_proof` rejects a longer
  instance column with `InstanceTooLarge` (prover.rs:458). -/
  digestRows : 32 ≤ Rust.usableRows candidate
  /-- Rust counts a lookup's matching input tuples in a `u32` (logup/prover.rs:308-319), which
  wraps past 2^32 - 1 in a release build; at most `usable × inputs` tuples match. A batch of no
  tuples gets no helper chunk, so the quotient drops its table term (evaluation.rs:1102) and the
  proof fails to verify. -/
  lookupCounts : candidate.source.lookups.all (fun lookup =>
    0 < lookup.inputs.size && Rust.usableRows candidate * lookup.inputs.size < 2 ^ 32) = true
  admission : Nonempty (Chips.CertifiedCircuit.Certificate candidate.source
    (Rust.operations candidate) candidate.k (Rust.layoutPlanner candidate))
  /-- `Satisfied` reads `rows` gates and unstated lookups at Simple placement, so a V1
  candidate has neither; its `Satisfied` is then `Constraints` at V1's placement. -/
  v1Stated : candidate.planner = .v1 →
    candidate.source.gateSpecs.all (fun g => !g.rows) = true ∧
    candidate.source.lookups.toList.all (·.stated (Rust.operations candidate)) = true
  /-- A constants column holds only constants. Clean states a deferred constant as the literal,
  Rust as a copy of the constants cell, which a table on the column would overwrite (Simple) or
  corrupt (V1); and `generated` writes the column only by explicit `assignFixed`, never a deferred
  constant, so a gate or lookup reading it would read other values than Rust's prover. Likewise a
  copy endpoint there must be a cell its region assigns, as Rust's planner may put a deferred
  constant in any other. -/
  constantsApart : ∀ column ∈ candidate.source.constantColumns.toList,
    column ∉ (Rust.operations candidate).loadedTableColumns.map (·.index) ∧
      Rust.readsFixed candidate.source column = false ∧
      Rust.copiesUnwritten (Rust.operations candidate) column = false
  /-- Advice and fixed columns are opened once per point; instance columns are not opened, but
their rotations must fit the verifier. -/
  points : (QueryResources.pointsDistinct candidate.k candidate.source.finalize.adviceQueries &&
    QueryResources.pointsDistinct candidate.k candidate.source.finalize.fixedQueries &&
    QueryResources.instanceSpanFits candidate.k (Rust.usableRows candidate)
      candidate.source.finalize.instanceQueries) = true
  /-- Every advice write is at a usable row: admission bounds fixed writes and enables but not
  advice (keygen accepts any row), while `create_proof` rejects advice past the usable rows with
  `NotEnoughRowsAvailable` (prover.rs:837-839). Region heights count every advice write. -/
  fits : RowResources.usedRows candidate ≤ Rust.usableRows candidate

/-- A fold that never lowers its accumulator ends at least where it starts. -/
private theorem le_foldl {α : Type} (f : Nat → α → Nat) (grows : ∀ d x, d ≤ f d x)
    (xs : Array α) (d : Nat) : d ≤ xs.foldl f d :=
  Array.foldl_induction (fun _ b => d ≤ b) (Nat.le_refl d) fun i b h => h.trans (grows b xs[i])

private theorem le_foldl_max {α : Type} (g : α → Nat) (xs : Array α) (d : Nat) :
    d ≤ xs.foldl (fun d x => max d (g x)) d :=
  le_foldl _ (fun _ _ => Nat.le_max_left _ _) xs d

/-- Rust's degree starts at 3 and only grows. -/
theorem three_le_degree (source : Keygen.CS) : 3 ≤ source.degree := by
  unfold Keygen.CS.degree
  dsimp only
  refine Nat.le_trans ?_ (le_foldl_max _ _ _)
  refine Nat.le_trans ?_
    (le_foldl _ (fun d (gate : Keygen.GateSpec) => le_foldl_max _ gate.constraints d) _ _)
  exact Nat.le_trans (Nat.le_max_left 3 _) (le_foldl _ (fun d (gate : Keygen.GateSpec) =>
    Nat.le_trans (Nat.le_max_left d 2) (le_foldl_max _ gate.constraints _)) _ _)

/-- Rust's domain range follows: the digest rows need `2^k > 32`, and FFT support at degree at
least 3 gives `2^(k+1) ≤ 2^32`. -/
theorem Admitted.domain {candidate : Rust.Candidate} (h : Admitted candidate) :
    3 ≤ candidate.k ∧ candidate.k ≤ 31 := by
  have rows := h.digestRows
  unfold Rust.usableRows at rows
  have two : 2 ≤ Keygen.nextPowerOfTwo (candidate.source.degree - 1) := by
    have := three_le_degree candidate.source
    unfold Keygen.nextPowerOfTwo
    split
    · omega
    · exact Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (Nat.le_add_left 1 _)
  have fft : 2 ^ (candidate.k + 1) ≤ 2 ^ 32 := by
    rw [Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul_left _ two) h.supportedDomain
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp fft
  refine ⟨?_, by omega⟩
  rcases Nat.lt_or_ge candidate.k 3 with small | big
  · have : 2 ^ candidate.k ≤ 2 ^ 2 := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
    omega
  · exact big

end Challenge.MidnightSHA256Pareto
