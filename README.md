# Midnight SHA-256 challenge

Joint work by [Kobi Gurkan](https://github.com/kobizk) and [Gregor Mitscha-Baude](https://github.com/mitschabaude) at zkSecurity.

Write a circuit for midnight-zk’s SHA-256 preimage relation (private 24-byte message, digest on instance column 1) and prove it sound and complete in Lean. The [score](midnight_sha256_v5/scoring.py) weights modeled proof bytes and prover work equally relative to the baseline of **1,000,000** points. Lower is better.

## Write a submission

1. Copy `Main.lean` and `claim.json` from [examples/baseline](examples/baseline).
2. In namespace `Solution.MidnightSHA256Pareto`, fill the holes in [Challenge.lean](Challenge/Instances/MidnightSHA256Pareto/Challenge.lean) for the [SHA-256 specification](Challenge/Instances/MidnightSHA256Pareto/Interface.lean).
   - Define `Config`, `configure`, `synthesize` (returns the 32 digest cells), `elaborated`, `k`, and `planner`.
   - Prove `soundness`, `completeness`, `mainCost`, `admitted`, `rowsHold`, and `exportable`, then assemble `checked`. Constructive witness generation (`Configured.Checked.generates` / `Configured.Checked.generated`) is derived automatically from `elaborated` and planner disjointness.
3. Set `claimed` and `claim.json` to the same eighteen counts. Use the `midnight_sha256_resources_v5` profile ID from the example.

Allowed axioms are `propext`, `Quot.sound`, and `Classical.choice`.

## Check it

1. Point `Solution/MidnightSHA256Pareto` at your submission directory.
2. Run `lake exe cache get && lake build`. To score with Python 3.9 or later, run `uv run --no-project --with . scoring.py Solution/MidnightSHA256Pareto/claim.json` from this checkout.
3. Optionally compare Lean’s and Rust’s keys from the pinned `clean-midnight` checkout. Set `CHALLENGE` to the absolute path of this challenge checkout.
   ```sh
   VK_KERNEL=1 VK_CONTRACT="$CHALLENGE/Challenge" scripts/vk-export/run.sh --witgen "$CHALLENGE/Solution/MidnightSHA256Pareto" /tmp/sha256-vk
   ```
   Look for `key_status: PASS` in `/tmp/sha256-vk/report.json`. [Exporter setup](https://github.com/zksecurity/clean-midnight/blob/17990cb91c94a089f9d002134d64d5a68c00488b/scripts/vk-export/README.md)

## Pins

Lean 4.35.0, [clean-midnight `17990cb9`](https://github.com/zksecurity/clean-midnight/tree/17990cb91c94a089f9d002134d64d5a68c00488b), midnight-zk `1e39c120`.
