# Midnight SHA-256 fixed-chip challenge

Joint work by [Kobi Gurkan](https://github.com/kobizk) and [Gregor Mitscha-Baude](https://github.com/mitschabaude) at zkSecurity.

Use the stock SHA-256 chip to hash a private 24-byte message and publish its digest on instance column 1. You can change the surrounding gates, wiring, layout, and lookups. The [score](scoring.py) weights modeled proof bytes and prover work equally relative to the baseline of **1,000,000** points. Lower is better.

## Write a submission

1. Copy `Main.lean` and `claim.json` from [examples/fixed-chip](examples/fixed-chip).
2. In namespace `Solution.MidnightSHA256Pareto`, fill the holes in [Challenge.lean](Challenge/Instances/MidnightSHA256Pareto/Challenge.lean) for the [SHA-256 specification](Challenge/Instances/MidnightSHA256Pareto/Interface.lean).
   - Define `Config`, `configure`, `synthesize` (returns the 32 digest cells), `elaborated`, `k`, and `planner`.
   - Prove `soundness`, `completeness`, `mainCost`, `admitted`, `rowsHold`, `generates`, and `dependencies`, then assemble `checked`. Also prove [`fixedChip`](Challenge/Instances/MidnightSHA256Pareto/FixedChipChallenge.lean) for the same candidate.
3. Set `claimed` and `claim.json` to the same eighteen counts.

Allowed axioms are `propext`, `Quot.sound`, and `Classical.choice`.

## Check it

1. Point `Solution/MidnightSHA256Pareto` at your submission directory.
2. Run `lake exe cache get && lake build`, then `python3 scoring.py Solution/MidnightSHA256Pareto/claim.json`.
3. Optionally compare Lean’s and Rust’s keys from the pinned `clean-midnight` checkout. Set `CHALLENGE` to the absolute path of this challenge checkout.
   ```sh
   VK_KERNEL=1 VK_CONTRACT="$CHALLENGE/Challenge" scripts/vk-export/run.sh --witgen "$CHALLENGE/Solution/MidnightSHA256Pareto" /tmp/sha256-vk
   ```
   Look for `key_status: PASS` in `/tmp/sha256-vk/report.json`. [Exporter setup](https://github.com/zksecurity/clean-midnight/blob/734870df9e770624921ade5c79df8bae353b5bf2/scripts/vk-export/README.md)

## Pins

Lean 4.35.0, [clean-midnight `734870df`](https://github.com/zksecurity/clean-midnight/tree/734870df9e770624921ade5c79df8bae353b5bf2), midnight-zk `1e39c120`.
