"""Evaluate the Midnight SHA-256 single score from its certified counts."""

import argparse
from pathlib import Path

from midnight_sha256_v5.counts import (
    KEYS, MAX_CLAIM_BYTES, MAX_INTEGER, PROFILE_ID, ResourceCounts,
    parse_claim as parse_resource_claim,
)
from midnight_sha256_v5.scoring import (
    BASELINE_BYTES, BASELINE_WORK, SCORE_METRIC, proof_bytes, prover_work, single_score,
)


def parse_claim(raw: bytes) -> ResourceCounts:
    return parse_resource_claim(raw).metrics


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("claim", type=Path, help="path to claim.json")
    args = parser.parse_args()
    try:
        print(single_score(parse_claim(args.claim.read_bytes())))
    except (OSError, ValueError) as exc:
        parser.exit(2, f"{exc}\n")
