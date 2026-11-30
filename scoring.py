"""Evaluate the Midnight SHA-256 single score from its certified counts."""

import argparse
from pathlib import Path

from midnight_sha256_v5.counts import parse_claim
from midnight_sha256_v5.scoring import SingleScore

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("claim", type=Path, help="path to claim.json")
    args = parser.parse_args()
    try:
        print(SingleScore().score(parse_claim(args.claim.read_bytes())))
    except (OSError, ValueError) as exc:
        parser.exit(2, f"{exc}\n")
