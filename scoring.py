"""Evaluate the Midnight SHA-256 single score from the eighteen certified counts."""

import argparse
import json
from pathlib import Path

SCORE_METRIC = "single_score"
PROFILE_ID = "midnight_sha256_resources_v4"
MAX_INTEGER = 2**53 - 1
BASELINE_BYTES = 3_856
BASELINE_WORK = 116_218_745

KEYS = (
    "domain_rows", "advice_columns", "fixed_columns", "quotient_chunks", "lookup_arguments",
    "lookup_helpers", "lookup_tuple_cells", "permutation_products", "additive_arguments",
    "expression_ops", "query_evaluations", "expression_multiplications", "lookup_input_tuples",
    "permutation_columns", "opened_polynomials", "instance_queries", "blinding_factors", "used_rows",
)


def _commitment_bytes(count):
    return 4 + 48 * count if count else 0


def single_score(metrics):
    """Floor 500,000 × (B / baseline bytes + W / baseline work), using integer arithmetic."""
    if not isinstance(metrics, dict) or metrics.keys() != set(KEYS):
        raise ValueError("expected the eighteen resource counts")
    if any(type(v) is not int or not 0 <= v <= MAX_INTEGER for v in metrics.values()):
        raise ValueError("resource counts must be nonnegative safe integers")

    n = metrics["domain_rows"]
    chunks = metrics["quotient_chunks"]
    if n < 2 or n & (n - 1) or chunks < 1:
        raise ValueError("expected a power-of-two domain of at least two and a positive quotient chunk count")
    advice = metrics["advice_columns"]
    lookups = metrics["lookup_arguments"]
    helpers = metrics["lookup_helpers"]
    permutations = metrics["permutation_products"]
    additive = metrics["additive_arguments"]
    blind = metrics["blinding_factors"]
    tuples = metrics["lookup_input_tuples"]
    cells = metrics["lookup_tuple_cells"]
    columns = metrics["permutation_columns"]
    queries = metrics["query_evaluations"]
    proof_bytes = (
        32 * queries + _commitment_bytes(advice + lookups)
        + _commitment_bytes(lookups + helpers + permutations + additive) + 52 * (chunks + 2)
    )

    k = n.bit_length() - 1
    extended = n << (chunks - 1).bit_length()
    dynamic = advice + 2 + 2 * lookups + helpers + permutations + additive
    ffts = (dynamic * n * k + (dynamic + 1) * extended * (extended.bit_length() - 1)) // 2

    # blst Pippenger window and bucket counts at this domain size.
    window = 2 if k < 5 else k - 1 - (k >= 9) - (k >= 13)
    buckets = 4 if k < 5 else n // (2 + 2 * (k >= 9) + 4 * (k >= 13))
    advice_rows = min(n, metrics["used_rows"] + blind + 1)
    others = 2 * lookups + helpers + permutations + additive + chunks + 2
    msm = 9 * (255 // window + 1) * (
        10 * advice * advice_rows + 10 * others * n + 14 * (advice + others) * buckets
    ) // 4

    # The lookup partial products assume equally full helper chunks.
    pairs = tuples * tuples // max(1, helpers) + 3 * tuples - 4 * helpers
    if pairs < 0:
        raise ValueError("lookup helper and input tuple counts give a negative work term")
    lookup_algebra = 6 * lookups + 2 * helpers + cells + pairs // 2
    permutation_algebra = 4 * columns + 4 * permutations + 5 if permutations else 0
    work = (
        ffts + extended * metrics["expression_multiplications"]
        + n * (2 * cells + 9 * lookups + 3 * tuples)
        + n * (5 * columns + 5 * permutations)
        + n * (queries + metrics["instance_queries"] + metrics["opened_polynomials"])
        + msm + 417 * (2 * lookups + tuples + permutations)
        + (advice + lookups) * (blind + 1) + (permutations + lookups) * blind + chunks - 1
        + extended * (lookup_algebra + permutation_algebra + 3 * additive)
        + dynamic * n + 2 * dynamic * n // 3
        + 2 * extended + 2 * extended // 3 + chunks * n + 3 * n
    )
    score = 500_000 * (proof_bytes * BASELINE_WORK + work * BASELINE_BYTES) // (BASELINE_BYTES * BASELINE_WORK)
    if score > MAX_INTEGER:
        raise ValueError("single score exceeds the exact integer range")
    return score


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("claim", type=Path, help="path to claim.json")
    args = parser.parse_args()
    try:
        claim = json.loads(args.claim.read_text())
        if not isinstance(claim, dict) or claim.get("profile_id") != PROFILE_ID:
            raise ValueError("wrong resource profile")
        print(single_score(claim.get("metrics")))
    except (OSError, ValueError) as exc:
        parser.exit(2, f"{exc}\n")
