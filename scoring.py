"""Evaluate the Midnight SHA-256 single score from the eighteen certified counts."""

import argparse
from dataclasses import dataclass, fields
import json
from pathlib import Path
from typing import Union

SCORE_METRIC = "single_score"
PROFILE_ID = "midnight_sha256_resources_v4"
MAX_INTEGER = 2**53 - 1
BASELINE_BYTES = 3_856
BASELINE_WORK = 116_218_745


@dataclass(frozen=True)
class ResourceCounts:
    """The eighteen certified integer coordinates in profile v4, in starter display order."""

    domain_rows: int  # Evaluation domain size, 2^k.
    advice_columns: int  # Allocated advice columns.
    fixed_columns: int  # Fixed columns, including preprocessed permutation polynomials.
    quotient_chunks: int  # Finalized constraint-system degree minus one.
    lookup_arguments: int  # Lookup arguments in the finalized configuration.
    lookup_helpers: int  # Total helper chunks over the lookup arguments.
    lookup_tuple_cells: int  # Table and input expression cells across all tuples.
    permutation_products: int  # Products used for the equality permutation.
    additive_arguments: int  # Additive arguments in the configuration.
    expression_ops: int  # Arithmetic nodes in the counted expression trees.
    query_evaluations: int  # Evaluations in the modeled proof transcript.
    expression_multiplications: (
        int  # Products and scalings, counting at least one per gate polynomial.
    )
    lookup_input_tuples: int  # Number of input tuples across all lookups.
    permutation_columns: int  # Equality-enabled columns.
    opened_polynomials: (
        int  # Distinct queried polynomials, including permutation-fixed polynomials.
    )
    instance_queries: int  # Instance queries in the finalized source.
    blinding_factors: int  # Blinding factors used by the source.
    used_rows: int  # Maximum planned region start plus its height.

    def __post_init__(self):
        for field in fields(self):
            value = getattr(self, field.name)
            if type(value) is not int or not 0 <= value <= MAX_INTEGER:
                raise ValueError(f"{field.name} must be a nonnegative safe integer")
        if self.domain_rows < 2 or self.domain_rows & (self.domain_rows - 1):
            raise ValueError("expected a power-of-two domain of at least two")
        if self.quotient_chunks < 1:
            raise ValueError("expected a positive quotient chunk count")

    @classmethod
    def from_metrics(cls, metrics):
        if not isinstance(metrics, dict) or metrics.keys() != set(KEYS):
            raise ValueError("expected the eighteen resource counts")
        return cls(**metrics)

    def lean_fields(self):
        """Yield the named Lean structure fields and their certified values."""
        for key in KEYS:
            head, *rest = key.split("_")
            yield head + "".join(word.capitalize() for word in rest), getattr(self, key)


KEYS = tuple(field.name for field in fields(ResourceCounts))
MAX_CLAIM_BYTES = 4096
MAX_NESTING = 8  # a valid claim nests 2 deep


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate JSON key")
        result[key] = value
    return result


def canonical_natural(text):
    if text.startswith("-"):
        raise ValueError("Expected a canonical unsigned decimal integer")
    return int(text)


def nesting(text):
    """Deepest array/object nesting outside strings. 4096 bytes nest deeper than json's recursion limit."""
    depth = deepest = 0
    in_string = escaped = False
    for char in text:
        if in_string:
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == '"':
                in_string = False
        elif char == '"':
            in_string = True
        elif char in "[{":
            depth += 1
            deepest = max(deepest, depth)
        elif char in "]}":
            depth -= 1
    return deepest


def parse_claim(raw: bytes) -> ResourceCounts:
    if len(raw) > MAX_CLAIM_BYTES:
        raise ValueError("Resource claim exceeds 4096 bytes")
    text = raw.decode("utf-8")
    if nesting(text) > MAX_NESTING:
        raise ValueError("Resource claim nests too deeply")
    try:
        claim = json.loads(
            text, object_pairs_hook=unique_object, parse_int=canonical_natural
        )
    except RecursionError as exc:
        raise ValueError("Resource claim nests too deeply") from exc
    if not isinstance(claim, dict) or set(claim) != {"profile_id", "metrics"}:
        raise ValueError("Expected profile_id and metrics")
    if claim["profile_id"] != PROFILE_ID:
        raise ValueError("Wrong resource profile")
    return ResourceCounts.from_metrics(claim["metrics"])


def _commitment_bytes(count):
    return 4 + 48 * count if count else 0


def proof_bytes(counts: ResourceCounts) -> int:
    advice = counts.advice_columns
    lookups = counts.lookup_arguments
    return (
        32 * counts.query_evaluations
        + _commitment_bytes(advice + lookups)
        + _commitment_bytes(
            lookups
            + counts.lookup_helpers
            + counts.permutation_products
            + counts.additive_arguments
        )
        + 52 * (counts.quotient_chunks + 2)
    )


def prover_work(counts: ResourceCounts) -> int:
    n = counts.domain_rows
    chunks = counts.quotient_chunks
    advice = counts.advice_columns
    lookups = counts.lookup_arguments
    helpers = counts.lookup_helpers
    permutations = counts.permutation_products
    additive = counts.additive_arguments
    blind = counts.blinding_factors
    tuples = counts.lookup_input_tuples
    cells = counts.lookup_tuple_cells
    columns = counts.permutation_columns
    queries = counts.query_evaluations
    k = n.bit_length() - 1
    extended = n << (chunks - 1).bit_length()
    dynamic = advice + 2 + 2 * lookups + helpers + permutations + additive
    ffts = (
        dynamic * n * k + (dynamic + 1) * extended * (extended.bit_length() - 1)
    ) // 2

    # blst Pippenger window and bucket counts at this domain size.
    window = 2 if k < 5 else k - 1 - (k >= 9) - (k >= 13)
    buckets = 4 if k < 5 else n // (2 + 2 * (k >= 9) + 4 * (k >= 13))
    advice_rows = min(n, counts.used_rows + blind + 1)
    others = 2 * lookups + helpers + permutations + additive + chunks + 2
    msm = (
        9
        * (255 // window + 1)
        * (
            10 * advice * advice_rows
            + 10 * others * n
            + 14 * (advice + others) * buckets
        )
        // 4
    )

    # The lookup partial products assume equally full helper chunks.
    pairs = tuples * tuples // max(1, helpers) + 3 * tuples - 4 * helpers
    if pairs < 0:
        raise ValueError(
            "lookup helper and input tuple counts give a negative work term"
        )
    lookup_algebra = 6 * lookups + 2 * helpers + cells + pairs // 2
    permutation_algebra = 4 * columns + 4 * permutations + 5 if permutations else 0
    return (
        ffts
        + extended * counts.expression_multiplications
        + n * (2 * cells + 9 * lookups + 3 * tuples)
        + n * (5 * columns + 5 * permutations)
        + n * (queries + counts.instance_queries + counts.opened_polynomials)
        + msm
        + 417 * (2 * lookups + tuples + permutations)
        + (advice + lookups) * (blind + 1)
        + (permutations + lookups) * blind
        + chunks
        - 1
        + extended * (lookup_algebra + permutation_algebra + 3 * additive)
        + dynamic * n
        + 2 * dynamic * n // 3
        + 2 * extended
        + 2 * extended // 3
        + chunks * n
        + 3 * n
    )


def single_score(metrics: Union[dict[str, int], ResourceCounts]) -> int:
    """Floor 500,000 × (B / baseline bytes + W / baseline work), using integer arithmetic."""
    counts = (
        metrics
        if isinstance(metrics, ResourceCounts)
        else ResourceCounts.from_metrics(metrics)
    )
    score = (
        500_000
        * (proof_bytes(counts) * BASELINE_WORK + prover_work(counts) * BASELINE_BYTES)
        // (BASELINE_BYTES * BASELINE_WORK)
    )
    if score > MAX_INTEGER:
        raise ValueError("single score exceeds the exact integer range")
    return score


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("claim", type=Path, help="path to claim.json")
    args = parser.parse_args()
    try:
        print(single_score(parse_claim(args.claim.read_bytes())))
    except (OSError, ValueError) as exc:
        parser.exit(2, f"{exc}\n")
