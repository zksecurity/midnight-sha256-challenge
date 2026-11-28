"""The resource counts certified by the Midnight SHA-256 circuit verifier."""

import json
from dataclasses import dataclass, fields

PROFILE_ID = "midnight_sha256_resources_v4"
MAX_INTEGER = 2**53 - 1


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
