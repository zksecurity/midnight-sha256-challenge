"""The resource counts certified by the Midnight SHA-256 circuit verifier."""

import json
from typing import Annotated, Literal

from pydantic import BaseModel, ConfigDict, Field, field_validator, model_validator

ProfileId = Literal["midnight_sha256_resources_v5", "midnight_sha256_resources_v6"]
PROFILE_ID: ProfileId = "midnight_sha256_resources_v5"
DISTINCT_PROFILE_ID: ProfileId = "midnight_sha256_resources_v6"
MAX_INTEGER = 2**53 - 1
Count = Annotated[int, Field(ge=0, le=MAX_INTEGER)]
MODEL_CONFIG = ConfigDict(strict=True, frozen=True, extra="forbid")


class ResourceCounts(BaseModel):
    """The eighteen certified integer coordinates in profile v5, in starter display order."""

    model_config = MODEL_CONFIG

    domain_rows: int = Field(ge=2, le=MAX_INTEGER, description="Evaluation domain size, 2^k.")
    advice_columns: Count = Field(description="Allocated advice columns.")
    fixed_columns: Count = Field(
        description="Fixed columns, including preprocessed permutation polynomials."
    )
    quotient_chunks: int = Field(
        ge=1, le=MAX_INTEGER, description="Finalized constraint-system degree minus one."
    )
    lookup_arguments: Count = Field(description="Lookup arguments in the finalized configuration.")
    lookup_helpers: Count = Field(description="Total helper chunks over the lookup arguments.")
    lookup_tuple_cells: Count = Field(
        description="Table and input expression cells across all tuples."
    )
    permutation_products: Count = Field(description="Products used for the equality permutation.")
    additive_arguments: Count = Field(description="Additive arguments in the configuration.")
    expression_ops: Count = Field(description="Arithmetic nodes in the counted expression trees.")
    query_evaluations: Count = Field(description="Evaluations in the modeled proof transcript.")
    expression_multiplications: Count = Field(
        description="Products and scalings, counting at least one per gate polynomial."
    )
    lookup_input_tuples: Count = Field(description="Number of input tuples across all lookups.")
    permutation_columns: Count = Field(description="Equality-enabled columns.")
    opened_polynomials: Count = Field(
        description="Distinct queried polynomials, including permutation-fixed polynomials."
    )
    instance_queries: Count = Field(description="Instance queries in the finalized source.")
    blinding_factors: Count = Field(description="Blinding factors used by the source.")
    used_rows: Count = Field(description="Maximum planned region start plus its height.")

    @field_validator("domain_rows")
    @classmethod
    def power_of_two(cls, rows: int) -> int:
        if rows & (rows - 1):
            raise ValueError("expected a power-of-two domain")
        return rows

    def lean_fields(self):
        """Yield the named Lean structure fields and their certified values."""
        for key in KEYS:
            head, *rest = key.split("_")
            yield head + "".join(word.capitalize() for word in rest), getattr(self, key)


class DistinctResourceCounts(ResourceCounts):
    """Profile v6: v5's counts and the distinct calculations the 183-byte contract certifies."""

    distinct_multiplications: Count = Field(
        description="Distinct multiplications the prover evaluates, with one per gate polynomial."
    )
    distinct_additions: Count = Field(
        description="Distinct additions and negations the prover evaluates, with one per gate polynomial."
    )

    def distinct_lean_fields(self):
        yield "distinctMultiplications", self.distinct_multiplications
        yield "distinctAdditions", self.distinct_additions


class ResourceClaim(BaseModel):
    """A tagged submission claim; the profile fixes which counts it carries."""

    model_config = MODEL_CONFIG

    kind: Literal["resource_claim"] = "resource_claim"
    profile_id: ProfileId
    metrics: DistinctResourceCounts | ResourceCounts

    @model_validator(mode="after")
    def profile_counts(self):
        if isinstance(self.metrics, DistinctResourceCounts) != (
            self.profile_id == DISTINCT_PROFILE_ID
        ):
            raise ValueError(f"Expected the {self.profile_id} counts")
        return self


KEYS = tuple(ResourceCounts.model_fields)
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
    if not text.isdecimal():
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


def decode_claim(raw: bytes) -> dict:
    """Read the two wire fields before selecting the resource profile."""
    if len(raw) > MAX_CLAIM_BYTES:
        raise ValueError("Resource claim exceeds 4096 bytes")
    text = raw.decode("utf-8")
    if nesting(text) > MAX_NESTING:
        raise ValueError("Resource claim nests too deeply")
    try:
        claim = json.loads(
            text,
            object_pairs_hook=unique_object,
            parse_int=canonical_natural,
            parse_float=canonical_natural,
            parse_constant=canonical_natural,
        )
    except RecursionError as exc:
        raise ValueError("Resource claim nests too deeply") from exc
    if not isinstance(claim, dict) or set(claim) != {"profile_id", "metrics"}:
        raise ValueError("Expected profile_id and metrics")
    return claim


def parse_claim(raw: bytes) -> ResourceClaim:
    return ResourceClaim.model_validate(decode_claim(raw))
