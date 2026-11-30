"""Rank Midnight SHA-256 submissions from their certified resource counts."""

from .counts import MAX_INTEGER, ResourceClaim, ResourceCounts


def _commitment_bytes(count):
    return 4 + 48 * count if count else 0


class SingleScore:
    """Floor 500,000 × (B / baseline bytes + W / baseline work), using integer arithmetic."""

    metric = "single_score"
    baseline_bytes = 3_856
    baseline_work = 116_218_745

    def proof_bytes(self, counts: ResourceCounts) -> int:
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

    def prover_work(self, counts: ResourceCounts) -> int:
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

    def score(self, claim: ResourceClaim) -> int:
        counts = claim.metrics
        score = (
            500_000
            * (
                self.proof_bytes(counts) * self.baseline_work
                + self.prover_work(counts) * self.baseline_bytes
            )
            // (self.baseline_bytes * self.baseline_work)
        )
        if score > MAX_INTEGER:
            raise ValueError("single score exceeds the exact integer range")
        return score
