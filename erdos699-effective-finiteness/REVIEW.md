# Review checklist (draft 0.2)

This package is a research draft. Compilation, layout inspection, checksum validation and optional arithmetic checks do not establish the mathematical correctness of the proof.

## Main proof

- Section 2: verify the prime-pair extraction, the three residue-class formulas for i minus rho_i, the distinct-position argument, primitive normalization and radical bound. The proof of the exponent 8/7 is algebraic and replaces finite enumeration of indices.
- Section 3: independently audit the cubic row reduction, prime-power labels (including the inactive power 3), denominator and gcd bounds, positivity of both additive triples and radical estimates. This is the project's earlier cubic argument, reproduced in full. No cutoff certificate is used.
- Section 4: check Lemma 2.1, Propositions 4.2 and 4.3, the second assertion of Theorem 5.3 and Lemma 5.4 in van Doorn and Rocca's manuscript of 25 July 2026. Confirm specifically that the discriminant argument in Theorem 5.3 for j > 3i/2 is independent of the preliminary exclusion of small j and any finite computation. The source catalogue and theorem/proof pointers were inspected; the original Overleaf manuscript was not directly accessible during this revision. These external algebraic inputs have not been independently recertified. Neither Lemma 5.5 nor Theorem 5.6 is used in the main proof.
- Section 5: independently audit the finite-height zero exclusion, zero-sum bound, twice-integrated explicit formula, third finite difference and the prime-power error. Only classical analytic identities are invoked; no numeric zero computation or RH is used. The explicit-formula reference was inspected. These new arguments have not yet received independent mathematical review.
- Section 6: verify tower comparisons and distinguish the explicit effective bound from a feasible search or a complete proof of the conjecture.
- Appendix A: the alternative sharper general-K bound uses Lemma 5.5 of van Doorn and Rocca and Axler's Theorem 4 (numerically assisted estimates). It does not invoke the exhaustive prime-gap exclusion. It is not an input to the main proof.

## Release checks

- Preserve the exact announced rational abc statement (r=8) and the source provenance. Do not represent the publicly released statement archive as a verified proof.
- Verify bibliographic metadata and compare the earlier effectivity notes, Price, van Doorn and Rocca, and subsequent reports. No claim of priority is made. The repository zpx320/erdos-699 is the project's own prior work.
- Human author approval, independent proof audit, and complete dependency and priority checks are required before journal submission. The preprint is not peer reviewed.
