# Disposition of earlier research

This is an editorial record, not a chronological transcript. “Retained” means that the release supplies a proof (possibly using a cited theorem) or an executable certificate. It does not mean independent peer review. No complete collection of signed or timestamped original proofs and certificates for rounds 1–15 was available.

| Earlier line of work | Decision and reason |
|---|---|
| Local prime powers, cubic sparsity and endpoint restrictions | Cited the public antecedents. Included the short prime-power argument used by both the proof and the verifier. |
| Central-window bounds, sextic quotients, fixed slopes, selected row families and truncated radicals | Omitted from the main results. They address restricted regions and overlap the stronger global treatment. This release supplies no separate replication of their numerical examples. |
| Mordell identity and second square/discriminant | Retained the integral quantities, positivity, two exact identities and recovery of the original pair. The discriminant identity follows by treating equation (3) as a quadratic; it is not an independent equation. |
| Oε(X^(7/36+ε)) and Oε(X^(15/79+ε)) | The former is superseded. Reconstructed the latter with an explicit post-vanishing argument. A nonconstant denominator gives a nonzero resultant after cancellation. For a quartic polynomial graph the denominator bound alone would be insufficient; interpolation modulo each prime power controls occupancy. |
| Effective abc, quality lower bound, explicit height bound | Retained with both primitive radical estimates proved in Section 4. The script verifies the last numerical comparisons. OpenAI’s Theorem A supplies the explicit multiplier at exponent 10/9. |
| Matrix model, symmetric parametrization, global descent, fixed cube classes | Retained the symmetric choice of orientation actually used. Omitted the descent proposals. The recorded fixed-class argument invokes a real and 2-adic Subspace Theorem; the full parameter allocation, normalization and exceptional-line analysis were not independently reconstructed for this release. No cross-class or effective consequence is asserted from it. |
| Effective cofactor estimates and whole position branches at indices four and five | Retained finite CRT computations and derived their input inequalities. The small-cofactor script verifies a bounded discrete-log calculation; extrapolation to unbounded rows requires the earlier analytic height inequality and its hypotheses. Neither that extrapolation nor an absolute upper bound for these indices is a theorem here. |
| Curve lookup, early search implementations | Supplied the exact source table and checker with attribution. The table is an auxiliary check and does not enter the main theorems. Early scripts are preserved under certificates/historical for provenance. |
| Counts, explicit constants or larger cutoffs mentioned in earlier discussions without recoverable supporting material | Excluded from the theorem list. In particular a reported much larger external cutoff for some small indices was not traced to a verifiable primary computation in this audit. No record claim for the index-four/five cutoff is made. |

## Points for an independent audit

1. Verify the published cubic reduction under the original threshold, including the inactive 3 and central column. The paper cites Sections 5–6 of Plasma AI's cutoff-and-cubic proof.
2. Check the four exponents in the determinant estimate and the error-minor Vandermonde factor. After auxiliary-curve cancellation, check primitive content, the fourth divided difference, and the roots modulo p^ceil(k/4). Bound pairs per abscissa using the positive root of the quadratic for s.
3. In the second triple check the orientation gcd, s dividing k, the support of b among primes of 6w, and gcd(Ck,v³) ≤ 9. In the first, track the gcd with N² and the square divisor of the common gcd. Check signs before taking radicals.
4. For the finite searches check the cutoff endpoint and the transition from modular residues to actual columns. Compare both modulus orientations and the exact label data. Absence of a printed survivor certifies only the range and predicates actually enumerated.
5. Review the cited literature and AI records independently before making priority claims. The v0.1 survey does not certify a world-first result.
