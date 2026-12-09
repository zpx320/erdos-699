# Erdős 699

## Papers

1. [Quantitative Bounds and Finiteness Results for Erdős Problem #699](paper/main.pdf) gives a counting bound for index three and finite computational exclusions for indices three through five.
2. [Explicit Effective Finiteness for Erdős Problem #699](erdos699-effective-finiteness/main.pdf) extends the analysis to all indices. Assuming a rational abc inequality at exponent 10/9 and the index reduction and rough-part estimates of van Doorn and Rocca, the paper bounds the row of every possible exception in terms of the abc constant. Substituting Alpöge’s announced constant gives an explicit finite search range. Whether that range contains any exceptions remains open. [LaTeX source](erdos699-effective-finiteness/main.tex) · [Exact checks of constants and exponents](erdos699-effective-finiteness/verify_constants.py) · [Dependencies and review status](erdos699-effective-finiteness/REVIEW.md)

## First paper and computational certificates

**Quantitative Bounds and Finiteness Results for Erdős Problem #699**  
Research preprint and offline certificates · v0.1 · 8 December 2026

Erdős and Szekeres asked whether, for every pair of indices `1 ≤ i < j ≤ n/2`, the binomial coefficients in columns `i` and `j` share a prime `p ≥ i`. This repository treats the original, non-strict threshold. A bad pair at index three has no common odd prime.

[Read the preprint (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Reproduce the computations](docs/REPRODUCING.md)

| Status | Result in this release |
|---|---|
| Unconditional mathematical argument | The number of bad **pairs** at index three through row X is Oε(X^(15/79 + ε)). Section 3 includes the component count after determinant vanishing. |
| Unconditional arithmetic | Two primitive additive triples attached to a hypothetical cubic exception satisfy the height and radical inequalities of Proposition 4.1. Their limiting quality lower bound is 1 + (√30 − 3)/21. |
| Unconditional finite computation | No exceptions through 2^64 at index three or through 2^1024 at indices four and five. The proofs use known row restrictions and exact local divisibilities. |
| Ordinary rational abc | Existence of a constant K at exponent 10/9 implies finiteness at index three. Every bad pair satisfies n·gcd(n,j)^48 < 2^900 K^69. |
| Explicit rational abc | Substituting K = 2^(2^(2^186)) uses Alpöge's separate announced inequality. The released statement inspected for this version has a proof placeholder. |

These results leave the full problem, including the complete index-three exclusion, open in this project. The conditional upper bound far exceeds the verified search range. The table records claims and proofs in this preprint; independent human verification has not been documented.

## Reproduce

From the repository root, with Python 3.9 or newer:

    python verify.py

This checks the release manifest and runs the finite verifiers using only the standard library. Expected output is in [evidence/verification.txt](evidence/verification.txt). For a standard TeX Live installation, build the preprint with:

    cd paper
    latexmk -pdf main.tex

## Repository guide

- [Paper](paper/main.pdf) and [source](paper/main.tex) contain the theorem statements, proof details and cited mathematical inputs.
- [References and priority comparison](REFERENCES.md) identify published literature, manuscripts, public research records and third-party data.
- [Review record](docs/REVIEW.md) explains which earlier claims survived consolidation and which still need supporting proofs.
- [Reproduction notes](docs/REPRODUCING.md) distinguish exact numerical checks from mathematical assumptions. All retained scripts and data are under [certificates](certificates/).
- [Rights and attribution](NOTICE.md) cover the third-party curve table and the absence of a project-wide license grant.

For academic references to this draft, use the title above, the collective project label **Erdős 699 research project**, and version **0.1**. No named individual or institutional affiliation has been assigned to the author line.
