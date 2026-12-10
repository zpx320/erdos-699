# Erdős 699

## Second paper · Effective finiteness for the full Erdős–Szekeres conjecture

| Manuscript version | Large-index argument | Paper and source |
|---|---|---|
| **Current · Draft 0.2** | Proves an explicit short-interval prime estimate without exhaustive prime-gap tables. | [PDF](erdos699-effective-finiteness/main.pdf) · [LaTeX](erdos699-effective-finiteness/main.tex) |
| **Earlier · Draft 0.1** | Uses the van Doorn–Rocca index reduction, which excludes indices ≥ 1476 and relies on computational estimates. | [PDF](https://github.com/zpx320/erdos-699/blob/v0.2/erdos699-effective-finiteness/main.pdf) · [LaTeX](https://github.com/zpx320/erdos-699/blob/v0.2/erdos699-effective-finiteness/main.tex) · [Release archive](https://github.com/zpx320/erdos-699/releases/tag/v0.2) |

**Under the stated hypotheses, the second paper proves effective finiteness for every admissible pair of indices in Erdős Problem #699.** A counterexample would be a row $n$ and indices $1 \le i < j \le n/2$ for which the two binomial coefficients share no prime divisor $p \ge i$. Assuming the rational $abc$ inequality with exponent $10/9$ and constant $K \ge 1$, and using the algebraic estimates of van Doorn and Rocca, every such counterexample satisfies

**n < max(2<sup>900</sup>K<sup>69</sup>, 2<sup>2<sup>113</sup></sup>K<sup>21</sup>, 2<sup>2<sup>2060</sup></sup>).**

Draft 0.2 proves this bound without exhaustive prime-gap tables, numerical prime-counting estimates or numerical verification of zeta zeros. Appendix A gives the sharper earlier bound for general K using numerical inputs. Substituting Alpöge’s announced explicit constant gives $n < 2^{900+69\cdot 2^{2^{186}}}$. Whether any exception occurs below that bound remains open.

[Constant checks](erdos699-effective-finiteness/verify_constants.py) · [Dependencies and review status](erdos699-effective-finiteness/REVIEW.md)

### Lean proof of the earlier manuscript (Draft 0.1)

The Lean theorem `Erdos699.OldDraft.full_row_bound` proves that every counterexample satisfies $n < \max(2^{900}K^{69}, 2^{400000}K^{21})$. Its inputs are the rational $abc$ inequality at exponent $10/9$ with constant $K$, and two results of van Doorn and Rocca supplied as hypotheses: the index reduction to $i \le 1475$ and the rough-part estimate. Lean derives the $i=3$ bound from the rational $abc$ input alone. Substituting the announced explicit $abc$ constant gives the numerical bound in `full_explicit_row_bound`. [Lean proof and theorem statements](lean/old-draft/Erdos699/OldDraft.lean)

To check the proof with the pinned Lean and mathlib versions, run from the repository root:

```sh
cd lean/old-draft
lake exe cache get
lake build Erdos699.OldDraft
```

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
