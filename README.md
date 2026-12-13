# Erdős 699

## Second paper · Effective finiteness for the full Erdős–Szekeres conjecture

| Manuscript version | Large-index argument | Paper and source |
|---|---|---|
| **Current · Draft 0.2** | Proves an explicit short-interval prime estimate without exhaustive prime-gap tables. | [PDF](erdos699-effective-finiteness/main.pdf) · [LaTeX](erdos699-effective-finiteness/main.tex) |
| **Earlier · Draft 0.1** | Uses the van Doorn–Rocca index reduction, which excludes indices ≥ 1476 and relies on computational estimates. | [PDF](https://github.com/zpx320/erdos-699/blob/v0.2/erdos699-effective-finiteness/main.pdf) · [LaTeX](https://github.com/zpx320/erdos-699/blob/v0.2/erdos699-effective-finiteness/main.tex) · [Release archive](https://github.com/zpx320/erdos-699/releases/tag/v0.2) |

**The second paper proves effective finiteness for every admissible pair of indices in Erdős Problem #699.** A counterexample consists of a row $n$ and indices $1 \le i < j \le n/2$ for which the two binomial coefficients share no prime divisor $p \ge i$. Combining OpenAI’s effective $abc$ theorem at exponent $10/9$ with the estimates of van Doorn and Rocca gives

**n < max(2<sup>900</sup>K<sup>69</sup>, 2<sup>2<sup>113</sup></sup>K<sup>21</sup>, 2<sup>2<sup>2060</sup></sup>).**

Write $T_0(t)=t$ and $T_{r+1}(t)=2^{T_r(t)}$. At $\varepsilon=1/9$, Theorem A gives $K=T_6(10^{16})$, so **every counterexample satisfies $n<2^{900+69T_5(10^{16})}$**. Whether any exception occurs below this bound remains open. [OpenAI, *The abc conjecture*, Theorem A](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf)

Draft 0.2 avoids exhaustive prime-gap tables, numerical prime-counting estimates and numerical verification of zeta zeros. Appendix A recovers the sharper earlier bound for general $K$ using numerical inputs.

[Constant checks](erdos699-effective-finiteness/verify_constants.py) · [Dependencies and review status](erdos699-effective-finiteness/REVIEW.md)

### Lean proof of the earlier manuscript (Draft 0.1)

The Lean theorem `Erdos699.OldDraft.full_row_bound` proves $n < \max(2^{900}K^{69}, 2^{400000}K^{21})$. The general power-of-two version is `full_power_row_bound`. The cubic proof uses only the rational $abc$ input.

`openAI_row_bound` derives $n<2^{900+69T_5(10^{16})}$ from Theorem A at $\varepsilon=1/9$ and the two van Doorn–Rocca results (the index reduction to $i\le1475$ and the rough-part estimate). These three results enter as external inputs. Lean handles both cases of the maximum in Theorem A, expressed in ninth powers, then applies `full_explicit_row_bound` with $K=T_6(10^{16})$. [Lean proof and theorem statements](lean/old-draft/Erdos699/OldDraft.lean)

To check the proof with the pinned Lean and mathlib versions, run from the repository root:

```sh
cd lean/old-draft
lake exe cache get
lake build Erdos699.OldDraft
```

## First paper and computational certificates

**Quantitative Bounds and Finiteness Results for Erdős Problem #699**  
Research preprint and offline certificates · v0.1 · revised 13 December 2026

Erdős and Szekeres asked whether, for every pair of indices `1 ≤ i < j ≤ n/2`, the binomial coefficients in columns `i` and `j` share a prime `p ≥ i`. This repository treats the original, non-strict threshold. A bad pair at index three has no common odd prime.

[Read the preprint (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Reproduce the computations](docs/REPRODUCING.md)

| Status | Result in this release |
|---|---|
| Counting argument | The number of bad **pairs** at index three through row X is Oε(X^(15/79 + ε)). Section 3 includes the component count after determinant vanishing. |
| Arithmetic | Two primitive additive triples attached to a hypothetical cubic exception satisfy the height and radical inequalities of Proposition 4.1. Their limiting quality lower bound is 1 + (√30 − 3)/21. |
| Finite computation | No exceptions through 2^64 at index three or through 2^1024 at indices four and five. The proofs use known row restrictions and exact local divisibilities. |
| Effective rational $abc$ | Every bad pair at index three satisfies $n\gcd(n,j)^{48}<2^{900}K^{69}$ with $K=T_6(10^{16})$ from OpenAI’s Theorem A. |

The explicit upper bound far exceeds the verified search range. The existence of exceptions beyond that range remains open.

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
- [Reproduction notes](docs/REPRODUCING.md) distinguish exact numerical checks from external theorems. All retained scripts and data are under [certificates](certificates/).
- [Rights and attribution](NOTICE.md) cover the third-party curve table and the absence of a project-wide license grant.

For academic references to this draft, use the title above, the collective project label **Erdős 699 research project**, and version **0.1**. No named individual or institutional affiliation has been assigned to the author line.
