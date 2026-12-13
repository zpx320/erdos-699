# Explicit Effective Finiteness for Erdos Problem #699

Research note by zpx320, draft 0.2, revised 13 December 2026.

## Main result

OpenAI’s effective abc theorem and the algebraic estimates of van Doorn and Rocca give the following upper bound for every exceptional row, with K the abc multiplier at exponent 10/9.

```
n < max(2^900 K^69, 2^(2^113) K^21, 2^(2^2060)).
```

Write $T_0(t)=t$ and $T_{r+1}(t)=2^{T_r(t)}$. At $\varepsilon=1/9$, [OpenAI’s Theorem A](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf) gives $K=T_6(10^{16})$. The first term then dominates.

```
n < 2^(900 + 69 T_5(10^16)).
```

The main proof no longer uses the exhaustive prime-gap table, numerical prime-counting estimates, or numerical verification of zeta zeros. The proof uses an elementary prime-counting bound, the algebraic orbit-discriminant estimate, and a directly proved coarse short-interval estimate from classical zeta theory. No additional RH hypothesis is used. Appendix A recovers the previous, sharper general-K bound via published numerically assisted estimates; it is not an input to the main theorem.

## Files

- `main.pdf`: English preprint, draft 0.2.
- `main.tex`: full LaTeX source. Compile with `latexmk -pdf main.tex` or run `pdflatex main.tex` twice.
- `verify_constants.py`: optional Python 3 standard-library exact arithmetic checks; no search or enumeration is needed for the proof. Run `python -B verify_constants.py`.
- `verification.txt`: output of the script.
- `REVIEW.md`: external dependencies and independent audit checklist.
- `CHANGELOG.md`: changes from draft 0.1.
- `SHA256SUMS`: package checksums (`sha256sum -c SHA256SUMS`).

Whether an exception exists below the bound remains open. See [REVIEW.md](REVIEW.md) for the scope of independent review.
