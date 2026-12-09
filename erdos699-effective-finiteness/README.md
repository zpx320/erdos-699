# Explicit Effective Finiteness for Erdos Problem #699

Research note, draft 0.2, 10 December 2026. A continuation of the project's earlier repository `zpx320/erdos-699`. Author: zpx320.

## Main result

Assuming a rational abc inequality `H <= K R^(10/9)` with `K >= 1`, and the stated algebraic inputs of van Doorn and Rocca, every exceptional row satisfies

```
n < max(2^900 K^69, 2^(2^113) K^21, 2^(2^2060)).
```

At Alpoge's announced constant `K = 2^(2^(2^186))` this implies the same numerical bound as draft 0.1:

```
n < 2^(900 + 69 * 2^(2^186)).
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

The announced abc constant is sourced to a statement archive; the public statement archive is not itself a checked proof. The mathematical result is conditional effective finiteness, not exclusion of every exceptional triple. No independent audit of the entire mathematical proof has been completed. See REVIEW.md for unresolved dependency checks.
