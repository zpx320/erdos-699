# Reproducing v0.1

Use Python 3.9+ in ordinary mode, with assertions enabled. The command below resolves paths relative to itself, checks the SHA-256 of each distributed file named in the manifest, and runs the numerical checks as separate processes. No network, third-party Python packages, GPU, compiled extension or external factor database is needed.

    python verify.py

| Location under certificates/ | Computation |
|---|---|
| index3/verify.py and factors.json | Regenerates the complete row set in the cited sparse family, checks every factor and exponent using deterministic strong probable-prime testing in the certified 64-bit range, and rebuilds the CRT sieve. Also compares directly against binomial gcds for small rows. |
| index3/verify_i3_round18.py and build.py | Original factor-and-search implementation and generator. To regenerate in a disposable copy, install SymPy and run build.py in that directory. The stored result was generated with SymPy 1.14.0. Serialization is not a mathematical invariant. |
| index3/abc_triples.py | Given n and j, checks integrality, positivity and both identities, then prints the primitive triples if the predicates pass. This is not a test that n,j is bad. |
| index3/check_constants.py | Two exact integer comparisons for the elimination argument, including the d=1/34 threshold. Does not verify abc. |
| index45/verify_records.py and certificate.py | Verify all factor records and recursive witness maps. |
| index45/verify_699_i4.py, verify_699_i5.py and audit.py | Forward and reverse coarse CRT row enumerations, polynomial filters and local column filters. These scripts reuse a common mathematical reduction. |
| index45/small_cofactor.py | Ancillary check of bounded exponent residue classes, subject to the input ranges described in its original notes. |
| index45/check_curve_table.py | Ancillary exact rational maximum for 752 elliptic-curve records with good reduction outside {2,3}. The source table contains other prime sets as well. |
| historical/ | Original early scripts and the index-four/five witness generator. To regenerate those records, copy this directory elsewhere, create a round17 subdirectory, install SymPy, then run build_r17.py in the copy. |

The old certificate archive's SHA-256 was 4532c02e80bd9faa1ee1daa2eca96a25395c37bd250863f160b43f1f92da5d48. The two factor-data files and primary scripts were carried forward. A repository-wide manifest replaces the old archive layout. A fresh run from the extracted release is compared to evidence/verification.txt during packaging. The scripts do not exhaustively inspect every n below 2^1024: the mathematical reductions prove that the emitted finite row sets suffice.

## Paper

    cd paper
    latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex

The bibliography is embedded in main.tex. A standard distribution with pdfLaTeX, Latin Modern, AMS packages, microtype, booktabs, xcolor, geometry and hyperref suffices. Different TeX releases may produce bytewise different PDFs.
