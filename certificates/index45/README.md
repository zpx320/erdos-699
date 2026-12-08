# Index-four and index-five certificates

The runnable instructions, dependencies and historical scope are in [Reproducing v0.1](../../docs/REPRODUCING.md). The row enumeration and polynomial restrictions used in the main result are proved in Section 5 of the paper. The original source scripts and their factor data are retained. The original run log includes a checksum check for the previous archive layout; use the release-wide SHA256SUMS for this edition.

The optional small-cofactor calculation uses the previous round's analytic input log(n) < 10^6(3 + 2 log(9 min(M_0,M_t))) to motivate its bounded search. The code tests exponents between 600 and 40,000,000 and coefficients up to 30,000 using modular order lifting. Only the bounded modular calculation is reproduced here.

The complete von Känel–Matschke source table is included in this edition. Its third-party terms are in [NOTICE.md](../../NOTICE.md).
