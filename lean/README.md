<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000231](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000231&version=1).**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_dark-matter-rotation-identifiability/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Earth's Rotation Breaks the Dark-Matter Mass–Velocity Degeneracy

This folder proves Theorems 1 to 7, Proposition 1, Lemma 1 and the moment identity of Section 2 of the paper.

- **No hypothesis from the literature.** The orbital integral of Harish-Chandra for the odd orthogonal groups, the theory of the Poisson process that the bounds need, and the two-point method for lower bounds are proved here.
- **Narrower than the paper in two places:** the radial density in Theorem 5 is supported in the outer shell of Eq. (15). Theorem 4 (1) and Proposition 1 are stated for spectra at almost all phase pairs, not for a uniqueness set as in Theorem 1.
- **Not covered:** the numerical checks, the physical examples and the tables of Section 6, the examples that the paper lists after Eq. (7), and the remarks, except for the case `b = 0` of Remark 1.

All proofs use only Lean's three standard axioms. The one file with open proofs is `RegistryChallenge.lean`. It states the ten compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
