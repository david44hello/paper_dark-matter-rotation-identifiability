# Earth's Rotation Breaks the Dark-Matter Mass–Velocity Degeneracy

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** v5
**Permanent record:** https://mathpreprints.org/WENTA.GSOTA
**Zenodo DOI (v5):** https://doi.org/10.5281/zenodo.25549538
**Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25181465
**Hexagon preprint:** https://hexagonmath.org/2612.01986
**Timestamp proofs:** https://github.com/david44hello/paper_dark-matter-rotation-identifiability/tree/main/timestamps

[Read the v5 paper](dark_matter_rotation_identifiability_v5.pdf) · [v5 LaTeX source](dark_matter_rotation_identifiability_v5.tex)

## Abstract

What can one nondirectional nuclear-recoil detector determine about dark matter when masses, species count, 3D velocity laws, and backgrounds are unknown? While a single time-integrated spectrum admits exact mass-velocity rescaling, we prove that joint energy-time resolution across Earth's coupled annual (a) and daily (b) cycles transforms identifiability and statistical limits. Top mixed annual-daily moments cancel all velocity laws identically, recovering the mass marginal for arbitrary compact mixtures and separating all K masses, individual 3D velocity laws, and stationary or additive periodic solar-day backgrounds on circular and Keplerian orbits. Unrestricted continuous joint measures are identifiable iff the velocity locus avoids every proper real algebraic surface, with explicit order-2D annihilators, sharp minimal order N_min=8, and a fixed-marginal fiber dichotomy. For T>0, threshold-annihilating kernels recover always-visible populations while Chebyshev kernels recover crossing species above lambda>T/(4C). Moment estimators and orthogonal Harish-Chandra integrals yield matching minimax rates Theta(min(1, n^{-1/2}b^{-2K})) (n ~ b^{-4K}) and Theta(min(1, (n^{-1/2}b^{-2K})^{1/(2K-1)})) in W_1 distance.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_dark-matter-rotation-identifiability/tree/main/lean (the main theorems are checked with lake comparator using nanoda 0.4.32). All numbered results of the paper (Theorems 1 to 7, Proposition 1 and Lemma 1) and the moment identity of Section 2, Eq. (1), are proved in Lean, with no step of this paper and no result of the literature assumed. This includes the orbital integral of Harish-Chandra for SO(2N+1) and the lower bounds for the Poisson experiment. Lean is narrower than the paper in two places: Theorem 5 is stated for radial densities with support in the outer shell of Eq. (15), where the paper has every radial density with compact support, and Theorem 4 (1) and Proposition 1 are stated for spectra at almost all phase pairs, not for a uniqueness set as in Theorem 1. Not formalized: that the perturbations of Theorem 3 can be added to a positive density, the remarks, except for the case without a daily cycle in Remark 1, the examples listed after Eq. (7), and the numerical checks, the physical examples and the tables of Section 6.

Theorem numbers as in version 5 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000231&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_dark-matter-rotation-identifiability/

## Reproducing All Numerical Verifications Offline

Both archives stay with version 3 of the paper, at the tag [`v3`](https://github.com/david44hello/paper_dark-matter-rotation-identifiability/tree/v3) and on Zenodo: https://doi.org/10.5281/zenodo.25454525 .

- `halo-identifiability-replay-v4.tar.gz` — Self-contained offline numerical reproducibility supplement.
- `halo-deterministic-kl-supplement-v1.tar.gz` — Self-contained deterministic Poisson KL and merging-species supplement.

## License

- **Manuscript, LaTeX source, and supplements:** All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (33 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 16:11:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980952** (`2026-12-20 16:21:22 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 15:40:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981189** (`2026-12-22 15:48:42 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:47:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
