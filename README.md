# Earth's Rotation Breaks the Dark-Matter Mass–Velocity Degeneracy

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** v5
**Permanent record:** https://mathpreprints.org/WENTA.GSOTA
**Zenodo DOI (v4):** https://doi.org/10.5281/zenodo.25549538
**Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25181465
**Hexagon preprint:** https://hexagonmath.org/2612.01986
**Timestamp proofs:** https://github.com/david44hello/paper_dark-matter-rotation-identifiability/tree/main/timestamps

[Read the v4 paper](dark_matter_rotation_identifiability_v5.pdf) · [v4 LaTeX source](dark_matter_rotation_identifiability_v5.tex)

## Abstract

What can one nondirectional nuclear-recoil detector determine about dark matter when masses, species count, 3D velocity laws, and backgrounds are unknown? While a single time-integrated spectrum admits exact mass-velocity rescaling, we prove that joint energy-time resolution across Earth's coupled annual (a) and daily (b) cycles transforms identifiability and statistical limits. Top mixed annual-daily moments cancel all velocity laws identically, recovering the mass marginal for arbitrary compact mixtures and separating all K masses, individual 3D velocity laws, and stationary or additive periodic solar-day backgrounds on circular and Keplerian orbits. Unrestricted continuous joint measures are identifiable iff the velocity locus avoids every proper real algebraic surface, with explicit order-2D annihilators, sharp minimal order N_min=8, and a fixed-marginal fiber dichotomy. For T>0, threshold-annihilating kernels recover always-visible populations while Chebyshev kernels recover crossing species above lambda>T/(4C). Moment estimators and orthogonal Harish-Chandra integrals yield matching minimax rates Theta(min(1, n^{-1/2}b^{-2K})) (n ~ b^{-4K}) and Theta(min(1, (n^{-1/2}b^{-2K})^{1/(2K-1)})) in W_1 distance.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_dark-matter-rotation-identifiability/tree/v2.01/lean — all 10 statements (the mass-lambda bijection and moment identity of Section 2, finite-mixture and arbitrary compact-mixture identification in Theorem 1, periodic-background separation and Keplerian projection bounds in Theorem 2, the algebraic-surface dichotomy, explicit order-2D annihilators, sharp minimal order N_min = 8, quartic ideal, and three-cycle escape in Theorem 3, the fiber dichotomy in Proposition 1, always-visible and threshold-crossing recovery and the hidden-origin barrier in Theorem 4, the SO(2N+1) Harish-Chandra orbital integral in Lemma 1, the halo pairs in Theorem 5 (for eta supported in the outer shell), and the matching minimax rates for general phase density and efficiency (p, A) in Theorems 6 and 7) are proved unconditionally using only Lean's three standard axioms (`lake comparator` with `nanoda` 0.4.32 was run on one combined statement, `RegistryChallenge`, which takes p = A = 1 and omits some of these results, among them the order-2D annihilators, N_min = 8, and always-visible recovery; the numerical checks of Section 6 lie outside the formalization).

## Reproducing All Numerical Verifications Offline

- `halo-identifiability-replay-v4.tar.gz` — Self-contained offline numerical reproducibility supplement.
- `halo-deterministic-kl-supplement-v1.tar.gz` — Self-contained deterministic Poisson KL and merging-species supplement.

## License

- **Manuscript, LaTeX source, and supplements:** All rights reserved.
- **Lean 4 formalization (`lean/` on tag `v2.01`):** Licensed under the Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (33 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 16:11:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980952** (`2026-12-20 16:21:22 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 15:40:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981189** (`2026-12-22 15:48:42 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:47:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
