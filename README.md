# Earth's Rotation Breaks the Dark-Matter Mass–Velocity Degeneracy

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (First version: December 13, 2026; This version: December 20, 2026 — Page-1 Lean verification summary update, mathematics and Lean source unchanged)  
**Copyright:** Copyright © Dave Goel 2026–now. All rights reserved.

## Contents

- `dark_matter_rotation_identifiability_v3.pdf` — Frozen standalone preprint PDF (`25` pages, `v3`; MD5 `7630633cddb892e7345cd48a7edcce25`).
- `dark_matter_rotation_identifiability_v3.tex` — Standalone LaTeX source (`v3`; MD5 `1af69037f4b29cae7a58488052e3a870`).
- `halo-identifiability-replay-v4.tar.gz` — Self-contained offline numerical reproducibility supplement (`12` verified files + `SHA256SUMS`), reproducing all coupled annual–daily moment cancellation, Keplerian nuisance, positive-threshold, detector kinematics, and Harish-Chandra / Haar orbital integral tables on CPU.
- `halo-deterministic-kl-supplement-v1.tar.gz` — Self-contained deterministic Poisson KL & merging-species supplement (`7` verified files + `SHA256SUMS`), reproducing the `b^{4K}` minimax scaling wall and merging-species spectral checks on CPU.
- `SHA256SUMS.txt` — SHA-256 integrity checksums for all `v3` release artifacts.

## Lean 4 Formalization

These results are verified in Lean 4 using only Lean's three standard axioms, checked with `lake comparator` using `nanoda 0.4.32` (zero custom axioms; strictly `[propext, Classical.choice, Quot.sound]`):

- **Lean 4 source (`v2.01`):** [`tree/v2.01/lean`](https://github.com/david44hello/paper_dark-matter-rotation-identifiability/tree/v2.01/lean) (annotated tag `v2.01`, commit `64199f0d`, `lean` tree `273ad43b`, Apache License 2.0) — the full 10-target library proves unconditionally all mathematical results stated in the Abstract (Theorems 1–7, Proposition 1, and Lemma 1, including general phase density and efficiency `(p, A)` minimax rates). A separate narrower comparison wrapper (`RegistryChallenge` on tag `v2.01`, `p = A = 1`) covers a subset of these theorems, and the numerical checks of Section 6 lie outside the formalization.

## Reproducing All Numerical Verifications Offline

### 1. Core Replay Archive (`halo-identifiability-replay-v4.tar.gz`)

```sh
mkdir halo-replay && tar -xzf halo-identifiability-replay-v4.tar.gz -C halo-replay
cd halo-replay
sha256sum -c SHA256SUMS
python3 replay.py
```

### 2. Deterministic KL & Merging-Species Supplement (`halo-deterministic-kl-supplement-v1.tar.gz`)

```sh
tar -xzf halo-deterministic-kl-supplement-v1.tar.gz
cd deterministic-replay
sha256sum -c SHA256SUMS
python3 replay.py
```

Both archives run entirely offline on standard CPU with no network access required.

## Links

- **GitHub (`v3` release tag):** https://github.com/david44hello/paper_dark-matter-rotation-identifiability/tree/v3
- **Zenodo (`v3`):** https://doi.org/10.5281/zenodo.25454525 · **Zenodo (`v2`):** https://doi.org/10.5281/zenodo.25349553 · **Zenodo (`v1`):** https://doi.org/10.5281/zenodo.25181466 · **Zenodo (all versions):** https://doi.org/10.5281/zenodo.25181465
- **Hexagon Math:** https://hexagonmath.org/2612.01986

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (33 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 16:11:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980952** (`2026-12-20 16:21:22 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
