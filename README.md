# Earth's Rotation Breaks the Dark-Matter Mass--Velocity Degeneracy

**Author:** Dave Goel (ORCID: 0009-0008-7568-1943)  
**Version:** `v1.12` (December 14, 2026)  
**Copyright:** All rights reserved.

## Contents

- `paper_S022_v1.12_e1820894.pdf` — Frozen standalone preprint PDF (24 pages, `v1.12`).
- `paper_S022_v1.12.tex` — Standalone LaTeX source reproducing `paper_S022_v1.12_e1820894.pdf` identically (`pdftotext` verified).
- `halo-identifiability-replay-v4.tar.gz` — Self-contained offline numerical reproducibility supplement (`12` verified files + `SHA256SUMS`), reproducing all coupled annual--daily moment cancellation, Keplerian nuisance, positive-threshold, detector kinematics, and Harish-Chandra / Haar orbital integral tables on CPU.
- `halo-deterministic-kl-supplement-v1.tar.gz` — Self-contained deterministic Poisson KL & merging-species supplement (`7` verified files + `SHA256SUMS`), reproducing the $b^{4K}$ minimax scaling wall and merging-species spectral checks on CPU.
- `SHA256SUMS.txt` — SHA-256 integrity checksums for all release artifacts.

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

- **GitHub (durable repository root):** https://github.com/david44hello/paper_dark-matter-rotation-identifiability
- **Zenodo (durable all-versions Concept DOI):** https://doi.org/10.5281/zenodo.25181465
- **Hexagon (durable unversioned URL):** https://hexagonmath.org/2612.01986 *(submitted, awaiting moderation)*
