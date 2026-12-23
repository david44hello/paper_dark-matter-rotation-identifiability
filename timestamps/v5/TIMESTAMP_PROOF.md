# Cryptographic Timestamp Proof — paper_dark-matter-rotation-identifiability (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_dark-matter-rotation-identifiability (v5)`
- **Proof Package Generated:** `2026-12-23 02:47:18 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `935688b29c9f401664df9130aadb8a5165c6d30029cc314ae4a9cad1a5b188c9`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:47:12 UTC** (signed by DigiCert, serial `0x18AFD630C059FD49A4F1EE45C7836442`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:47 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `dark_matter_rotation_identifiability_v5.pdf` | 656,212 | `c404663f506f3ea526bb21b320c472b57b86fa0538891de3e5f3fad84f414845` |
| `dark_matter_rotation_identifiability_v5.tex` | 129,090 | `bf9f041d56776bd80ccaf4da40ffd5c7c647dfa9e9460c05047655efe95f09bb` |
| `dark_matter_rotation_identifiability_v5_source.zip` | 42,889 | `f21f30ccae969393eea1f784defd1b578de40e3c2263c4999868548d6c07b63f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `935688b29c9f401664df9130aadb8a5165c6d30029cc314ae4a9cad1a5b188c9`) at **`2026-12-23 02:47:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `dark_matter_rotation_identifiability_v5.pdf.tsr` certifies `dark_matter_rotation_identifiability_v5.pdf` (SHA-256 `c404663f506f3ea526bb21b320c472b57b86fa0538891de3e5f3fad84f414845`) at **`2026-12-23 02:47:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `935688b29c9f401664df9130aadb8a5165c6d30029cc314ae4a9cad1a5b188c9`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:47 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `dark_matter_rotation_identifiability_v5.pdf.ots` certifies `dark_matter_rotation_identifiability_v5.pdf` (SHA-256 `c404663f506f3ea526bb21b320c472b57b86fa0538891de3e5f3fad84f414845`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:47 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549538
- **GitHub:** https://github.com/david44hello/paper_dark-matter-rotation-identifiability/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549538`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_dark-matter-rotation-identifiability/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_dark-matter-rotation-identifiability`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `dark_matter_rotation_identifiability_v5.pdf` and `dark_matter_rotation_identifiability_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
