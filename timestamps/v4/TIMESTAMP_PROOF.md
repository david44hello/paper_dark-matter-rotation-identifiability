# Cryptographic Timestamp Proof — paper_dark-matter-rotation-identifiability (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_dark-matter-rotation-identifiability (v4)`
- **Proof Package Generated:** `2026-12-22 15:40:33 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `327d7c4cb3fbfb1ece3b9ea6f4ad302014efedd0fb8f21be0c2f47cba3511b18`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 15:40:27 UTC** (signed by DigiCert, serial `0x16BE85DA98457BEE315CEB4830D30D78`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 15:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `dark_matter_rotation_identifiability_v4.pdf` | 656,067 | `d91410eb81b103d091976aa27983a5f1ce0698273569734040019d849e8352a1` |
| `dark_matter_rotation_identifiability_v4.tex` | 128,858 | `c5e49fde00e4d8402d50bccec3f1e2b80747ee264c2f8ca29671dfbf329243ff` |
| `dark_matter_rotation_identifiability_v4_source.zip` | 42,854 | `a2137f7a71420b9a2eea246b70e8932f54f64679ade3885d6172276ac31c7db1` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `327d7c4cb3fbfb1ece3b9ea6f4ad302014efedd0fb8f21be0c2f47cba3511b18`) at **`2026-12-22 15:40:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `dark_matter_rotation_identifiability_v4.pdf.tsr` certifies `dark_matter_rotation_identifiability_v4.pdf` (SHA-256 `d91410eb81b103d091976aa27983a5f1ce0698273569734040019d849e8352a1`) at **`2026-12-22 15:40:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `327d7c4cb3fbfb1ece3b9ea6f4ad302014efedd0fb8f21be0c2f47cba3511b18`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `dark_matter_rotation_identifiability_v4.pdf.ots` certifies `dark_matter_rotation_identifiability_v4.pdf` (SHA-256 `d91410eb81b103d091976aa27983a5f1ce0698273569734040019d849e8352a1`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25530620
- **GitHub:** https://github.com/david44hello/paper_dark-matter-rotation-identifiability/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25530620`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_dark-matter-rotation-identifiability/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_dark-matter-rotation-identifiability`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `dark_matter_rotation_identifiability_v4.pdf` and `dark_matter_rotation_identifiability_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
