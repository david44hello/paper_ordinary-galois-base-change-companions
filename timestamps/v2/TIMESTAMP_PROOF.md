# Cryptographic Timestamp Proof — paper_ordinary-galois-base-change-companions (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_ordinary-galois-base-change-companions (v2)`
- **Proof Package Generated:** `2026-12-23 11:32:51 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `2c65fc9072891c52ac1cffa07a3c7f0306fd42e4b5f481f3ecd8f97bd5da1873`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 11:32:50 UTC** (signed by DigiCert, serial `0xD828D594891F10C4DF221967CA8BEE01`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 11:32 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `ordinary_galois_base_change_companions_v2_frozen.pdf` | 523,745 | `9fc06beba8f222db608c164bc77f04ccd06cb5249e1fd47468e073144337b6b2` |
| `ordinary_galois_base_change_companions_v2.tex` | 86,493 | `27da8c076b1326b93f74f6c85a165dcb2a1e0823bbe7be8981504694c5ddfbc2` |
| `ordinary_galois_base_change_companions_v2_source.zip` | 29,534 | `3b81447a1636336b5ba097ba410704680c975d58da2725205f5f15ce73e917d3` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `2c65fc9072891c52ac1cffa07a3c7f0306fd42e4b5f481f3ecd8f97bd5da1873`) at **`2026-12-23 11:32:50 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `ordinary_galois_base_change_companions_v2_frozen.pdf.tsr` certifies `ordinary_galois_base_change_companions_v2_frozen.pdf` (SHA-256 `9fc06beba8f222db608c164bc77f04ccd06cb5249e1fd47468e073144337b6b2`) at **`2026-12-23 11:32:50 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `2c65fc9072891c52ac1cffa07a3c7f0306fd42e4b5f481f3ecd8f97bd5da1873`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:32 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `ordinary_galois_base_change_companions_v2_frozen.pdf.ots` certifies `ordinary_galois_base_change_companions_v2_frozen.pdf` (SHA-256 `9fc06beba8f222db608c164bc77f04ccd06cb5249e1fd47468e073144337b6b2`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:32 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25562890
- **GitHub:** https://github.com/david44hello/paper_ordinary-galois-base-change-companions/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25562890`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_ordinary-galois-base-change-companions/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_ordinary-galois-base-change-companions`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_ordinary-galois-base-change-companions (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `ordinary_galois_base_change_companions_v2_frozen.pdf` and `ordinary_galois_base_change_companions_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
