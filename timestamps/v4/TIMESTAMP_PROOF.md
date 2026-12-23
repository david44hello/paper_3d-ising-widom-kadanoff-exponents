# Cryptographic Timestamp Proof — paper_3d-ising-widom-kadanoff-exponents (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-ising-widom-kadanoff-exponents (v4)`
- **Proof Package Generated:** `2026-12-23 01:36:43 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `89a360b20333c85e93b15edb074e0e87d219929966afa560987a4e6f4091a26f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 01:36:36 UTC** (signed by DigiCert, serial `0x55F485AA779B0C4283004BA5C47A6B21`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 01:36 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_ising_widom_kadanoff_exponents_v4.pdf` | 920,027 | `b18941bdfe4d10ecabfa1cb7004884104524ff58063811af8cc97e8f4ab8cf78` |
| `3d_ising_widom_kadanoff_exponents_v4_source.zip` | 90,762 | `b3ed5328c3fc4eb004ddb640077e154d084459bbae49aab50c48d708766db18c` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `89a360b20333c85e93b15edb074e0e87d219929966afa560987a4e6f4091a26f`) at **`2026-12-23 01:36:36 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_ising_widom_kadanoff_exponents_v4.pdf.tsr` certifies `3d_ising_widom_kadanoff_exponents_v4.pdf` (SHA-256 `b18941bdfe4d10ecabfa1cb7004884104524ff58063811af8cc97e8f4ab8cf78`) at **`2026-12-23 01:36:36 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `89a360b20333c85e93b15edb074e0e87d219929966afa560987a4e6f4091a26f`) — **Pending Bitcoin confirmation — submitted 2026-12-23 01:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_ising_widom_kadanoff_exponents_v4.pdf.ots` certifies `3d_ising_widom_kadanoff_exponents_v4.pdf` (SHA-256 `b18941bdfe4d10ecabfa1cb7004884104524ff58063811af8cc97e8f4ab8cf78`) — **Pending Bitcoin confirmation — submitted 2026-12-23 01:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25548470
- **GitHub:** https://github.com/david44hello/paper_3d-ising-widom-kadanoff-exponents/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25548470`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-ising-widom-kadanoff-exponents/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-ising-widom-kadanoff-exponents`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_ising_widom_kadanoff_exponents_v4.pdf` and `3d_ising_widom_kadanoff_exponents_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
