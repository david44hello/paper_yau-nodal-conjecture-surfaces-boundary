# Cryptographic Timestamp Proof — paper_yau-nodal-conjecture-surfaces-boundary (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_yau-nodal-conjecture-surfaces-boundary (v2)`
- **Proof Package Generated:** `2026-12-23 01:22:35 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e224103a3031ddf3089acb6864852c8f4f37a07708d7acdb293ce3ab61320090`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 01:22:28 UTC** (signed by DigiCert, serial `0x4704509456FC5DB8DB19D90FA22D5297`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 01:22 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `yau_nodal_conjecture_surfaces_boundary_v2.pdf` | 724,108 | `25511a23eba638e2e986ba3d32ca924def8886391f3dc9317f7ae7619679ee21` |
| `yau_nodal_conjecture_surfaces_boundary.tex` | 167,667 | `22da452c201943de9f2cb3489457287aabf739d14e2c96e82bf3fec0f8652ef0` |
| `source.zip` | 80,572 | `907824262e6611588c02cd2071cc99cf939214d46e7a00319672a1f6ce607f66` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e224103a3031ddf3089acb6864852c8f4f37a07708d7acdb293ce3ab61320090`) at **`2026-12-23 01:22:28 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `yau_nodal_conjecture_surfaces_boundary_v2.pdf.tsr` certifies `yau_nodal_conjecture_surfaces_boundary_v2.pdf` (SHA-256 `25511a23eba638e2e986ba3d32ca924def8886391f3dc9317f7ae7619679ee21`) at **`2026-12-23 01:22:28 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e224103a3031ddf3089acb6864852c8f4f37a07708d7acdb293ce3ab61320090`) — **Pending Bitcoin confirmation — submitted 2026-12-23 01:22 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `yau_nodal_conjecture_surfaces_boundary_v2.pdf.ots` certifies `yau_nodal_conjecture_surfaces_boundary_v2.pdf` (SHA-256 `25511a23eba638e2e986ba3d32ca924def8886391f3dc9317f7ae7619679ee21`) — **Pending Bitcoin confirmation — submitted 2026-12-23 01:22 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25548351
- **GitHub:** https://github.com/david44hello/paper_yau-nodal-conjecture-surfaces-boundary/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25548351`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_yau-nodal-conjecture-surfaces-boundary/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_yau-nodal-conjecture-surfaces-boundary`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_yau-nodal-conjecture-surfaces-boundary (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `yau_nodal_conjecture_surfaces_boundary_v2.pdf` and `yau_nodal_conjecture_surfaces_boundary_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
