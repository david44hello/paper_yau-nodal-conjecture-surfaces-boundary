# Cryptographic Timestamp Proof — paper_yau-nodal-conjecture-surfaces-boundary (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_yau-nodal-conjecture-surfaces-boundary (v3)`
- **Proof Package Generated:** `2026-12-24 04:42:22 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `063124804372c52cc1d9579adeb2131f02193e15d3e565a49f30f806acc0c443`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 04:42:12 UTC** (signed by DigiCert, serial `0x3023091EDC6AC2EFA9AF53C0475979CB`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981394 at 2026-12-24 04:56:01 UTC** (block hash `00000000000000000001f2cb93f06db41198bf63f5c566388cdc0786e625f829`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `yau_nodal_conjecture_surfaces_boundary_v3.pdf` | 744,101 | `1a4705d4d57c922d4763a1b2641fd99bb7571256c0138bf313d1128ef88c807d` |
| `yau_nodal_conjecture_surfaces_boundary_v3.tex` | 167,010 | `c4c65fd025463b65d8d3ab7b6e766857eebd34c69d9a3e46f4494a48613c217b` |
| `yau_nodal_conjecture_surfaces_boundary_v3_source.zip` | 80,310 | `e87106bd996f418896fbb7719149370e9af6339883ae543a788ae1486bafef33` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `063124804372c52cc1d9579adeb2131f02193e15d3e565a49f30f806acc0c443`) at **`2026-12-24 04:42:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `yau_nodal_conjecture_surfaces_boundary_v3.pdf.tsr` certifies `yau_nodal_conjecture_surfaces_boundary_v3.pdf` (SHA-256 `1a4705d4d57c922d4763a1b2641fd99bb7571256c0138bf313d1128ef88c807d`) at **`2026-12-24 04:42:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `063124804372c52cc1d9579adeb2131f02193e15d3e565a49f30f806acc0c443`) — **Confirmed in Bitcoin block #981394 at `2026-12-24 04:56:01 UTC`** (block `00000000000000000001f2cb93f06db41198bf63f5c566388cdc0786e625f829`).
- **OpenTimestamps (`.ots`):** `yau_nodal_conjecture_surfaces_boundary_v3.pdf.ots` certifies `yau_nodal_conjecture_surfaces_boundary_v3.pdf` (SHA-256 `1a4705d4d57c922d4763a1b2641fd99bb7571256c0138bf313d1128ef88c807d`) — **Confirmed in Bitcoin block #981394 at `2026-12-24 04:56:01 UTC`** (block `00000000000000000001f2cb93f06db41198bf63f5c566388cdc0786e625f829`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25578934
- **GitHub:** https://github.com/david44hello/paper_yau-nodal-conjecture-surfaces-boundary/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25578934`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_yau-nodal-conjecture-surfaces-boundary/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_yau-nodal-conjecture-surfaces-boundary`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `yau_nodal_conjecture_surfaces_boundary_v3.pdf` and `yau_nodal_conjecture_surfaces_boundary_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
