# Bollobás–Riordan's (2010) Crossing Conjecture Holds Without Symmetry for Site Percolation on All Periodic Planar Triangulations

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/TWDHJ.LXRFG  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25702097  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25639800

## Abstract

We establish uniform all-scales Euclidean Russo–Seymour–Welsh (RSW) box-crossing bounds in every orientation and aspect ratio for critical (p = 1/2) independent site percolation on arbitrary periodic planar triangulations T = (V, E, F) embedded with straight edges in ℂ, with no rotational or reflection symmetry assumed. This resolves Bollobás–Riordan's Conjecture 8.2 (2010) for all periodic planar triangulations. Our proof combines the large-rectangles theorem of Bollobás–Riordan with an exact finite-sphere circuit-component orthogonality identity and Bessel energy bound (yielding a uniform bound on the rectangle aspect ratio via the Sandwich Lemma and Green's theorem) followed by perpendicular-bridged staircase gluing. From all-scales Euclidean RSW we deduce infinite-volume orthogonality, the closed-sum energy tail θ(M) → 0, and the full suite of symmetry-free universal arm estimates: one-arm polynomial decay α₁(r, R) ≤ C(r/R)^c₁, the universal polychromatic five-arm exponent α₅(r, R) ≍ (r/R)², universal rotated half-plane two- and three-arm upper bounds α₂,BW(r, R) ≤ C(r/R) and α₃,BWB(r, R), α₃,WBW(r, R) ≤ C(r/R)² uniformly in the orientation φ ∈ [0, 2π), the strict multiscale alternating four-arm bound α₄(r, R) ≤ C(r/R)^(1+c₄), bulk and half-plane arm separation and quasi-multiplicativity, as well as the local planar near-return, mixed-color four-arm, and two-site gate lemmas required for scaling-limit analysis. All proofs are completely self-contained on published references.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_periodic_triangulations_rsw/tree/main/lean

Lean 4 (`v4.37.1`) checked proof of Theorem 1.1 of version 1 (`1` compared statement in `lean/RegistryChallenge.lean` proved in `lean/PercolationRSW/BufferedResult.lean`: `0` unconditional and `1` conditional on named external inputs), checked against its stated declaration via `lake comparator` and independently verified with `nanoda 0.4.32`. The three explicit inputs passed as theorem hypotheses—assumed rather than proved in this package—are: (1) `ColouringLR` (Bollobás–Riordan large-rectangles lower bounds for continuous black crossings in the auxiliary colouring, with stretch factor ρ giving crossing ratios ρm/n and ρn/m), (2) `ColouringCorrespondence` (local geometry of site and fixed faces from the colouring construction, including a finite uniform bound on the distance from site faces to their sites from finitely many translation orbits), and (3) `ReimerInequality` (Reimer's disjoint-occurrence inequality). Theorem 1.1 uses strict outer endpoint angles and increasing landing intervals with the same indexing at both ends. There are no custom Lean axioms (only Lean's three standard axioms) and no paper-specific proof steps assumed. General finite-cutoff versions of Propositions 2.16 and 2.17, infinite-volume orthogonality and the closed-sum tail, and separate local statements on mixed colours, near returns, and two-site gates are outside this formalization.

The [Lean README](lean/README.md) details the compared statement, hypotheses, and exclusions. The [claim map](lean/CLAIM_MAP.tsv) and [proof guide](lean/WHAT_TO_READ.md) index the individual declarations.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_periodic_triangulations_rsw/

## Contents

- `paper/rsw_periodic_triangulations_v2.pdf`: the paper (v2, 35 pages).
- `paper/rsw_periodic_triangulations_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `LICENSE`, `NOTICE`, `third_party/LICENSE-APACHE`: rights and third-party attribution.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 files and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–now. All rights reserved (see `LICENSE`).
- Third-party contribution: `lean/PercolationRSW/Menger.lean` (adapted from PaperLib) retains the Apache License 2.0 (see `NOTICE` and `third_party/LICENSE-APACHE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_periodic_triangulations_rsw/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_periodic_triangulations_rsw/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (286 files: lean/) | RFC 3161 (DigiCert): `2026-12-28 00:53:44 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-28 00:53 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_periodic_triangulations_rsw/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_periodic_triangulations_rsw/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 20:42:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981599** (`2026-12-25 21:15:04 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_periodic_triangulations_rsw/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_periodic_triangulations_rsw/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 02:20:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981927** (`2026-12-28 02:48:31 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
