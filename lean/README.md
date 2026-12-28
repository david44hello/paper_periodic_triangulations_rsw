<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers, Lean 4 and nanoda. Statements compared with Comparator.**

The formalized main theorem is proved given cited results from the literature and the local cell data listed below. There are zero custom Lean axioms.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | The kernel checked the proof. | Passed |
| nanoda | An independent proof checker agreed with Lean. | Passed |
| Comparator | The proved theorem matches its stated Lean declaration. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_periodic_triangulations_rsw/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

Theorem 1.1 follows from explicit inputs. Lean does not prove the existence of the auxiliary colouring with the stated properties or Reimer's inequality.

# Bollobás–Riordan's (2010) Crossing Conjecture Holds Without Symmetry for Site Percolation on All Periodic Planar Triangulations

Dave Goel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_periodic_triangulations_rsw).

## Scope

The comparison covers **Theorem 1.1** under the angular conventions and assumptions below. There is one conditional result and no unconditional result in the comparison. The proof and its [statement](RegistryChallenge.lean) use independent, equally likely black and white colours on the sites of a periodic planar triangulation. The triangulation need have no rotational or reflection symmetry.

* For every positive aspect ratio, the probability of a black crossing stays uniformly away from zero and one above a suitable scale. The bounds hold for every centre and orientation, and for white crossings too.
* The theorem gives polynomial one-arm decay, two-sided five-arm bounds with exponent two and an alternating four-arm upper bound with exponent strictly greater than one. In every rotated half-plane it gives the two-arm and three-arm upper bounds with powers one and two, respectively. The guide specifies the colour sequences.
* For every nonempty colour sequence in either domain, it gives arm separation, extension at either end and quasi-multiplicativity at sufficiently large inner radius r and outer radius R at least 2r. Separation includes control within two terminal bands of positive relative depth.

The proof reads arms in strict angular order at their last vertices. In the plane the colours may shift cyclically. In a half-plane their order is linear. Both lists of landing arcs use increasing angular intervals in a single chart, with the same arm indexing at both ends. The parameter for each list is a lower bound on every width and gap, including the cyclic gap in the plane and the gaps from the boundary rays in a half-plane. The formalization does not identify this convention with an alternative ordering for collinear endpoints or with intervals crossing the angular cut.

The scope is the critical theorem. It excludes the general finite-cutoff versions of Propositions 2.16 and 2.17, infinite-volume orthogonality and the closed-sum tail, and the separate local statements on mixed colours, near returns and two-site gates. The library proves some ingredients of those results. See the [proof guide](WHAT_TO_READ.md) for their boundaries.

## Inputs

The [proof](PercolationRSW/BufferedResult.lean) has three mathematical hypotheses besides the triangulation and the choice of an auxiliary black set for each site configuration.

1. `ColouringLR` supplies the large-rectangles lower bounds of [Bollobás and Riordan](https://doi.org/10.1007/978-3-642-14444-8_3) for continuous black crossings in that colouring. The parameter ρ stretches one side of a base rectangle of variable shape. The two ratios in the crossing directions are ρm/n and ρn/m.
2. `ColouringCorrespondence` supplies the local geometry of the same site and fixed faces from the colouring construction. This includes a finite uniform bound on the distance from points of a site face to its site. The bound is a short specialization using the finitely many face orbits, as explained in the guide. Lean proves the passage from the colouring to site crossings, including the change of scale in Proposition 2.11.
3. `ReimerInequality` supplies [Reimer's disjoint-occurrence inequality](https://doi.org/10.1017/S0963548399004113) for events supported on finitely many sites under the fair product measure.

The existence of an auxiliary colouring with both stated properties for each triangulation and the proof of Reimer's inequality are outside this formalization. All three inputs appear in the theorem type. The solution declares no custom axioms.

## How to verify

Install [Elan](https://github.com/leanprover/elan), Git, Bash and Python 3. In this directory run

```bash
bash scripts/check.sh
```

The project selects Lean 4.37.1 and Mathlib v4.37.1. The first run needs network access to fetch the pinned dependencies. The script checks the source files, builds the project and prints the theorem type and axiom report. Expect one intentional open proof in the challenge, only the three standard Lean axioms for the solution, and the final line `PASS Build, source scan and axiom audit.`

For the separate comparison, run the following on a system supporting Lake Comparator.

```bash
lake --no-cache comparator --config=comparator.json
```

The success message is `Your solution is okay!` The [claim map](CLAIM_MAP.tsv) names the compared declaration.

## Credit and rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).

The PaperLib contributors' proof in [Menger.lean](PercolationRSW/Menger.lean) retains its [Apache 2.0 license](../third_party/LICENSE-APACHE). The [notice](../NOTICE) describes the source and modifications. Mathlib supplies the underlying library.
