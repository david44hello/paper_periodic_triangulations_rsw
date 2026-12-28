# Reading the proof of Theorem 1.1

Dave Goel

An arm is a path of one colour across an annulus. The problem is to control the cost of placing several disjoint arms where we want them. At probability one half, the rectangle estimates provide a supply of short crossings at every sufficiently large scale. To use them we must first obtain bounds uniform over position, orientation and shape at any fixed positive aspect ratio.

## Statement and assumptions

[RegistryChallenge.lean](RegistryChallenge.lean) states the theorem with all definitions used in the comparison. The matching definitions are in [Statements.lean](PercolationRSW/Statements.lean). [BufferedResult.lean](PercolationRSW/BufferedResult.lean) proves `PercolationRSW.theorem_1_1_with_corridors`.

The input `T` specifies a straight-edge triangulation with a rank-two lattice of periods, oriented triangular faces and finitely many representative faces. A face has positive signed area, open triangles are disjoint and the closed triangles cover the plane. Each oriented edge occurs on a unique oriented face. No rotational or reflection invariance is required. Vertices and faces are countable. The formal data permit extra isolated vertices. They cannot occur on a walk with an edge. The law is the product of Bernoulli measures, one for each site. The critical parameter in this proof is fixed to one half.

The other inputs are as follows.

* `C` assigns a black subset of the plane to each site configuration. `ColouringLR T C` supplies [Bollobás and Riordan's large-rectangles estimate](https://doi.org/10.1007/978-3-642-14444-8_3) for this colouring. See [Definitions 6.1 and 6.2 and Theorem 6.3](https://arxiv.org/abs/1001.4674v2). For any fixed stretch factor ρ greater than one and sufficiently large base area mn, the two rectangles are centred at zero and share the same base lengths m and n and angle in [0, π). One side is stretched for the first rectangle and the other side for the second. Both continuous black crossing probabilities have a common positive lower bound. The side lengths may be required to exceed any given minimum. The angle and base ratio m/n may vary with area. The ratios in the crossing directions are ρm/n and ρn/m. A piecewise linear crossing as used in the source gives a continuous path in this event.
* `ColouringCorrespondence T C` supplies the local data of the site realization for that same `C`. See Sections 2 and 4, Figure 2.3, Lemma 4.2 and Lemma 5.10 of the same source. In the edge realization, a grey face represents a site and a fixed black face represents an edge. A grey face turns black exactly when its site is black. The black set is the union of the black site faces and the fixed black faces, including boundaries. The faces are closed and only finitely many meet a compact set. Faces in each family are pairwise disjoint. Distinct sites touching a common fixed face are adjacent. A positive finite bound controls site-face distances from the site and fixed-face diameters. The site-distance bound is a short application of periodicity. For a representative of each site-face orbit, add its diameter to the distance of one face point from its site. Translations preserve this bound, so the maximum over the representatives suffices. Lean takes that bound as part of the local data. Existence of the realization with these data and the preceding estimate for each triangulation is assumed.
* `ReimerInequality T halfParam` supplies [Reimer's inequality](https://doi.org/10.1017/S0963548399004113) at one half. See also [Nolin, equation (2.3)](https://doi.org/10.1214/EJP.v13-565). For any two events supported on a common finite set of sites, the probability of their occurrence with disjoint witnesses is at most the product of their probabilities. The events may be nonmonotone. Lean uses the bound in the estimates for disjoint arms.

All three mathematical assumptions are theorem parameters. None is an axiom declaration. The existence of the indicated colouring and the proof of the inequality are outside the proof.

## How the argument proceeds

1. **From the colouring to the graph.** [ColouringMeasurable](PercolationRSW/ColouringMeasurable.lean) bounds the set of sites relevant to each continuous crossing. A tiny path can remain in a fixed black face. [ColouringPath](PercolationRSW/ColouringPath.lean) shows that a compact connected black set spanning more than the diameter bound must touch a black site face at every fixed face it visits. Attach each such fixed face to the sites it touches along the set. [ColouringChain](PercolationRSW/ColouringChain.lean) supplies a walk in the resulting finite cover. Its endpoint sites are within twice the geometric bound of the ends of the path.
2. **Keeping the area.** [ColouringLR](PercolationRSW/ColouringLR.lean) uses auxiliary stretch 1.03ρ + 0.4 for requested stretch ρ. At ρ equal to 20 this gives 21. Take the auxiliary area to be the target area divided by 1.03² and multiply both side lengths by 1.03. Taking the auxiliary minimum length at least 100 times the geometric bound leaves room at both ends and across the transverse dimension. The first and last edges of the trimmed walk meet the two specified sides. This proves the vertex estimate `BollobasRiordanLR` used later.
3. **Removing the dependence on shape.** [FiniteOrthogonality](PercolationRSW/FiniteOrthogonality.lean) and [FiniteBessel](PercolationRSW/FiniteBessel.lean) bound the expected sum of squares for a planar patch of a finite spherical triangulation. [BoundedAspectRatio](PercolationRSW/BoundedAspectRatio.lean) combines this estimate with separation of circuits and the area identity to bound the aspect ratio of the base rectangles. [PlanarCrossings](PercolationRSW/PlanarCrossings.lean) joins translates in a staircase. The resulting crossing bounds hold at all sufficiently large scales for each fixed positive aspect ratio, uniformly in the centre and angle.
4. **Landing several arms.** [FlatEstimate](PercolationRSW/FlatEstimate.lean) controls simultaneous attempts to separate arms. [RouteCost](PercolationRSW/RouteCost.lean) and [OuterChargeMain](PercolationRSW/OuterChargeMain.lean) route the paths and recover the colour sequence. [MainResult](PercolationRSW/MainResult.lean) assembles this construction. Near the two terminal circles the paths are confined to their assigned sectors. [BufferedOne](PercolationRSW/BufferedOne.lean) handles a single arm by transverse connections. [BufferedShort](PercolationRSW/BufferedShort.lean) uses disjoint tubes for radii with ratio between 2 and 256. [BufferedLong](PercolationRSW/BufferedLong.lean) handles several arms on long annuli and obtains uniformity over all words of the given length.
5. **Splitting and extending.** [ArmGluing](PercolationRSW/ArmGluing.lean) compares an annulus with its two pieces. [SeparateExtensions](PercolationRSW/SeparateExtensions.lean) splits the doubly extended annulus at each old boundary for the lower bounds and splits the singly extended annuli for the upper bounds. This argument avoids assuming that cutting paths short preserves the order of their outer endpoints.
6. **Exponents.** Circuits on separated annuli give polynomial decay for a single arm. [FloodPay](PercolationRSW/FloodPay.lean) assembles the estimates for five arms and the half-plane bounds. [PortAssembly](PercolationRSW/PortAssembly.lean) gives the strict improvement over exponent one for alternating four arms.

## Reading the bounds

For the power bounds in the table, the arm probabilities are suprema over the centre, restricted to the boundary line for a half-plane. They equal one by definition when the two radii are equal. Write B for black and W for white. With sufficiently large inner radius r and outer radius R at least r, the bounds are as follows.

| Domain | Colour sequence | Estimate in powers of r/R |
|---|---|---|
| Plane | B or W | Upper bound with a positive exponent |
| Plane | BBWBW or WWBWB | Lower and upper bounds with exponent two |
| Plane | BWBW | Upper bound with exponent strictly greater than one |
| Rotated half-plane | BW or WB | Upper bound with exponent one |
| Rotated half-plane | BWB or WBW | Upper bound with exponent two |

The arm events require simple vertex-disjoint paths. Internal sites lie at distances at least r and less than R. The ordinary endpoint conditions allow adjacency to the inner disk and to the exterior of the outer disk. The order uses strictly increasing outer endpoint angles, with a cyclic shift of the word allowed in the plane. Half-plane paths use the open half-plane and linear order. The conventions exclude ties in those angles.

Each landing list consists of increasing intervals of angles between 0 and 2π in the plane, with a gap also between the last and first. No individual interval wraps around zero. The inner and outer lists use the same indexing. Every width and gap is at least the separation parameter for that list. This includes the cyclic gap in the plane. Half-plane intervals lie between 0 and π, with gaps of at least the same parameter from both boundary rays. No result here identifies independent cyclic relabellings of the two lists.

For j positive and each of the two separation parameters between zero and 1/(4j), take r sufficiently large and R at least 2r. The endpoint events in `CriticalArmSepQMStatement` test the prescribed arcs. The additional conclusion `BufferedSeparation` gives a positive fraction of the ordinary arm probability with a stronger requirement. For some δ positive, every vertex of each arm at distance at most (1 + δ)r stays in its inner sector and every vertex at distance at least (1 − δ)R stays in its outer sector. The arm starts strictly inside radius r and ends at or beyond R. The depth and comparison factor work for all words of length j, all admissible arcs, centres and orientations. The comparison for each single extension assumes r/2 sufficiently large. A split at any radius between 2r and R/2 gives quasi-multiplicativity at the same centre. The landing, extension and splitting comparisons hold at a common centre in both domains. For a half-plane this centre lies on its boundary. For splitting, one can fix both parameters at 1/(8j) and take the smallest lower factor, largest upper factor and largest threshold over the finitely many words of length j.

## Limits of the claim

The comparison covers the critical theorem. It makes no claim to prove every intermediate or additional result in Section 2. In particular, it leaves out the general finite-cutoff separation and five-arm results, infinite-volume orthogonality and the closed-sum tail. The general ordered-colour identity in [HexAndOrdered](PercolationRSW/HexAndOrdered.lean) presupposes selection and stability properties. [MainStatements](PercolationRSW/MainStatements.lean) contains a local near-return witness estimate with explicit hypotheses. It does not supply the inclusion from the rim event. [TwoSiteGates](PercolationRSW/TwoSiteGates.lean) proves a vertex cut. Its facing-arm argument takes opposite-colour connectivity as a hypothesis and its circuit implication needs a duality hypothesis. The separate mixed-colour four-arm statement is outside the comparison.

The comments above the compared theorem name all hypotheses. Other comments, including file introductions, give short descriptions and may omit hypotheses. What is proved is the Lean statement below the comment.

## Supporting results and cross-references

The paper’s full title is *Bollobás–Riordan’s (2010) Crossing Conjecture Holds Without Symmetry for Site Percolation on All Periodic Planar Triangulations*. The title in [Defs](PercolationRSW/Defs.lean) and several equation references differ from v1.

| Subject | In comments | In v1 | Lean declarations |
| --- | --- | --- | --- |
| Fourier coefficients | (2.2) | (2.3) | `pCoeff`, `qCoeff` |
| Displacement fields | (2.4) | (2.5) | `Ufield`, `Qfield`, `Vfield` |
| [Finite Bessel identities](PercolationRSW/FiniteBessel.lean), in order | (2.5)–(2.8) | (2.6)–(2.9) | `finite_bessel_U`, `finite_bessel_Q`, `finite_bessel_UQ`, `finite_bessel_V` |
| Lower bound on P(E₁ ∩ E₂) | (2.9) | (2.12) | `bounded_aspect_ratio_step1` |
| Bounds on the rectangle dimensions | (2.10) | (2.16) | `rsw_scale_window`, also used in `PlanarCrossings` |
| Microscopic densities | (2.11) | (2.18) | `Ap`, `Aq`, `Apq` |
| Expectation bounds in Proposition 2.18 | (2.14) | (2.26), first inequality of (2.27) | `garban_step1_diff_bound`, `garban_step1` |

The identity `Ap − Aq = √3` follows immediately after (2.18). See `PeriodicTriangulation.Ap_sub_Aq` in [TriangleArea](PercolationRSW/TriangleArea.lean).

### Crossings and expectations

* In [AllScalesRSW](PercolationRSW/AllScalesRSW.lean), `finset_pow_le_prod` bounds a finite product. The comment above it describes `bounded_aspect_ratio_step1`, which gives the lower bound c⁸ using independence on disjoint supports.
* In [PlanarCrossings](PercolationRSW/PlanarCrossings.lean), `overlapping_rect_crossings_share_vertex` also covers two transverse crossings of the same rectangle. There is no separate `rect_crossings_share_vertex`.
* For events depending on finitely many sites, [HarrisFKG](PercolationRSW/HarrisFKG.lean) reduces probabilities to finite sums in `infinitePi_bernoulli_real_eq_finBoolProb`. It proves colour symmetry at one half in `critMeasure_flip_eq` and lattice translation invariance in `percMeasure_shift_eq`.
* [ThetaSubgraph](PercolationRSW/ThetaSubgraph.lean) supplies `ThetaCtx.both_circuits_sum_zero` for the proof of `PercolationRSW.innerZ_off_diag` in [FiniteOrthogonality](PercolationRSW/FiniteOrthogonality.lean).
* In [ArmsAndPlugs](PercolationRSW/ArmsAndPlugs.lean), `garban_step1_choice_of_delta` chooses δ to make the error factor at most ¼. [GarbanPivotal](PercolationRSW/GarbanPivotal.lean) proves the expectation bounds. For (2.27), `garban_step1` assumes each error is at most P(Fⱼ)/4.

### The sign in Green’s theorem

In [TriangleGreen](PercolationRSW/TriangleGreen.lean), the region covers the lower strip and misses the upper one. Hence `exact_green_area_integral_eq_m` gives **+m** for the area integral of ∂f/∂y. The minus sign comes from `triangle_green_re`, whose full proof spans [lines 626–787](PercolationRSW/TriangleGreen.lean#L626-L787). After interior edges cancel in `sum_boundary_edgeLineInt_eq_neg_sum_area`, the real part of the rotated boundary integral is **−m**, as in (2.14).

Item 4 in the introduction to `TriangleGreen` lists three names that have no declarations. In [BoundedAspectRatio](PercolationRSW/BoundedAspectRatio.lean), `bounded_aspect_ratio_axis_aligned` records the two values as `harea_m` and `hG_re`. It uses `Vfield_eq_sum_bdrySpokes` and `edge_discretization_error_bound` from `TriangleGreen` to bound the field norm from below.

### Rims, spherical completion and arms

[RimsAndSandwich](PercolationRSW/RimsAndSandwich.lean) proves polygon cancellation (`closed_polygon_edge_sum_zero`) and the isolated-edge formulas of Lemma 2.7(2) (`isolated_edge_Vfield`, `isolated_edge_Vfield_const_one`). [MainStatements](PercolationRSW/MainStatements.lean) defines `NoRightBypassStatement` and `SandwichLemmaStatement` for Lemmas 2.8 and 2.9. These definitions supply no proofs.

For Lemma 2.10, [PolygonWinding](PercolationRSW/PolygonWinding.lean) proves `windingSum_eq_zero_or_two_pi`. In [SphericalCompletion](PercolationRSW/SphericalCompletion.lean), see `exact_boundary_interiorFaces`, `interiorFaces_disk_properties`, `exists_annulus_ccw_cycle` and `coneCycleToSphere` for the steps leading to `spherical_completion`.

In [PlanarGeometry](PercolationRSW/PlanarGeometry.lean), `one_arm_decay_from_annulus_circuits` gives (2.17) from circuit bounds. Then `as_no_infinite_cluster_of_one_arm` rules out infinite monochromatic clusters almost surely. Proposition 2.14(1) also excludes infinite occupied dual walls. That conclusion lies outside these two results.

For Lemma 2.23, `thm_lem_2_23_near_return_witness` in `MainStatements` assumes Reimer’s inequality at one half, all-scales RSW and `CriticalFiveArmStatement`. It proves `NearReturnWitnessStatement` by combining `dependsOnFinset_nearReturnWitness` with `near_return_witness_bound`. For r₀ ≤ s < S, `nearReturnWitness` depends only on sites in the closed ball of radius S centred at x and satisfies (2.31).

The separate definition `NearReturnStatement` adds the inclusion of `rimNearReturnEvent` in the witness. This inclusion remains unproved here. The Lean rim event concerns T alone. The paper also covers rims in finite simple spherical triangulations agreeing with T on B(x, 2S).

## Checks and credit

[PrintAxioms.lean](PrintAxioms.lean) prints the type and axiom dependencies of the proved declaration. The challenge has one intentionally open proof. [RegistrySolution.lean](RegistrySolution.lean) imports the proof and [comparator.json](comparator.json) requests one comparison with only Lean's three standard axioms allowed. Comparator checks the Lean statement and its definitions. The comparison with the paper requires reading the two statements. See the [verification commands](README.md#how-to-verify).

Mathlib provides the product measures, graph walks, complex geometry, compactness and connectedness results. The adapted proof of Menger's theorem credits the PaperLib contributors in [Menger.lean](PercolationRSW/Menger.lean). See [NOTICE](../NOTICE) for attribution and the [license](../third_party/LICENSE-APACHE).

Copyright (C) Dave Goel 2026–now. Dave Goel's material in this package is available under [CC-BY-NC-SA-4.0](../LICENSE).
