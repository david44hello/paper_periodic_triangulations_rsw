-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SphericalCompletion
public import PercolationRSW.TriangleGreen
public import PercolationRSW.AllScalesRSW
public import PercolationRSW.InfiniteVolume

@[expose] public section

/-!
# Lemma 2.12, Theorem 2.13 (`AllScalesRSWStatement`), and Proposition 2.14(1) (`OneArmDecayStatement`)

The estimates follow from `BollobasRiordanLR T` for a periodic planar triangulation `T`.
1. **Euclidean Rotation Isometry** (`PeriodicTriangulation.rotate`): rotates `T` by `-θ`,
   preserving `V, G, F, triVerts, dMax, aMin, dLambda, critMeasure` and reducing Lemma 2.12 to
   the axis-aligned case `θ = 0` with `n ≤ m`.
2. **Lemma 2.12 (`lem:bounded-aspect-ratio`)**:
   - Step 1: Four inner black crossings (`6.2 m × n`, `m × 6.2 n`) and four outer white crossings
     (`12.2 m × n`, `m × 12.2 n`) on disjoint finite vertex sets `S₁, S₂` give `ℙ(E₁ ∩ E₂) ≥ c^8`
     and simple lex-max-CCW cycles `γ_in` (black) and `γ_out` (white).
   - Step 2: Inside `T_sph = coneCycleToSphere cyc_sph` (`R = 100 m`), taking `B_in` = black
     component of `γ_in`, `W_out` = component of `v_∞` in `T_sph.G \ B_in`, and
     `B_filled = V_sph \ W_out`, the occupied dual boundary `L = occupiedDualEdges B_filled` is a
     **single** simple dual circuit (`IsSimpleDualCircuit L`, proved via `even_subgraph_fiber_card`)
     whose interior component `C_faces` satisfies `T.interiorFaces γ_in ⊆ C_faces ⊆ T.interiorFaces γ_out`.
   - Step 3: `Vfield_eq_sum_bdrySpokes` + `sum_boundary_edgeLineInt_eq_neg_sum_area` +
     `exact_green_area_integral_eq_m` + `edge_discretization_error_bound` +
     `bounded_aspect_ratio_discretization` + `bounded_aspect_ratio_bessel_upper` +
     `bounded_aspect_ratio_conclusion` yield `m / n ≤ C₀(T, c)`.
3. **Theorem 2.13 / Theorem 1.1(1)** (`all_scales_rsw_of_br`):
   `BollobasRiordanLR T → AllScalesRSWStatement T`.
4. **Proposition 2.14(1)** (`one_arm_decay_of_rsw` / `one_arm_decay_of_br`):
   `AllScalesRSWStatement T → OneArmDecayStatement T` (`α₁(r, R) ≤ C (r / R)^{c₁}` for all
   `1 ≤ r ≤ R`), using concentric independent blocking `AnnulusCircuitEvent`s.
-/

namespace PercolationRSW

open scoped BigOperators Classical
open MeasureTheory ProbabilityTheory

/-! ### 1. Euclidean Rotation Isometry `PeriodicTriangulation.rotate` & Crossing Symmetries -/

private lemma triSignedArea_mul_exp (φ : ℝ) (v : Fin 3 → ℂ) :
    triSignedArea (fun j => Complex.exp (φ * Complex.I) * v j) = triSignedArea v := by
  have hexp : Complex.exp (φ * Complex.I) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsq : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  unfold triSignedArea
  rw [hexp]
  have h1 : (((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) * v 1 -
      ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) * v 0) =
      ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) * (v 1 - v 0) := by ring
  have h2 : (((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) * v 2 -
      ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) * v 0) =
      ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) * (v 2 - v 0) := by ring
  rw [h1, h2]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, one_mul, mul_one, sub_zero, add_zero]
  linear_combination ((v 1 - v 0).re * (v 2 - v 0).im - (v 1 - v 0).im * (v 2 - v 0).re) / 2 * hsq

private lemma triDiam_mul_exp (φ : ℝ) (v : Fin 3 → ℂ) :
    triDiam (fun j => Complex.exp (φ * Complex.I) * v j) = triDiam v := by
  have hnorm : ∀ z w : ℂ, ‖Complex.exp (φ * Complex.I) * z - Complex.exp (φ * Complex.I) * w‖ = ‖z - w‖ := by
    intro z w
    rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  unfold triDiam
  rw [hnorm, hnorm, hnorm]

/-- Rotate a `PeriodicTriangulation` by angle `φ` in `ℂ`. Preserves `V, G, F, triVerts, shiftV,
shiftF, fundFaces, percMeasure, critMeasure, dMax, aMin, dLambda`. -/
noncomputable def PeriodicTriangulation.rotate (T : PeriodicTriangulation) (φ : ℝ) :
    PeriodicTriangulation where
  V := T.V
  countableV := T.countableV
  decEqV := T.decEqV
  G := T.G
  pos := fun v => Complex.exp (φ * Complex.I) * T.pos v
  pos_injective := fun _ _ h => T.pos_injective (mul_left_cancel₀ (Complex.exp_ne_zero _) h)
  F := T.F
  countableF := T.countableF
  decEqF := T.decEqF
  triVerts := T.triVerts
  tri_adj := T.tri_adj
  tri_pos_area := fun t => by rw [triSignedArea_mul_exp]; exact T.tri_pos_area t
  openTri_disjoint := fun t u hne => by
    rw [Set.disjoint_left]
    rintro z ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ ⟨a', b', c', ha', hb', hc', hsum', heq⟩
    have h1 : Complex.exp (φ * Complex.I) *
        ((a : ℂ) * T.pos (T.triVerts t 0) + (b : ℂ) * T.pos (T.triVerts t 1) +
         (c : ℂ) * T.pos (T.triVerts t 2)) =
        Complex.exp (φ * Complex.I) *
        ((a' : ℂ) * T.pos (T.triVerts u 0) + (b' : ℂ) * T.pos (T.triVerts u 1) +
         (c' : ℂ) * T.pos (T.triVerts u 2)) := by
      linear_combination heq
    have h2 := mul_left_cancel₀ (Complex.exp_ne_zero _) h1
    exact Set.disjoint_left.mp (T.openTri_disjoint t u hne)
      ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ ⟨a', b', c', ha', hb', hc', hsum', h2⟩
  closedTri_cover := fun z => by
    obtain ⟨t, a, b, c, ha, hb, hc, hsum, hz⟩ := T.closedTri_cover (Complex.exp (-(φ * Complex.I)) * z)
    refine ⟨t, a, b, c, ha, hb, hc, hsum, ?_⟩
    have hmul := congrArg (Complex.exp (φ * Complex.I) * ·) hz
    have hcancel : Complex.exp (φ * Complex.I) * (Complex.exp (-(φ * Complex.I)) * z) = z := by
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    rw [hcancel] at hmul
    linear_combination hmul
  edges_planar := fun {u₁ v₁ u₂ v₂} h1 h2 hne => by
    rw [Set.disjoint_left]
    rintro z ⟨s, hs0, hs1, rfl⟩ ⟨t, ht0, ht1, heq⟩
    have hmul : Complex.exp (φ * Complex.I) *
        (((1 - s : ℝ) : ℂ) * T.pos u₁ + (s : ℂ) * T.pos v₁) =
        Complex.exp (φ * Complex.I) *
        (((1 - t : ℝ) : ℂ) * T.pos u₂ + (t : ℂ) * T.pos v₂) := by
      linear_combination heq
    have hcancel := mul_left_cancel₀ (Complex.exp_ne_zero _) hmul
    exact Set.disjoint_left.mp (T.edges_planar h1 h2 hne)
      ⟨s, hs0, hs1, rfl⟩ ⟨t, ht0, ht1, hcancel⟩
  edge_two_faces := T.edge_two_faces
  v₁ := Complex.exp (φ * Complex.I) * T.v₁
  v₂ := Complex.exp (φ * Complex.I) * T.v₂
  lattice_indep := by
    have hexp : Complex.exp (φ * Complex.I) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hsq : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    have hdet : (Complex.exp (φ * Complex.I) * T.v₁).re * (Complex.exp (φ * Complex.I) * T.v₂).im -
        (Complex.exp (φ * Complex.I) * T.v₁).im * (Complex.exp (φ * Complex.I) * T.v₂).re =
        T.v₁.re * T.v₂.im - T.v₁.im * T.v₂.re := by
      rw [hexp]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, one_mul, mul_one, sub_zero, add_zero]
      linear_combination (T.v₁.re * T.v₂.im - T.v₁.im * T.v₂.re) * hsq
    rw [hdet]; exact T.lattice_indep
  shiftV := T.shiftV
  shiftV_zero := T.shiftV_zero
  shiftV_add := T.shiftV_add
  shiftV_pos := fun a v => by rw [T.shiftV_pos]; ring
  shiftV_adj := T.shiftV_adj
  shiftF := T.shiftF
  shiftF_zero := T.shiftF_zero
  shiftF_add := T.shiftF_add
  shiftF_verts := T.shiftF_verts
  fundFaces := T.fundFaces
  fundFaces_nonempty := T.fundFaces_nonempty
  fundFaces_tile := T.fundFaces_tile

lemma PeriodicTriangulation.rotate_dMax (T : PeriodicTriangulation) (φ : ℝ) :
    (T.rotate φ).dMax = T.dMax := by
  unfold PeriodicTriangulation.dMax PeriodicTriangulation.triPos
  exact Finset.sup'_congr T.fundFaces_nonempty rfl fun t _ => triDiam_mul_exp φ (T.triPos t)

lemma PeriodicTriangulation.rotate_aMin (T : PeriodicTriangulation) (φ : ℝ) :
    (T.rotate φ).aMin = T.aMin := by
  unfold PeriodicTriangulation.aMin PeriodicTriangulation.triPos triArea
  exact Finset.inf'_congr T.fundFaces_nonempty rfl fun t _ => congrArg abs (triSignedArea_mul_exp φ (T.triPos t))

lemma PeriodicTriangulation.rotate_dLambda (T : PeriodicTriangulation) (φ : ℝ) :
    (T.rotate φ).dLambda = T.dLambda := by
  simp only [PeriodicTriangulation.dLambda, PeriodicTriangulation.rotate, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]

lemma PeriodicTriangulation.rotate_hProb (T : PeriodicTriangulation) (p : unitInterval)
    (θ a b : ℝ) :
    hProb (T.rotate (-θ)) p 0 a b = hProb T p θ a b := by
  unfold hProb
  have hset : horizBlackCross (T.rotate (-θ)) 0 0 a b = horizBlackCross T θ 0 a b := by
    have heq_e : Complex.exp (-(θ * Complex.I)) = Complex.exp ((-θ : ℝ) * Complex.I) := by
      congr 1; push_cast; ring
    have hmul : ∀ z : ℂ, Complex.exp (-((0 : ℝ) * Complex.I)) * (Complex.exp ((-θ : ℝ) * Complex.I) * z - 0) =
        Complex.exp (-(θ * Complex.I)) * (z - 0) := fun z => by
      simp [heq_e]
    ext ω
    simp only [horizBlackCross, Set.mem_setOf_eq, HasColorCrossing, PeriodicTriangulation.rotate,
      rotatedRect, rectLeftSide, rectRightSide, sub_zero]
    refine exists_congr fun l => exists_congr fun hlen => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr ?_ (and_congr ?_ ?_)
    · exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun _ => by
        rw [← heq_e]; simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]; rfl
    · have hEq_seg : ∀ (u v : T.V) (s : ℝ),
          ((1 - s : ℝ) : ℂ) * (Complex.exp ((-θ : ℝ) * Complex.I) * T.pos u) +
          (s : ℂ) * (Complex.exp ((-θ : ℝ) * Complex.I) * T.pos v) =
          Complex.exp (-(θ * Complex.I)) * (((1 - s : ℝ) : ℂ) * T.pos u + (s : ℂ) * T.pos v) := fun u v s => by
        rw [heq_e]; ring
      constructor
      · rintro ⟨z, ⟨s, hs0, hs1, rfl⟩, hL⟩
        refine ⟨((1 - s : ℝ) : ℂ) * T.pos (l[0]'(by omega)) + (s : ℂ) * T.pos (l[1]'(by omega)),
          ⟨s, hs0, hs1, rfl⟩, ?_⟩
        simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, hEq_seg] at hL
        exact hL
      · rintro ⟨z, ⟨s, hs0, hs1, rfl⟩, hL⟩
        refine ⟨((1 - s : ℝ) : ℂ) * (Complex.exp ((-θ : ℝ) * Complex.I) * T.pos (l[0]'(by omega))) +
            (s : ℂ) * (Complex.exp ((-θ : ℝ) * Complex.I) * T.pos (l[1]'(by omega))),
          ⟨s, hs0, hs1, rfl⟩, ?_⟩
        simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, hEq_seg]
        exact hL
    · have hEq_seg : ∀ (u v : T.V) (s : ℝ),
          ((1 - s : ℝ) : ℂ) * (Complex.exp ((-θ : ℝ) * Complex.I) * T.pos u) +
          (s : ℂ) * (Complex.exp ((-θ : ℝ) * Complex.I) * T.pos v) =
          Complex.exp (-(θ * Complex.I)) * (((1 - s : ℝ) : ℂ) * T.pos u + (s : ℂ) * T.pos v) := fun u v s => by
        rw [heq_e]; ring
      constructor
      · rintro ⟨z, ⟨s, hs0, hs1, rfl⟩, hR⟩
        refine ⟨((1 - s : ℝ) : ℂ) * T.pos (l[l.length - 2]'(by omega)) + (s : ℂ) * T.pos (l[l.length - 1]'(by omega)),
          ⟨s, hs0, hs1, rfl⟩, ?_⟩
        simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, hEq_seg] at hR
        exact hR
      · rintro ⟨z, ⟨s, hs0, hs1, rfl⟩, hR⟩
        refine ⟨((1 - s : ℝ) : ℂ) * (Complex.exp ((-θ : ℝ) * Complex.I) * T.pos (l[l.length - 2]'(by omega))) +
            (s : ℂ) * (Complex.exp ((-θ : ℝ) * Complex.I) * T.pos (l[l.length - 1]'(by omega))),
          ⟨s, hs0, hs1, rfl⟩, ?_⟩
        simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, hEq_seg]
        exact hR
  change (T.percMeasure p).real (horizBlackCross (T.rotate (-θ)) 0 0 a b) = _
  rw [hset]

lemma PeriodicTriangulation.rotate_vProb (T : PeriodicTriangulation) (p : unitInterval)
    (θ a b : ℝ) :
    vProb (T.rotate (-θ)) p 0 a b = vProb T p θ a b := by
  unfold vProb
  have hset : vertBlackCross (T.rotate (-θ)) 0 0 a b = vertBlackCross T θ 0 a b := by
    have heq_e : Complex.exp (-(θ * Complex.I)) = Complex.exp ((-θ : ℝ) * Complex.I) := by
      congr 1; push_cast; ring
    ext ω
    simp only [vertBlackCross, Set.mem_setOf_eq, HasColorCrossing, PeriodicTriangulation.rotate,
      rotatedRect, rectBottomSide, rectTopSide, sub_zero]
    refine exists_congr fun l => exists_congr fun hlen => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr ?_ (and_congr ?_ ?_)
    · exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun _ => by
        rw [← heq_e]; simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]; rfl
    · have hEq_seg : ∀ (u v : T.V) (s : ℝ),
          ((1 - s : ℝ) : ℂ) * (Complex.exp ((-θ : ℝ) * Complex.I) * T.pos u) +
          (s : ℂ) * (Complex.exp ((-θ : ℝ) * Complex.I) * T.pos v) =
          Complex.exp (-(θ * Complex.I)) * (((1 - s : ℝ) : ℂ) * T.pos u + (s : ℂ) * T.pos v) := fun u v s => by
        rw [heq_e]; ring
      constructor
      · rintro ⟨z, ⟨s, hs0, hs1, rfl⟩, hB⟩
        refine ⟨((1 - s : ℝ) : ℂ) * T.pos (l[0]'(by omega)) + (s : ℂ) * T.pos (l[1]'(by omega)),
          ⟨s, hs0, hs1, rfl⟩, ?_⟩
        simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, hEq_seg] at hB
        exact hB
      · rintro ⟨z, ⟨s, hs0, hs1, rfl⟩, hB⟩
        refine ⟨((1 - s : ℝ) : ℂ) * (Complex.exp ((-θ : ℝ) * Complex.I) * T.pos (l[0]'(by omega))) +
            (s : ℂ) * (Complex.exp ((-θ : ℝ) * Complex.I) * T.pos (l[1]'(by omega))),
          ⟨s, hs0, hs1, rfl⟩, ?_⟩
        simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, hEq_seg]
        exact hB
    · have hEq_seg : ∀ (u v : T.V) (s : ℝ),
          ((1 - s : ℝ) : ℂ) * (Complex.exp ((-θ : ℝ) * Complex.I) * T.pos u) +
          (s : ℂ) * (Complex.exp ((-θ : ℝ) * Complex.I) * T.pos v) =
          Complex.exp (-(θ * Complex.I)) * (((1 - s : ℝ) : ℂ) * T.pos u + (s : ℂ) * T.pos v) := fun u v s => by
        rw [heq_e]; ring
      constructor
      · rintro ⟨z, ⟨s, hs0, hs1, rfl⟩, hT⟩
        refine ⟨((1 - s : ℝ) : ℂ) * T.pos (l[l.length - 2]'(by omega)) + (s : ℂ) * T.pos (l[l.length - 1]'(by omega)),
          ⟨s, hs0, hs1, rfl⟩, ?_⟩
        simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, hEq_seg] at hT
        exact hT
      · rintro ⟨z, ⟨s, hs0, hs1, rfl⟩, hT⟩
        refine ⟨((1 - s : ℝ) : ℂ) * (Complex.exp ((-θ : ℝ) * Complex.I) * T.pos (l[l.length - 2]'(by omega))) +
            (s : ℂ) * (Complex.exp ((-θ : ℝ) * Complex.I) * T.pos (l[l.length - 1]'(by omega))),
          ⟨s, hs0, hs1, rfl⟩, ?_⟩
        simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, hEq_seg]
        exact hT
  change (T.percMeasure p).real (vertBlackCross (T.rotate (-θ)) 0 0 a b) = _
  rw [hset]

/-- Rotation by `π` leaves `horizBlackCross` invariant (walk reversal swaps left and right sides). -/
lemma horizBlackCross_add_pi (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ) (a b : ℝ) :
    horizBlackCross T (θ + Real.pi) x a b = horizBlackCross T θ x a b := by
  have hexp : Complex.exp (-(((θ + Real.pi : ℝ) : ℂ) * Complex.I)) =
      -Complex.exp (-(θ * Complex.I)) := by
    have h1 : -(((θ + Real.pi : ℝ) : ℂ) * Complex.I) =
        -(θ * Complex.I) + -(Real.pi * Complex.I) := by push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_neg, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp
  have hrect : rotatedRect (θ + Real.pi) x a b = rotatedRect θ x a b := by
    ext z; simp only [rotatedRect, Set.mem_setOf_eq, hexp, neg_mul, Complex.neg_re, Complex.neg_im,
      abs_neg]
  have hLR : rectLeftSide (θ + Real.pi) x a b = rectRightSide θ x a b := by
    ext z; simp only [rectLeftSide, rectRightSide, Set.mem_setOf_eq, hexp, neg_mul,
      Complex.neg_re, Complex.neg_im, abs_neg, neg_inj]
  have hRL : rectRightSide (θ + Real.pi) x a b = rectLeftSide θ x a b := by
    ext z; simp only [rectLeftSide, rectRightSide, Set.mem_setOf_eq, hexp, neg_mul,
      Complex.neg_re, Complex.neg_im, abs_neg]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ => ⟨by linarith, h2⟩⟩
  have hrev : ∀ {R S₁ S₂ : Set ℂ} {ω : T.V → Bool},
      HasColorCrossing T true R S₁ S₂ ω → HasColorCrossing T true R S₂ S₁ ω := by
    rintro R S₁ S₂ ω ⟨l, hl, hw, hc, hi, ⟨z₁, ⟨t₁, ht₁0, ht₁1, rfl⟩, hz₁⟩, ⟨z₂, ⟨t₂, ht₂0, ht₂1, rfl⟩, hz₂⟩⟩
    refine ⟨l.reverse, by simpa using hl, ?_, fun v hv => hc v (List.mem_reverse.mp hv), ?_, ?_, ?_⟩
    · intro i hi'
      simp only [List.length_reverse] at hi'
      rw [List.getElem_reverse, List.getElem_reverse]
      have hstep := hw (l.length - 1 - (i + 1)) (by omega)
      have heq : l.length - 1 - (i + 1) + 1 = l.length - 1 - i := by omega
      have hstep' : T.G.Adj l[l.length - 1 - (i + 1)] l[l.length - 1 - i] := by
        simpa only [heq] using hstep
      exact hstep'.symm
    · intro i h0 hi'
      simp only [List.length_reverse] at hi'
      rw [List.getElem_reverse]
      exact hi (l.length - 1 - i) (by omega) (by omega)
    · refine ⟨_, ⟨1 - t₂, by linarith, by linarith, ?_⟩, hz₂⟩
      simp only [List.getElem_reverse]
      have h0 : l.length - 1 - 0 = l.length - 1 := by omega
      have h1 : l.length - 1 - 1 = l.length - 2 := by omega
      have g0 : l[l.length - 1 - 0]'(by omega) = l[l.length - 1]'(by omega) := by congr 1
      have g1 : l[l.length - 1 - 1]'(by omega) = l[l.length - 2]'(by omega) := by congr 1
      rw [g0, g1]; push_cast; ring
    · refine ⟨_, ⟨1 - t₁, by linarith, by linarith, ?_⟩, hz₁⟩
      simp only [List.length_reverse, List.getElem_reverse]
      have h0 : l.length - 1 - (l.length - 2) = 1 := by omega
      have h1 : l.length - 1 - (l.length - 1) = 0 := by omega
      have g0 : l[l.length - 1 - (l.length - 2)]'(by omega) = l[1]'(by omega) := by congr 1
      have g1 : l[l.length - 1 - (l.length - 1)]'(by omega) = l[0]'(by omega) := by congr 1
      rw [g0, g1]; push_cast; ring
  ext ω
  simp only [horizBlackCross, Set.mem_setOf_eq, hrect, hLR, hRL]
  exact ⟨hrev, hrev⟩

/-! ### 2. Rectangle Crossing Monotonicity, Rectangular Finite Support, and 4-Rect Frame Cycle -/

private lemma PeriodicTriangulation.edge_norm_le_dMax (T : PeriodicTriangulation) {u v : T.V}
    (hadj : T.G.Adj u v) : ‖T.pos v - T.pos u‖ ≤ T.dMax := by
  rw [norm_sub_rev]; exact T.edge_dist_le_dMax hadj

private lemma subwalk_between {V : Type*} {G : SimpleGraph V} {l : List V}
    (hwalk : IsVertexWalk G l) {u v : V} (hu : u ∈ l) (hv : v ∈ l) :
    ∃ (s : List V) (hs : 1 ≤ s.length), IsVertexWalk G s ∧
      (∀ w ∈ s, w ∈ l) ∧ s[0]'(by omega) = u ∧ s[s.length - 1]'(by omega) = v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  rcases le_total i j with hij | hji
  · let s := (l.drop i).take (j - i + 1)
    have hslen : s.length = j - i + 1 := by simp [s]; omega
    have hsget : ∀ (k : ℕ) (hk : k < s.length), s[k] = l[i + k]'(by omega) := by
      intro k hk; simp [s]
    refine ⟨s, by omega, ?_, fun w hw => List.mem_of_mem_drop (List.mem_of_mem_take hw), ?_, ?_⟩
    · intro k hk
      rw [hsget k (by omega), hsget (k + 1) hk]
      have hstep := hwalk (i + k) (by omega)
      simpa [Nat.add_assoc] using hstep
    · rw [hsget 0 (by omega)]; simp
    · rw [hsget (s.length - 1) (by omega)]; congr 1; omega
  · let s := ((l.drop j).take (i - j + 1)).reverse
    have hslen : s.length = i - j + 1 := by simp [s]; omega
    have hsget : ∀ (k : ℕ) (hk : k < s.length), s[k] = l[i - k]'(by omega) := by
      intro k hk
      simp only [s, List.getElem_reverse, List.length_take, List.length_drop,
        List.getElem_take, List.getElem_drop]
      congr 1; omega
    refine ⟨s, by omega, ?_, fun w hw => List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hw)), ?_, ?_⟩
    · intro k hk
      rw [hsget k (by omega), hsget (k + 1) hk]
      have hidx : i - (k + 1) + 1 = i - k := by omega
      have hstep := (hwalk (i - (k + 1)) (by omega)).symm
      simpa [hidx] using hstep
    · rw [hsget 0 (by omega)]; simp
    · rw [hsget (s.length - 1) (by omega)]; congr 1; omega

private lemma walk_arg_telescope {e x : ℂ} (he : e ≠ 0) {pts : List ℂ} (hpts : 1 ≤ pts.length)
    (hpos : ∀ p ∈ pts, 0 < (e * (p - x)).re) :
    ∑ k : Fin (pts.length - 1),
      Complex.arg ((pts[k.val + 1]'(by omega) - x) / (pts[k.val]'(by omega) - x)) =
    Complex.arg (e * (pts[pts.length - 1]'(by omega) - x)) -
    Complex.arg (e * (pts[0]'(by omega) - x)) := by
  have hterm : ∀ k : Fin (pts.length - 1),
      Complex.arg ((pts[k.val + 1]'(by omega) - x) / (pts[k.val]'(by omega) - x)) =
      Complex.arg (e * (pts[k.val + 1]'(by omega) - x)) -
      Complex.arg (e * (pts[k.val]'(by omega) - x)) := by
    intro k
    have hdiv : (pts[k.val + 1]'(by omega) - x) / (pts[k.val]'(by omega) - x) =
        (e * (pts[k.val + 1]'(by omega) - x)) / (e * (pts[k.val]'(by omega) - x)) := by
      field_simp [he]
    rw [hdiv]
    exact arg_div_eq_sub_of_pos_re (hpos _ (List.getElem_mem _)) (hpos _ (List.getElem_mem _))
  simp_rw [hterm]
  have htel : ∀ n (hn : n < pts.length),
      ∑ k : Fin n,
        (Complex.arg (e * (pts[k.val + 1]'(by omega) - x)) -
         Complex.arg (e * (pts[k.val]'(by omega) - x))) =
      Complex.arg (e * (pts[n]'hn - x)) -
      Complex.arg (e * (pts[0]'(by omega) - x)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ m ihm =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ihm (by omega)]
      ring
  exact htel (pts.length - 1) (by omega)

private lemma arg_I_mul_sub_arg_of_Q4 {z : ℂ} (hre : 0 < z.re) (him : z.im < 0) :
    Complex.arg (Complex.I * z) - Complex.arg z = Real.pi / 2 := by
  have h1 : 0 < (Complex.I * z).re := by simp; linarith
  have hdiv : (Complex.I * z) / z = Complex.I := by
    have hz : z ≠ 0 := fun h => by simp [h] at hre
    exact mul_div_cancel_right₀ Complex.I hz
  rw [← arg_div_eq_sub_of_pos_re hre h1, hdiv, Complex.arg_I]

private lemma arg_sub_arg_neg_I_mul_of_Q1 {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) :
    Complex.arg z - Complex.arg (-Complex.I * z) = Real.pi / 2 := by
  have h1 : 0 < (-Complex.I * z).re := by simp; linarith
  have hdiv : z / (-Complex.I * z) = Complex.I := by
    have hz : z ≠ 0 := fun h => by simp [h] at hre
    field_simp [hz, Complex.I_ne_zero]
    simp [Complex.I_sq]
  rw [← arg_div_eq_sub_of_pos_re h1 hre, hdiv, Complex.arg_I]

private lemma arg_neg_I_mul_sub_arg_neg_of_Q2 {z : ℂ} (hre : z.re < 0) (him : 0 < z.im) :
    Complex.arg (-Complex.I * z) - Complex.arg (-z) = Real.pi / 2 := by
  have h1 : 0 < (-Complex.I * z).re := by simp; linarith
  have h2 : 0 < (-z).re := by simp; linarith
  have hdiv : (-Complex.I * z) / (-z) = Complex.I := by
    have hz : z ≠ 0 := fun h => by simp [h] at hre
    field_simp [hz]
  rw [← arg_div_eq_sub_of_pos_re h2 h1, hdiv, Complex.arg_I]

private lemma arg_neg_sub_arg_I_mul_of_Q3 {z : ℂ} (hre : z.re < 0) (him : z.im < 0) :
    Complex.arg (-z) - Complex.arg (Complex.I * z) = Real.pi / 2 := by
  have h1 : 0 < (-z).re := by simp; linarith
  have h2 : 0 < (Complex.I * z).re := by simp; linarith
  have hdiv : (-z) / (Complex.I * z) = Complex.I := by
    have hz : z ≠ 0 := fun h => by simp [h] at hre
    field_simp [hz, Complex.I_ne_zero]
    simp [Complex.I_sq]
  rw [← arg_div_eq_sub_of_pos_re h2 h1, hdiv, Complex.arg_I]

private lemma crossing_verts_near_rect0 (T : PeriodicTriangulation) {x₀ : ℂ} {a b : ℝ} {S₁ S₂ : Set ℂ}
    (hS₁ : S₁ ⊆ rotatedRect 0 x₀ a b) (hS₂ : S₂ ⊆ rotatedRect 0 x₀ a b)
    {l : List T.V} (hlen : 2 ≤ l.length) (hwalk : IsVertexWalk T.G l)
    (hint : ∀ (i : ℕ) (h0 : 0 < i) (hi : i + 1 < l.length), T.pos l[i] ∈ rotatedRect 0 x₀ a b)
    (hz₁ : ∃ z ∈ closedSeg (T.pos (l[0]'(by omega))) (T.pos (l[1]'(by omega))), z ∈ S₁)
    (hz₂ : ∃ z ∈ closedSeg (T.pos (l[l.length - 2]'(by omega))) (T.pos (l[l.length - 1]'(by omega))),
      z ∈ S₂) :
    ∀ v ∈ l, |(T.pos v - x₀).re| ≤ a / 2 + T.dMax ∧ |(T.pos v - x₀).im| ≤ b / 2 + T.dMax := by
  intro v hv
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  have hnear : ∃ z ∈ rotatedRect 0 x₀ a b, ‖T.pos l[k] - z‖ ≤ T.dMax := by
    by_cases hk0 : k = 0
    · subst hk0
      rcases hz₁ with ⟨z, ⟨t, ht0, ht1, rfl⟩, hzS₁⟩
      refine ⟨_, hS₁ hzS₁, ?_⟩
      have hed := T.edge_dist_le_dMax (hwalk 0 (by omega))
      have hsub : T.pos l[0] - (((1 - t : ℝ) : ℂ) * T.pos l[0] + (t : ℂ) * T.pos l[1]) =
          (t : ℂ) * (T.pos l[0] - T.pos l[1]) := by push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
      nlinarith [T.dMax_nonneg]
    · by_cases hkl : k + 1 < l.length
      · exact ⟨T.pos l[k], hint k (by omega) hkl, by rw [sub_self, norm_zero]; exact T.dMax_nonneg⟩
      · have hkeq : k = l.length - 1 := by omega
        rcases hz₂ with ⟨z, ⟨t, ht0, ht1, rfl⟩, hzS₂⟩
        refine ⟨_, hS₂ hzS₂, ?_⟩
        have hwalk_last : T.G.Adj (l[l.length - 2]'(by omega)) (l[l.length - 1]'(by omega)) := by
          have hstep := hwalk (l.length - 2) (by omega)
          have hlast_eq : l[l.length - 2 + 1]'(by omega) = l[l.length - 1]'(by omega) := by congr 1; omega
          rwa [hlast_eq] at hstep
        have hed := T.edge_dist_le_dMax hwalk_last.symm
        have hsub : T.pos (l[l.length - 1]'(by omega)) -
            (((1 - t : ℝ) : ℂ) * T.pos (l[l.length - 2]'(by omega)) +
              (t : ℂ) * T.pos (l[l.length - 1]'(by omega))) =
            ((1 - t : ℝ) : ℂ) * (T.pos (l[l.length - 1]'(by omega)) -
              T.pos (l[l.length - 2]'(by omega))) := by push_cast; ring
        have hpos_eq : T.pos l[k] = T.pos (l[l.length - 1]'(by omega)) := by congr 2
        rw [hpos_eq, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        nlinarith [T.dMax_nonneg]
  rcases hnear with ⟨z, hzR, hdist⟩
  have hzR' : |(z - x₀).re| ≤ a / 2 ∧ |(z - x₀).im| ≤ b / 2 := by simpa [rotatedRect] using hzR
  have hre : |(T.pos l[k] - z).re| ≤ T.dMax := le_trans (Complex.abs_re_le_norm _) hdist
  have him : |(T.pos l[k] - z).im| ≤ T.dMax := le_trans (Complex.abs_im_le_norm _) hdist
  constructor
  · have hEq : (T.pos l[k] - x₀).re = (T.pos l[k] - z).re + (z - x₀).re := by simp
    rw [hEq]; exact le_trans (abs_add_le _ _) (by linarith [hzR'.1])
  · have hEq : (T.pos l[k] - x₀).im = (T.pos l[k] - z).im + (z - x₀).im := by simp
    rw [hEq]; exact le_trans (abs_add_le _ _) (by linarith [hzR'.2])

private lemma walk_vert_has_adj {V : Type*} {G : SimpleGraph V} {l : List V}
    (hl : 2 ≤ l.length) (hw : IsVertexWalk G l) {v : V} (hv : v ∈ l) :
    ∃ w : V, G.Adj v w := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  by_cases hlast : k + 1 < l.length
  · exact ⟨l[k + 1], hw k hlast⟩
  · have hk1 : k - 1 + 1 < l.length := by omega
    have hstep := hw (k - 1) hk1
    have heq : l[k - 1 + 1]'hk1 = l[k]'hk := by congr 1; omega
    exact ⟨l[k - 1], (heq ▸ hstep).symm⟩

/-- Exact rectangular finite support for axis-aligned horizontal crossings. -/
lemma dependsOnFinset_horizCross_rect (T : PeriodicTriangulation) (c : Bool)
    (x : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    DependsOnFinset
      {ω | HasColorCrossing T c (rotatedRect 0 x a b)
            (rectLeftSide 0 x a b) (rectRightSide 0 x a b) ω}
      ((T.ballVertsFinset x (a / 2 + b / 2 + 2 * T.dMax)).filter fun v =>
        |(T.pos v - x).re| ≤ a / 2 + T.dMax ∧ |(T.pos v - x).im| ≤ b / 2 + T.dMax) := by
  have hsubL : rectLeftSide 0 x a b ⊆ rotatedRect 0 x a b := fun _ hz =>
    ⟨by rw [hz.1, abs_neg, abs_of_nonneg (by linarith)], hz.2⟩
  have hsubR : rectRightSide 0 x a b ⊆ rotatedRect 0 x a b := fun _ hz =>
    ⟨by rw [hz.1, abs_of_nonneg (by linarith)], hz.2⟩
  have himp : ∀ ω₁ ω₂ : T.V → Bool,
      (∀ v ∈ (T.ballVertsFinset x (a / 2 + b / 2 + 2 * T.dMax)).filter fun v =>
        |(T.pos v - x).re| ≤ a / 2 + T.dMax ∧ |(T.pos v - x).im| ≤ b / 2 + T.dMax, ω₁ v = ω₂ v) →
      HasColorCrossing T c (rotatedRect 0 x a b) (rectLeftSide 0 x a b) (rectRightSide 0 x a b) ω₁ →
      HasColorCrossing T c (rotatedRect 0 x a b) (rectLeftSide 0 x a b) (rectRightSide 0 x a b) ω₂ := by
    rintro ω₁ ω₂ hEq ⟨l, hl, hw, hc, hi, hs1, hs2⟩
    refine ⟨l, hl, hw, fun v hv => ?_, hi, hs1, hs2⟩
    have hnear := crossing_verts_near_rect0 T hsubL hsubR hl hw hi hs1 hs2 v hv
    obtain ⟨w, hadj⟩ := walk_vert_has_adj hl hw hv
    have hball : v ∈ T.ballVertsFinset x (a / 2 + b / 2 + 2 * T.dMax) :=
      T.mem_ballVertsFinset_of_adj x _ hadj
        (le_trans (Complex.norm_le_abs_re_add_abs_im _) (by linarith [hnear.1, hnear.2]))
    rw [← hEq v (Finset.mem_filter.mpr ⟨hball, hnear⟩)]
    exact hc v hv
  intro ω₁ ω₂ hEq
  exact ⟨himp ω₁ ω₂ hEq, himp ω₂ ω₁ fun v hv => (hEq v hv).symm⟩

/-- Exact rectangular finite support for axis-aligned vertical crossings. -/
lemma dependsOnFinset_vertCross_rect (T : PeriodicTriangulation) (c : Bool)
    (x : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    DependsOnFinset
      {ω | HasColorCrossing T c (rotatedRect 0 x a b)
            (rectBottomSide 0 x a b) (rectTopSide 0 x a b) ω}
      ((T.ballVertsFinset x (a / 2 + b / 2 + 2 * T.dMax)).filter fun v =>
        |(T.pos v - x).re| ≤ a / 2 + T.dMax ∧ |(T.pos v - x).im| ≤ b / 2 + T.dMax) := by
  have hsubB : rectBottomSide 0 x a b ⊆ rotatedRect 0 x a b := fun _ hz =>
    ⟨hz.1, by rw [hz.2, abs_neg, abs_of_nonneg (by linarith)]⟩
  have hsubT : rectTopSide 0 x a b ⊆ rotatedRect 0 x a b := fun _ hz =>
    ⟨hz.1, by rw [hz.2, abs_of_nonneg (by linarith)]⟩
  have himp : ∀ ω₁ ω₂ : T.V → Bool,
      (∀ v ∈ (T.ballVertsFinset x (a / 2 + b / 2 + 2 * T.dMax)).filter fun v =>
        |(T.pos v - x).re| ≤ a / 2 + T.dMax ∧ |(T.pos v - x).im| ≤ b / 2 + T.dMax, ω₁ v = ω₂ v) →
      HasColorCrossing T c (rotatedRect 0 x a b) (rectBottomSide 0 x a b) (rectTopSide 0 x a b) ω₁ →
      HasColorCrossing T c (rotatedRect 0 x a b) (rectBottomSide 0 x a b) (rectTopSide 0 x a b) ω₂ := by
    rintro ω₁ ω₂ hEq ⟨l, hl, hw, hc, hi, hs1, hs2⟩
    refine ⟨l, hl, hw, fun v hv => ?_, hi, hs1, hs2⟩
    have hnear := crossing_verts_near_rect0 T hsubB hsubT hl hw hi hs1 hs2 v hv
    obtain ⟨w, hadj⟩ := walk_vert_has_adj hl hw hv
    have hball : v ∈ T.ballVertsFinset x (a / 2 + b / 2 + 2 * T.dMax) :=
      T.mem_ballVertsFinset_of_adj x _ hadj
        (le_trans (Complex.norm_le_abs_re_add_abs_im _) (by linarith [hnear.1, hnear.2]))
    rw [← hEq v (Finset.mem_filter.mpr ⟨hball, hnear⟩)]
    exact hc v hv
  intro ω₁ ω₂ hEq
  exact ⟨himp ω₁ ω₂ hEq, himp ω₂ ω₁ fun v hv => (hEq v hv).symm⟩

/-- Crossing a wider axis-aligned rectangle (`a₁ + 4 dMax ≤ a₂`) implies crossing the narrower
centered rectangle of width `a₁` and the same height `b`. -/
lemma horizCross_mono_width (T : PeriodicTriangulation) (c : Bool) (x : ℂ)
    {a₁ a₂ b : ℝ} (ha₁ : 0 < a₁) (hb : 0 < b) (hgap : a₁ + 4 * T.dMax ≤ a₂) :
    {ω | HasColorCrossing T c (rotatedRect 0 x a₂ b)
          (rectLeftSide 0 x a₂ b) (rectRightSide 0 x a₂ b) ω} ⊆
    {ω | HasColorCrossing T c (rotatedRect 0 x a₁ b)
          (rectLeftSide 0 x a₁ b) (rectRightSide 0 x a₁ b) ω} := by
  rintro ω ⟨l, hl, hw, hc, hi, ⟨z₁, ⟨s₁, hs₁0, hs₁1, rfl⟩, hz₁L⟩,
      ⟨z₂, ⟨s₂, hs₂0, hs₂1, rfl⟩, hz₂R⟩⟩
  have hd_pos : 0 < T.dMax := T.dMax_pos
  -- Both `l[1]` and `l[l.length - 2]` are close to the left/right sides of width `a₂`, so `l.length ≥ 4`!
  have h1_re : (T.pos (l[1]'(by omega)) - x).re ≤ -(a₂ / 2) + T.dMax := by
    have hL : ((((1 - s₁ : ℝ) : ℂ) * T.pos (l[0]'(by omega)) + (s₁ : ℂ) * T.pos (l[1]'(by omega))) - x).re = -(a₂ / 2) := by
      simpa [rectLeftSide] using hz₁L.1
    have hed := T.edge_norm_le_dMax (hw 0 (by omega))
    have hdiff : T.pos (l[1]'(by omega)) -
        (((1 - s₁ : ℝ) : ℂ) * T.pos (l[0]'(by omega)) + (s₁ : ℂ) * T.pos (l[1]'(by omega))) =
        ((1 - s₁ : ℝ) : ℂ) * (T.pos (l[1]'(by omega)) - T.pos (l[0]'(by omega))) := by push_cast; ring
    have hle : |(T.pos (l[1]'(by omega)) -
        (((1 - s₁ : ℝ) : ℂ) * T.pos (l[0]'(by omega)) + (s₁ : ℂ) * T.pos (l[1]'(by omega)))).re| ≤ T.dMax := by
      refine le_trans (Complex.abs_re_le_norm _) ?_
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      nlinarith [norm_nonneg (T.pos (l[1]'(by omega)) - T.pos (l[0]'(by omega)))]
    have hsplit : (T.pos (l[1]'(by omega)) - x).re =
        (T.pos (l[1]'(by omega)) -
          (((1 - s₁ : ℝ) : ℂ) * T.pos (l[0]'(by omega)) + (s₁ : ℂ) * T.pos (l[1]'(by omega)))).re +
        ((((1 - s₁ : ℝ) : ℂ) * T.pos (l[0]'(by omega)) + (s₁ : ℂ) * T.pos (l[1]'(by omega))) - x).re := by
      simp
    linarith [(abs_le.mp hle).2]
  have hlast_re : a₂ / 2 - T.dMax ≤ (T.pos (l[l.length - 2]'(by omega)) - x).re := by
    have hR : ((((1 - s₂ : ℝ) : ℂ) * T.pos (l[l.length - 2]'(by omega)) +
        (s₂ : ℂ) * T.pos (l[l.length - 1]'(by omega))) - x).re = a₂ / 2 := by
      simpa [rectRightSide] using hz₂R.1
    have hstep := hw (l.length - 2) (by omega)
    have heq_idx : l[l.length - 2 + 1]'(by omega) = l[l.length - 1]'(by omega) := by congr 1; omega
    rw [heq_idx] at hstep
    have hed := T.edge_norm_le_dMax hstep
    have hdiff : (((1 - s₂ : ℝ) : ℂ) * T.pos (l[l.length - 2]'(by omega)) +
        (s₂ : ℂ) * T.pos (l[l.length - 1]'(by omega))) - T.pos (l[l.length - 2]'(by omega)) =
        (s₂ : ℂ) * (T.pos (l[l.length - 1]'(by omega)) - T.pos (l[l.length - 2]'(by omega))) := by
      push_cast; ring
    have hle : |((((1 - s₂ : ℝ) : ℂ) * T.pos (l[l.length - 2]'(by omega)) +
        (s₂ : ℂ) * T.pos (l[l.length - 1]'(by omega))) - T.pos (l[l.length - 2]'(by omega))).re| ≤ T.dMax := by
      refine le_trans (Complex.abs_re_le_norm _) ?_
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs₂0]
      nlinarith [norm_nonneg (T.pos (l[l.length - 1]'(by omega)) - T.pos (l[l.length - 2]'(by omega)))]
    have hsplit : (T.pos (l[l.length - 2]'(by omega)) - x).re =
        ((((1 - s₂ : ℝ) : ℂ) * T.pos (l[l.length - 2]'(by omega)) +
          (s₂ : ℂ) * T.pos (l[l.length - 1]'(by omega))) - x).re -
        ((((1 - s₂ : ℝ) : ℂ) * T.pos (l[l.length - 2]'(by omega)) +
          (s₂ : ℂ) * T.pos (l[l.length - 1]'(by omega))) - T.pos (l[l.length - 2]'(by omega))).re := by
      simp
    linarith [(abs_le.mp hle).2]
  have hl4 : 4 ≤ l.length := by
    by_contra hlt
    have : l.length = 2 ∨ l.length = 3 := by omega
    rcases this with h2 | h3
    · have h01 : l[l.length - 2]'(by omega) = l[0]'(by omega) := by congr 1; omega
      rw [h01] at hlast_re
      have hed := T.edge_norm_le_dMax (hw 0 (by omega))
      have hre : |(T.pos (l[1]'(by omega)) - T.pos (l[0]'(by omega))).re| ≤ T.dMax :=
        le_trans (Complex.abs_re_le_norm _) hed
      have hsub : (T.pos (l[1]'(by omega)) - T.pos (l[0]'(by omega))).re =
          (T.pos (l[1]'(by omega)) - x).re - (T.pos (l[0]'(by omega)) - x).re := by simp
      linarith [(abs_le.mp hre).1]
    · have heq : l[l.length - 2]'(by omega) = l[1]'(by omega) := by congr 1; omega
      rw [heq] at hlast_re
      linarith
  -- Extract the internal subwalk `W = l.tail.dropLast` (every vertex has `|im| ≤ b / 2`)!
  let W : List T.V := l.tail.dropLast
  have hW_len : W.length = l.length - 2 := by simp [W]; omega
  have hW_get : ∀ (k : ℕ) (hk : k < W.length), W[k]'hk = l[k + 1]'(by omega) := by
    intro k hk; simp [W]
  -- Now extract the subwalk from `W` crossing `[-a₁/2, a₁/2] × [-b/2, b/2]`!
  let rx : ℕ → ℝ := fun k => if h : k < W.length then (T.pos (W[k]'h) - x).re else 0
  have hW0_lt : rx 0 < -(a₁ / 2) := by
    simp only [rx, show 0 < W.length by omega, ↓reduceDIte, hW_get 0 (by omega), zero_add]
    linarith
  have hWlast_gt : a₁ / 2 < rx (W.length - 1) := by
    simp only [rx, show W.length - 1 < W.length by omega, ↓reduceDIte, hW_get (W.length - 1) (by omega)]
    have heq : W.length - 1 + 1 = l.length - 2 := by omega
    have hget : l[W.length - 1 + 1]'(by omega) = l[l.length - 2]'(by omega) := by congr 1
    rw [hget]; linarith
  have hex1 : ∃ k : ℕ, k < W.length ∧ a₁ / 2 < rx k := ⟨W.length - 1, by omega, hWlast_gt⟩
  let i₁ : ℕ := Nat.find hex1
  have hi₁_lt : i₁ < W.length := (Nat.find_spec hex1).1
  have hi₁_gt : a₁ / 2 < rx i₁ := (Nat.find_spec hex1).2
  have hi₁_min : ∀ k < i₁, rx k ≤ a₁ / 2 := fun k hk => by
    by_contra hgt; exact Nat.find_min hex1 hk ⟨by omega, not_le.mp hgt⟩
  have hi₁_pos : 0 < i₁ := by
    by_contra h0; have : i₁ = 0 := by omega
    rw [this] at hi₁_gt; linarith
  let leftSet : Finset ℕ := (Finset.range i₁).filter (fun k => rx k < -(a₁ / 2))
  have hleft_ne : leftSet.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₁_pos, hW0_lt⟩⟩
  let i₀ : ℕ := leftSet.max' hleft_ne
  have hi₀_mem := Finset.max'_mem leftSet hleft_ne
  have hi₀_lt1 : i₀ < i₁ := Finset.mem_range.mp (Finset.mem_filter.mp hi₀_mem).1
  have hi₀_ltL : rx i₀ < -(a₁ / 2) := (Finset.mem_filter.mp hi₀_mem).2
  have hi₀_max : ∀ k, i₀ < k → k < i₁ → -(a₁ / 2) ≤ rx k := fun k hk0 hk1 => by
    by_contra hlt
    exact not_lt.mpr (Finset.le_max' leftSet k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, not_le.mp hlt⟩)) hk0
  have hW_im : ∀ (k : ℕ) (hk : k < W.length), |(T.pos (W[k]'hk) - x).im| ≤ b / 2 := by
    intro k hk
    rw [hW_get k hk]
    have hmem := hi (k + 1) (by omega) (by omega)
    simpa [rotatedRect] using hmem.2
  have hinterp : ∀ (u v : T.V) (c₀ : ℝ),
      (T.pos u - x).re ≤ c₀ → c₀ ≤ (T.pos v - x).re → (T.pos u - x).re < (T.pos v - x).re →
      |(T.pos u - x).im| ≤ b / 2 → |(T.pos v - x).im| ≤ b / 2 →
      ∃ z ∈ closedSeg (T.pos u) (T.pos v), (z - x).re = c₀ ∧ |(z - x).im| ≤ b / 2 := by
    intro u v c₀ h1 h2 hlt hu hv
    let t : ℝ := (c₀ - (T.pos u - x).re) / ((T.pos v - x).re - (T.pos u - x).re)
    have hden : 0 < (T.pos v - x).re - (T.pos u - x).re := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hden)
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    refine ⟨((1 - t : ℝ) : ℂ) * T.pos u + (t : ℂ) * T.pos v, ⟨t, ht0, ht1, rfl⟩, ?_, ?_⟩
    · have hsub : (((1 - t : ℝ) : ℂ) * T.pos u + (t : ℂ) * T.pos v) - x =
          ((1 - t : ℝ) : ℂ) * (T.pos u - x) + (t : ℂ) * (T.pos v - x) := by push_cast; ring
      rw [hsub]; simp only [Complex.add_re, Complex.re_ofReal_mul, t]
      field_simp [ne_of_gt hden]; ring
    · have hsub : (((1 - t : ℝ) : ℂ) * T.pos u + (t : ℂ) * T.pos v) - x =
          ((1 - t : ℝ) : ℂ) * (T.pos u - x) + (t : ℂ) * (T.pos v - x) := by push_cast; ring
      rw [hsub]; simp only [Complex.add_im, Complex.im_ofReal_mul]
      calc |(1 - t) * (T.pos u - x).im + t * (T.pos v - x).im|
          ≤ |(1 - t) * (T.pos u - x).im| + |t * (T.pos v - x).im| := abs_add_le _ _
        _ = (1 - t) * |(T.pos u - x).im| + t * |(T.pos v - x).im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
        _ ≤ b / 2 := by nlinarith
  let l' : List T.V := (W.drop i₀).take (i₁ - i₀ + 1)
  have hl'len : l'.length = i₁ - i₀ + 1 := by simp [l']; omega
  have hl'get : ∀ (k : ℕ) (hk : k < l'.length), l'[k]'hk = W[i₀ + k]'(by omega) := by
    intro k hk; simp [l']
  refine ⟨l', by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [hl'get k (by omega), hl'get (k + 1) hk, hW_get (i₀ + k) (by omega), hW_get (i₀ + (k + 1)) (by omega)]
    have hstep := hw (i₀ + k + 1) (by omega)
    simpa only [show i₀ + (k + 1) + 1 = i₀ + k + 1 + 1 by omega] using hstep
  · intro v hv
    exact hc v (List.mem_of_mem_tail (List.dropLast_subset _ (List.mem_of_mem_drop (List.mem_of_mem_take hv))))
  · intro k h0 hk
    rw [hl'get k (by omega)]
    have hlo := hi₀_max (i₀ + k) (by omega) (by omega)
    have hhi := hi₁_min (i₀ + k) (by omega)
    simp only [rx, show i₀ + k < W.length by omega, ↓reduceDIte] at hlo hhi
    simp only [rotatedRect, Set.mem_setOf_eq, Complex.ofReal_zero, zero_mul, neg_zero,
      Complex.exp_zero, one_mul]
    exact ⟨abs_le.mpr ⟨hlo, hhi⟩, hW_im (i₀ + k) (by omega)⟩
  · rw [hl'get 0 (by omega), hl'get 1 (by omega)]
    have h0eq : W[i₀ + 0]'(by omega) = W[i₀]'(by omega) := by congr 1
    have h0_lt : (T.pos (W[i₀ + 0]'(by omega)) - x).re < -(a₁ / 2) := by
      rw [h0eq]; simpa [rx, show i₀ < W.length by omega] using hi₀_ltL
    have h1_ge : -(a₁ / 2) ≤ (T.pos (W[i₀ + 1]'(by omega)) - x).re := by
      by_cases heq : i₀ + 1 = i₁
      · have hg : W[i₀ + 1]'(by omega) = W[i₁]'hi₁_lt := by congr 1
        rw [hg]; simp only [rx, hi₁_lt, ↓reduceDIte] at hi₁_gt; linarith
      · have := hi₀_max (i₀ + 1) (by omega) (by omega)
        simpa [rx, show i₀ + 1 < W.length by omega] using this
    obtain ⟨z, hz_seg, hz_re, hz_im⟩ := hinterp _ _ (-(a₁ / 2)) (le_of_lt h0_lt) h1_ge
      (by linarith) (hW_im (i₀ + 0) (by omega)) (hW_im (i₀ + 1) (by omega))
    exact ⟨z, hz_seg, by simpa [rectLeftSide] using ⟨hz_re, hz_im⟩⟩
  · rw [hl'get (l'.length - 2) (by omega), hl'get (l'.length - 1) (by omega)]
    have hprev_eq : i₀ + (l'.length - 2) = i₁ - 1 := by omega
    have hlast_eq : i₀ + (l'.length - 1) = i₁ := by omega
    have hprev_le : (T.pos (W[i₀ + (l'.length - 2)]'(by omega)) - x).re ≤ a₁ / 2 := by
      have := hi₁_min (i₁ - 1) (by omega)
      simp only [rx, show i₁ - 1 < W.length by omega, ↓reduceDIte] at this
      simpa [hprev_eq] using this
    have hlast_gt : a₁ / 2 < (T.pos (W[i₀ + (l'.length - 1)]'(by omega)) - x).re := by
      simp only [rx, hi₁_lt, ↓reduceDIte] at hi₁_gt
      simpa [hlast_eq] using hi₁_gt
    obtain ⟨z, hz_seg, hz_re, hz_im⟩ := hinterp _ _ (a₁ / 2) hprev_le (le_of_lt hlast_gt)
      (by linarith) (hW_im (i₀ + (l'.length - 2)) (by omega)) (hW_im (i₀ + (l'.length - 1)) (by omega))
    exact ⟨z, hz_seg, by simpa [rectRightSide] using ⟨hz_re, hz_im⟩⟩

/-- Crossing a taller axis-aligned rectangle (`b₁ + 4 dMax ≤ b₂`) implies crossing the shorter
centered rectangle of height `b₁` and the same width `a`. -/
lemma vertCross_mono_height (T : PeriodicTriangulation) (c : Bool) (x : ℂ)
    {a b₁ b₂ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hgap : b₁ + 4 * T.dMax ≤ b₂) :
    {ω | HasColorCrossing T c (rotatedRect 0 x a b₂)
          (rectBottomSide 0 x a b₂) (rectTopSide 0 x a b₂) ω} ⊆
    {ω | HasColorCrossing T c (rotatedRect 0 x a b₁)
          (rectBottomSide 0 x a b₁) (rectTopSide 0 x a b₁) ω} := by
  -- Reduce to `horizCross_mono_width` on `T.rotate (-π / 2)`!
  intro ω hω
  let T' := T.rotate (-(Real.pi / 2))
  have hd_eq : T'.dMax = T.dMax := T.rotate_dMax _
  have hmul_I : Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) = -Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hre_rot : ∀ z : ℂ, (Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) * z).re = z.im := fun z => by
    rw [hmul_I, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
  have him_rot : ∀ z : ℂ, (Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) * z).im = -z.re := fun z => by
    rw [hmul_I, neg_mul, Complex.neg_im, Complex.I_mul_im]
  let x' : ℂ := Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) * x
  have hiff : ∀ b : ℝ,
      HasColorCrossing T c (rotatedRect 0 x a b) (rectBottomSide 0 x a b) (rectTopSide 0 x a b) ω ↔
      HasColorCrossing T' c (rotatedRect 0 x' b a) (rectLeftSide 0 x' b a) (rectRightSide 0 x' b a) ω := by
    intro b
    have hmap : ∀ z : ℂ, Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) * z - x' =
        Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) * (z - x) := fun z => by simp only [x']; ring
    simp only [HasColorCrossing, T', PeriodicTriangulation.rotate, rotatedRect,
      rectBottomSide, rectTopSide, rectLeftSide, rectRightSide, Complex.ofReal_zero,
      zero_mul, neg_zero, Complex.exp_zero, one_mul, Set.mem_setOf_eq]
    refine exists_congr fun l => exists_congr fun hlen => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr ?_ (and_congr ?_ ?_)
    · exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun _ => by
        rw [hmap, hre_rot, him_rot, abs_neg]; exact and_comm
    · have hEq_seg : ∀ (u v : T.V) (s : ℝ),
          ((1 - s : ℝ) : ℂ) * (Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) * T.pos u) +
          (s : ℂ) * (Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) * T.pos v) - x' =
          Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) *
            ((((1 - s : ℝ) : ℂ) * T.pos u + (s : ℂ) * T.pos v) - x) := fun u v s => by
        simp only [x']; ring
      constructor
      · rintro ⟨z, ⟨s, hs0, hs1, rfl⟩, hz⟩
        refine ⟨_, ⟨s, hs0, hs1, rfl⟩, ?_⟩
        rw [hEq_seg, hre_rot, him_rot, abs_neg]; exact ⟨hz.2, hz.1⟩
      · rintro ⟨z, ⟨s, hs0, hs1, rfl⟩, hz⟩
        refine ⟨_, ⟨s, hs0, hs1, rfl⟩, ?_⟩
        rw [hEq_seg, hre_rot, him_rot, abs_neg] at hz; exact ⟨hz.2, hz.1⟩
    · have hEq_seg : ∀ (u v : T.V) (s : ℝ),
          ((1 - s : ℝ) : ℂ) * (Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) * T.pos u) +
          (s : ℂ) * (Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) * T.pos v) - x' =
          Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) *
            ((((1 - s : ℝ) : ℂ) * T.pos u + (s : ℂ) * T.pos v) - x) := fun u v s => by
        simp only [x']; ring
      constructor
      · rintro ⟨z, ⟨s, hs0, hs1, rfl⟩, hz⟩
        refine ⟨_, ⟨s, hs0, hs1, rfl⟩, ?_⟩
        rw [hEq_seg, hre_rot, him_rot, abs_neg]; exact ⟨hz.2, hz.1⟩
      · rintro ⟨z, ⟨s, hs0, hs1, rfl⟩, hz⟩
        refine ⟨_, ⟨s, hs0, hs1, rfl⟩, ?_⟩
        rw [hEq_seg, hre_rot, him_rot, abs_neg] at hz; exact ⟨hz.2, hz.1⟩
  exact (hiff b₁).mpr (horizCross_mono_width T' c x' hb₁ ha (by rw [hd_eq]; exact hgap) ((hiff b₂).mp hω))

set_option maxHeartbeats 800000 in
/-- **4-Rectangle Frame Cycle Lemma**:
Given `m, n > 0` with `100 * (T.dMax + T.dLambda) ≤ n ≤ m`, frame radius `k ≥ 2` (`k = 2.5` for
inner black frame, `k = 5.5` for outer white frame), and 4 lattice-shifted centers `pB, pT, pL, pR`
within `T.dLambda` of `(0, -k n), (0, k n), (-k m, 0), (k m, 0)` respectively, if `ω` has
color-`b` crossings of the 4 rectangles `(2k + 1.2) m × n` (bottom/top) and `m × (2k + 1.2) n`
(left/right), then there exists a simple lex-max-CCW `b`-colored primal cycle `cyc` such that:
1. Every vertex `v ∈ cyc` satisfies `|(T.pos v).re| ≤ (k + 0.65) m`, `|(T.pos v).im| ≤ (k + 0.65) n`,
   and `(k - 0.55) m ≤ |(T.pos v).re| ∨ (k - 0.55) n ≤ |(T.pos v).im|`.
2. `windingSum (cyc.map T.pos) 0 = 2 * Real.pi`. -/
lemma four_rects_frame_cycle (T : PeriodicTriangulation) (b : Bool) {m n k : ℝ}
    (hn : 100 * (T.dMax + T.dLambda) ≤ n) (hnm : n ≤ m) (hk : 2 ≤ k)
    {pB pT pL pR : ℂ}
    (hpB : ‖pB - (-(k * n) : ℝ) * Complex.I‖ ≤ T.dLambda)
    (hpT : ‖pT - (k * n : ℝ) * Complex.I‖ ≤ T.dLambda)
    (hpL : ‖pL - (-(k * m) : ℝ)‖ ≤ T.dLambda)
    (hpR : ‖pR - (k * m : ℝ)‖ ≤ T.dLambda)
    {ω : T.V → Bool}
    (hB : HasColorCrossing T b (rotatedRect 0 pB ((2 * k + 1.2) * m) n)
      (rectLeftSide 0 pB ((2 * k + 1.2) * m) n) (rectRightSide 0 pB ((2 * k + 1.2) * m) n) ω)
    (hT : HasColorCrossing T b (rotatedRect 0 pT ((2 * k + 1.2) * m) n)
      (rectLeftSide 0 pT ((2 * k + 1.2) * m) n) (rectRightSide 0 pT ((2 * k + 1.2) * m) n) ω)
    (hL : HasColorCrossing T b (rotatedRect 0 pL m ((2 * k + 1.2) * n))
      (rectBottomSide 0 pL m ((2 * k + 1.2) * n)) (rectTopSide 0 pL m ((2 * k + 1.2) * n)) ω)
    (hR : HasColorCrossing T b (rotatedRect 0 pR m ((2 * k + 1.2) * n))
      (rectBottomSide 0 pR m ((2 * k + 1.2) * n)) (rectTopSide 0 pR m ((2 * k + 1.2) * n)) ω) :
    ∃ cyc : List T.V,
      T.IsSimplePrimalCycle cyc ∧ IsLexMaxCCW (cyc.map T.pos) ∧
      (∀ v ∈ cyc, ω v = b ∧
        |(T.pos v).re| ≤ (k + 0.65) * m ∧ |(T.pos v).im| ≤ (k + 0.65) * n ∧
        ((k - 0.55) * m ≤ |(T.pos v).re| ∨ (k - 0.55) * n ≤ |(T.pos v).im|)) ∧
      windingSum (cyc.map T.pos) 0 = 2 * Real.pi := by
  have hd_pos : 0 < T.dMax := T.dMax_pos
  have hdL_nn : 0 ≤ T.dLambda := by unfold PeriodicTriangulation.dLambda; positivity
  have hn_pos : 0 < n := by linarith
  have hm_pos : 0 < m := by linarith
  have hBm_nn : 0 ≤ (2 * k + 1.2) * m := by positivity
  have hBn_nn : 0 ≤ (2 * k + 1.2) * n := by positivity
  have hpB_re : |pB.re| ≤ T.dLambda := by
    simpa using le_trans (Complex.abs_re_le_norm _) hpB
  have hpB_im : |pB.im + k * n| ≤ T.dLambda := by
    have h1 := le_trans (Complex.abs_im_le_norm _) hpB
    simpa [sub_neg_eq_add] using h1
  have hpT_re : |pT.re| ≤ T.dLambda := by
    simpa using le_trans (Complex.abs_re_le_norm _) hpT
  have hpT_im : |pT.im - k * n| ≤ T.dLambda := by
    simpa using le_trans (Complex.abs_im_le_norm _) hpT
  have hpL_re : |pL.re + k * m| ≤ T.dLambda := by
    have h1 := le_trans (Complex.abs_re_le_norm _) hpL
    simpa [sub_neg_eq_add] using h1
  have hpL_im : |pL.im| ≤ T.dLambda := by
    simpa using le_trans (Complex.abs_im_le_norm _) hpL
  have hpR_re : |pR.re - k * m| ≤ T.dLambda := by
    simpa using le_trans (Complex.abs_re_le_norm _) hpR
  have hpR_im : |pR.im| ≤ T.dLambda := by
    simpa using le_trans (Complex.abs_im_le_norm _) hpR
  have hpB_r := abs_le.mp hpB_re; have hpB_i := abs_le.mp hpB_im
  have hpT_r := abs_le.mp hpT_re; have hpT_i := abs_le.mp hpT_im
  have hpL_r := abs_le.mp hpL_re; have hpL_i := abs_le.mp hpL_im
  have hpR_r := abs_le.mp hpR_re; have hpR_i := abs_le.mp hpR_im
  rcases hB with ⟨lB, hlB, hwB, hcB, hiB, hsBL, hsBR⟩
  rcases hR with ⟨lR, hlR, hwR, hcR, hiR, hsRB, hsRT⟩
  rcases hT with ⟨lT, hlT, hwT, hcT, hiT, hsTL, hsTR⟩
  rcases hL with ⟨lL, hlL, hwL, hcL, hiL, hsLB, hsLT⟩
  have hsubL : ∀ c a₁ b₁, 0 ≤ a₁ → rectLeftSide 0 c a₁ b₁ ⊆ rotatedRect 0 c a₁ b₁ :=
    fun _ _ _ ha _ hz => ⟨by rw [hz.1, abs_neg, abs_of_nonneg (by linarith)], hz.2⟩
  have hsubR : ∀ c a₁ b₁, 0 ≤ a₁ → rectRightSide 0 c a₁ b₁ ⊆ rotatedRect 0 c a₁ b₁ :=
    fun _ _ _ ha _ hz => ⟨by rw [hz.1, abs_of_nonneg (by linarith)], hz.2⟩
  have hsubB : ∀ c a₁ b₁, 0 ≤ b₁ → rectBottomSide 0 c a₁ b₁ ⊆ rotatedRect 0 c a₁ b₁ :=
    fun _ _ _ hb _ hz => ⟨hz.1, by rw [hz.2, abs_neg, abs_of_nonneg (by linarith)]⟩
  have hsubT : ∀ c a₁ b₁, 0 ≤ b₁ → rectTopSide 0 c a₁ b₁ ⊆ rotatedRect 0 c a₁ b₁ :=
    fun _ _ _ hb _ hz => ⟨hz.1, by rw [hz.2, abs_of_nonneg (by linarith)]⟩
  -- Pairwise intersections of the 4 frame crossings!
  have hkm : 2 * m ≤ k * m := by nlinarith
  have hkn : 2 * n ≤ k * n := by nlinarith
  obtain ⟨vBR, hvBR_B, hvBR_R⟩ := overlapping_rect_crossings_share_vertex T 0
    (c₁ := b) (c₂ := b) (ω₁ := ω) (ω₂ := ω) hBm_nn (le_of_lt hn_pos) (le_of_lt hm_pos) hBn_nn
    (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    hlB hwB hiB hsBL hsBR hlR hwR hiR hsRB hsRT
  obtain ⟨vTR, hvTR_T, hvTR_R⟩ := overlapping_rect_crossings_share_vertex T 0
    (c₁ := b) (c₂ := b) (ω₁ := ω) (ω₂ := ω) hBm_nn (le_of_lt hn_pos) (le_of_lt hm_pos) hBn_nn
    (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    hlT hwT hiT hsTL hsTR hlR hwR hiR hsRB hsRT
  obtain ⟨vTL, hvTL_T, hvTL_L⟩ := overlapping_rect_crossings_share_vertex T 0
    (c₁ := b) (c₂ := b) (ω₁ := ω) (ω₂ := ω) hBm_nn (le_of_lt hn_pos) (le_of_lt hm_pos) hBn_nn
    (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    hlT hwT hiT hsTL hsTR hlL hwL hiL hsLB hsLT
  obtain ⟨vBL, hvBL_B, hvBL_L⟩ := overlapping_rect_crossings_share_vertex T 0
    (c₁ := b) (c₂ := b) (ω₁ := ω) (ω₂ := ω) hBm_nn (le_of_lt hn_pos) (le_of_lt hm_pos) hBn_nn
    (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    hlB hwB hiB hsBL hsBR hlL hwL hiL hsLB hsLT
  -- Coordinate bounds for every vertex in each of the 4 crossings!
  have hB_pos : ∀ v ∈ lB, |(T.pos v).re| ≤ (k + 0.65) * m ∧
      -(k + 0.55) * n ≤ (T.pos v).im ∧ (T.pos v).im ≤ -(k - 0.55) * n := by
    intro v hv
    have h := crossing_verts_near_rect0 T (hsubL _ _ _ hBm_nn) (hsubR _ _ _ hBm_nn)
      hlB hwB hiB hsBL hsBR v hv
    have hr := abs_le.mp h.1; have hi' := abs_le.mp h.2
    simp only [Complex.sub_re, Complex.sub_im] at hr hi'
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hT_pos : ∀ v ∈ lT, |(T.pos v).re| ≤ (k + 0.65) * m ∧
      (k - 0.55) * n ≤ (T.pos v).im ∧ (T.pos v).im ≤ (k + 0.55) * n := by
    intro v hv
    have h := crossing_verts_near_rect0 T (hsubL _ _ _ hBm_nn) (hsubR _ _ _ hBm_nn)
      hlT hwT hiT hsTL hsTR v hv
    have hr := abs_le.mp h.1; have hi' := abs_le.mp h.2
    simp only [Complex.sub_re, Complex.sub_im] at hr hi'
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hL_pos : ∀ v ∈ lL, -(k + 0.55) * m ≤ (T.pos v).re ∧ (T.pos v).re ≤ -(k - 0.55) * m ∧
      |(T.pos v).im| ≤ (k + 0.65) * n := by
    intro v hv
    have h := crossing_verts_near_rect0 T (hsubB _ _ _ hBn_nn) (hsubT _ _ _ hBn_nn)
      hlL hwL hiL hsLB hsLT v hv
    have hr := abs_le.mp h.1; have hi' := abs_le.mp h.2
    simp only [Complex.sub_re, Complex.sub_im] at hr hi'
    exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hR_pos : ∀ v ∈ lR, (k - 0.55) * m ≤ (T.pos v).re ∧ (T.pos v).re ≤ (k + 0.55) * m ∧
      |(T.pos v).im| ≤ (k + 0.65) * n := by
    intro v hv
    have h := crossing_verts_near_rect0 T (hsubB _ _ _ hBn_nn) (hsubT _ _ _ hBn_nn)
      hlR hwR hiR hsRB hsRT v hv
    have hr := abs_le.mp h.1; have hi' := abs_le.mp h.2
    simp only [Complex.sub_re, Complex.sub_im] at hr hi'
    exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  -- Build closed walk `W` around the 4 corners `vBL → vBR → vTR → vTL → vBL`!
  obtain ⟨sB, hsB_len, hsB_w, hsB_sub, hsB_0, hsB_end⟩ := subwalk_between hwB hvBL_B hvBR_B
  obtain ⟨sR, hsR_len, hsR_w, hsR_sub, hsR_0, hsR_end⟩ := subwalk_between hwR hvBR_R hvTR_R
  obtain ⟨sT, hsT_len, hsT_w, hsT_sub, hsT_0, hsT_end⟩ := subwalk_between hwT hvTR_T hvTL_T
  obtain ⟨sL, hsL_len, hsL_w, hsL_sub, hsL_0, hsL_end⟩ := subwalk_between hwL hvTL_L hvBL_L
  have hQ3 : (T.pos vBL).re < 0 ∧ (T.pos vBL).im < 0 :=
    ⟨by nlinarith [(hL_pos vBL hvBL_L).2.1], by nlinarith [(hB_pos vBL hvBL_B).2.2]⟩
  have hQ4 : 0 < (T.pos vBR).re ∧ (T.pos vBR).im < 0 :=
    ⟨by nlinarith [(hR_pos vBR hvBR_R).1], by nlinarith [(hB_pos vBR hvBR_B).2.2]⟩
  have hQ1 : 0 < (T.pos vTR).re ∧ 0 < (T.pos vTR).im :=
    ⟨by nlinarith [(hR_pos vTR hvTR_R).1], by nlinarith [(hT_pos vTR hvTR_T).2.1]⟩
  have hQ2 : (T.pos vTL).re < 0 ∧ 0 < (T.pos vTL).im :=
    ⟨by nlinarith [(hL_pos vTL hvTL_L).2.1], by nlinarith [(hT_pos vTL hvTL_T).2.1]⟩
  have hsB_2 : 2 ≤ sB.length := by
    by_contra h; have h1 : sB.length = 1 := by omega
    have heq : vBL = vBR := by rw [← hsB_0, ← hsB_end]; congr 1; omega
    rw [heq] at hQ3; linarith [hQ3.1, hQ4.1]
  have hsR_2 : 2 ≤ sR.length := by
    by_contra h; have h1 : sR.length = 1 := by omega
    have heq : vBR = vTR := by rw [← hsR_0, ← hsR_end]; congr 1; omega
    rw [heq] at hQ4; linarith [hQ4.2, hQ1.2]
  have hsT_2 : 2 ≤ sT.length := by
    by_contra h; have h1 : sT.length = 1 := by omega
    have heq : vTR = vTL := by rw [← hsT_0, ← hsT_end]; congr 1; omega
    rw [heq] at hQ1; linarith [hQ1.1, hQ2.1]
  have hsL_2 : 2 ≤ sL.length := by
    by_contra h; have h1 : sL.length = 1 := by omega
    have heq : vTL = vBL := by rw [← hsL_0, ← hsL_end]; congr 1; omega
    rw [heq] at hQ2; linarith [hQ2.2, hQ3.2]
  let pB' := sB.dropLast; let pR' := sR.dropLast; let pT' := sT.dropLast; let pL' := sL.dropLast
  let W : List T.V := pB' ++ pR' ++ pT' ++ pL'
  have hpB_len : pB'.length = sB.length - 1 := List.length_dropLast
  have hpR_len : pR'.length = sR.length - 1 := List.length_dropLast
  have hpT_len : pT'.length = sT.length - 1 := List.length_dropLast
  have hpL_len : pL'.length = sL.length - 1 := List.length_dropLast
  have hW_len : W.length = pB'.length + pR'.length + pT'.length + pL'.length := by
    simp [W, List.length_append, Nat.add_assoc]
  have hW_pos : 1 ≤ W.length := by omega
  have hW_prop : ∀ v ∈ W, ω v = b ∧
      |(T.pos v).re| ≤ (k + 0.65) * m ∧ |(T.pos v).im| ≤ (k + 0.65) * n ∧
      ((k - 0.55) * m ≤ |(T.pos v).re| ∨ (k - 0.55) * n ≤ |(T.pos v).im|) := by
    intro v hv
    simp only [W, List.mem_append] at hv
    rcases hv with ((h | h) | h) | h
    · have hp := hB_pos v (hsB_sub v (List.dropLast_subset _ h))
      exact ⟨hcB v (hsB_sub v (List.dropLast_subset _ h)), hp.1,
        abs_le.mpr ⟨by linarith, by linarith⟩, Or.inr (by linarith [neg_le_abs (T.pos v).im])⟩
    · have hp := hR_pos v (hsR_sub v (List.dropLast_subset _ h))
      exact ⟨hcR v (hsR_sub v (List.dropLast_subset _ h)),
        abs_le.mpr ⟨by linarith, by linarith⟩, hp.2.2, Or.inl (by linarith [le_abs_self (T.pos v).re])⟩
    · have hp := hT_pos v (hsT_sub v (List.dropLast_subset _ h))
      exact ⟨hcT v (hsT_sub v (List.dropLast_subset _ h)), hp.1,
        abs_le.mpr ⟨by linarith, by linarith⟩, Or.inr (by linarith [le_abs_self (T.pos v).im])⟩
    · have hp := hL_pos v (hsL_sub v (List.dropLast_subset _ h))
      exact ⟨hcL v (hsL_sub v (List.dropLast_subset _ h)),
        abs_le.mpr ⟨by linarith, by linarith⟩, hp.2.2, Or.inl (by linarith [neg_le_abs (T.pos v).re])⟩
  have hgetW_B : ∀ (i : ℕ) (hi : i < pB'.length), W[i]'(by omega) = sB[i]'(by omega) := fun i hi => by
    simp only [W]; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_left hi, List.getElem_dropLast]
  have hgetW_R : ∀ (i : ℕ) (h1 : pB'.length ≤ i) (h2 : i < pB'.length + pR'.length),
      W[i]'(by omega) = sR[i - pB'.length]'(by omega) := fun i h1 h2 => by
    simp only [W]; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_right h1, List.getElem_dropLast]
  have hgetW_T : ∀ (i : ℕ) (h1 : pB'.length + pR'.length ≤ i) (h2 : i < pB'.length + pR'.length + pT'.length),
      W[i]'(by omega) = sT[i - (pB'.length + pR'.length)]'(by omega) := fun i h1 h2 => by
    simp only [W]; rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
      List.getElem_dropLast]; simp only [List.length_append]
  have hgetW_L : ∀ (i : ℕ) (h1 : pB'.length + pR'.length + pT'.length ≤ i) (h2 : i < W.length),
      W[i]'h2 = sL[i - (pB'.length + pR'.length + pT'.length)]'(by omega) := fun i h1 h2 => by
    simp only [W]; rw [List.getElem_append_right (by simp; omega), List.getElem_dropLast]
    simp only [List.length_append]
  have hW_edge_B : ∀ (i : ℕ) (hi : i < pB'.length),
      W[i]'(by omega) = sB[i]'(by omega) ∧
      W[(i + 1) % W.length]'(Nat.mod_lt _ (by omega)) = sB[i + 1]'(by omega) := by
    intro i hi; refine ⟨hgetW_B i hi, ?_⟩
    trans W[i + 1]'(by omega)
    · congr 1; exact Nat.mod_eq_of_lt (by omega)
    · by_cases h1' : i + 1 < pB'.length
      · exact hgetW_B (i + 1) h1'
      · rw [hgetW_R (i + 1) (by omega) (by omega)]
        trans sR[0]'(by omega)
        · congr 1; omega
        · rw [hsR_0, ← hsB_end]; congr 1; omega
  have hW_edge_R : ∀ (i : ℕ) (hi : i < pR'.length),
      W[pB'.length + i]'(by omega) = sR[i]'(by omega) ∧
      W[(pB'.length + i + 1) % W.length]'(Nat.mod_lt _ (by omega)) = sR[i + 1]'(by omega) := by
    intro i hi; refine ⟨by rw [hgetW_R (pB'.length + i) (by omega) (by omega)]; congr 1; omega, ?_⟩
    trans W[pB'.length + i + 1]'(by omega)
    · congr 1; exact Nat.mod_eq_of_lt (by omega)
    · by_cases h2' : i + 1 < pR'.length
      · rw [hgetW_R (pB'.length + i + 1) (by omega) (by omega)]; congr 1; omega
      · rw [hgetW_T (pB'.length + i + 1) (by omega) (by omega)]
        trans sT[0]'(by omega)
        · congr 1; omega
        · rw [hsT_0, ← hsR_end]; congr 1; omega
  have hW_edge_T : ∀ (i : ℕ) (hi : i < pT'.length),
      W[pB'.length + pR'.length + i]'(by omega) = sT[i]'(by omega) ∧
      W[(pB'.length + pR'.length + i + 1) % W.length]'(Nat.mod_lt _ (by omega)) = sT[i + 1]'(by omega) := by
    intro i hi
    refine ⟨by rw [hgetW_T (pB'.length + pR'.length + i) (by omega) (by omega)]; congr 1; omega, ?_⟩
    trans W[pB'.length + pR'.length + i + 1]'(by omega)
    · congr 1; exact Nat.mod_eq_of_lt (by omega)
    · by_cases h3' : i + 1 < pT'.length
      · rw [hgetW_T (pB'.length + pR'.length + i + 1) (by omega) (by omega)]; congr 1; omega
      · rw [hgetW_L (pB'.length + pR'.length + i + 1) (by omega) (by omega)]
        trans sL[0]'(by omega)
        · congr 1; omega
        · rw [hsL_0, ← hsT_end]; congr 1; omega
  have hW_edge_L : ∀ (i : ℕ) (hi : i < pL'.length),
      W[pB'.length + pR'.length + pT'.length + i]'(by omega) = sL[i]'(by omega) ∧
      W[(pB'.length + pR'.length + pT'.length + i + 1) % W.length]'(Nat.mod_lt _ (by omega)) = sL[i + 1]'(by omega) := by
    intro i hi
    have hL1 : W[pB'.length + pR'.length + pT'.length + i]'(by omega) = sL[i]'(by omega) := by
      rw [hgetW_L (pB'.length + pR'.length + pT'.length + i) (by omega) (by omega)]
      congr 1; omega
    refine ⟨hL1, ?_⟩
    by_cases h4' : i + 1 < pL'.length
    · have hidx : W[(pB'.length + pR'.length + pT'.length + i + 1) % W.length]'(Nat.mod_lt _ (by omega)) =
          W[pB'.length + pR'.length + pT'.length + i + 1]'(by omega) := by
        congr 1; exact Nat.mod_eq_of_lt (by omega)
      rw [hidx, hgetW_L (pB'.length + pR'.length + pT'.length + i + 1) (by omega) (by omega)]
      congr 1; omega
    · have hmod0 : (pB'.length + pR'.length + pT'.length + i + 1) % W.length = 0 := by
        rw [show pB'.length + pR'.length + pT'.length + i + 1 = W.length by omega, Nat.mod_self]
      have hidx : W[(pB'.length + pR'.length + pT'.length + i + 1) % W.length]'(Nat.mod_lt _ (by omega)) =
          W[0]'(by omega) := by congr 1
      rw [hidx, hgetW_B 0 (by omega), hsB_0, ← hsL_end]; congr 1; omega
  have hW_adj : ∀ i : Fin W.length,
      T.G.Adj W[i.val] (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (by omega))) := by
    intro i
    by_cases h1 : i.val < pB'.length
    · have he := hW_edge_B i.val h1; rw [he.1, he.2]; exact hsB_w i.val (by omega)
    · by_cases h2 : i.val < pB'.length + pR'.length
      · have he := hW_edge_R (i.val - pB'.length) (by omega)
        have h1' : W[i.val] = sR[i.val - pB'.length]'(by omega) := by
          trans W[pB'.length + (i.val - pB'.length)]'(by omega); · congr 1; omega
          exact he.1
        have h2' : W[(i.val + 1) % W.length]'(Nat.mod_lt _ (by omega)) = sR[i.val - pB'.length + 1]'(by omega) := by
          trans W[(pB'.length + (i.val - pB'.length) + 1) % W.length]'(Nat.mod_lt _ (by omega))
          · congr 1; congr 1; omega
          exact he.2
        rw [h1', h2']; exact hsR_w (i.val - pB'.length) (by omega)
      · by_cases h3 : i.val < pB'.length + pR'.length + pT'.length
        · have he := hW_edge_T (i.val - (pB'.length + pR'.length)) (by omega)
          have h1' : W[i.val] = sT[i.val - (pB'.length + pR'.length)]'(by omega) := by
            trans W[pB'.length + pR'.length + (i.val - (pB'.length + pR'.length))]'(by omega)
            · congr 1; omega
            exact he.1
          have h2' : W[(i.val + 1) % W.length]'(Nat.mod_lt _ (by omega)) =
              sT[i.val - (pB'.length + pR'.length) + 1]'(by omega) := by
            trans W[(pB'.length + pR'.length + (i.val - (pB'.length + pR'.length)) + 1) % W.length]'(Nat.mod_lt _ (by omega))
            · congr 1; congr 1; omega
            exact he.2
          rw [h1', h2']; exact hsT_w (i.val - (pB'.length + pR'.length)) (by omega)
        · have he := hW_edge_L (i.val - (pB'.length + pR'.length + pT'.length)) (by omega)
          have h1' : W[i.val] = sL[i.val - (pB'.length + pR'.length + pT'.length)]'(by omega) := by
            trans W[pB'.length + pR'.length + pT'.length + (i.val - (pB'.length + pR'.length + pT'.length))]'(by omega)
            · congr 1; omega
            exact he.1
          have h2' : W[(i.val + 1) % W.length]'(Nat.mod_lt _ (by omega)) =
              sL[i.val - (pB'.length + pR'.length + pT'.length) + 1]'(by omega) := by
            trans W[(pB'.length + pR'.length + pT'.length + (i.val - (pB'.length + pR'.length + pT'.length)) + 1) % W.length]'(Nat.mod_lt _ (by omega))
            · congr 1; congr 1; omega
            exact he.2
          rw [h1', h2']; exact hsL_w (i.val - (pB'.length + pR'.length + pT'.length)) (by omega)
  have hW_avoid0 : ∀ i : Fin W.length,
      (0 : ℂ) ∉ closedSeg (T.pos W[i.val]) (T.pos (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (by omega)))) := by
    intro i ⟨s, hs0, hs1, hzero⟩
    have hp := (hW_prop W[i.val] (List.getElem_mem _)).2.2.2
    have hnorm : (k - 0.55) * n ≤ ‖T.pos W[i.val]‖ := by
      rcases hp with h | h
      · exact le_trans (mul_le_mul_of_nonneg_left hnm (by linarith)) (le_trans h (Complex.abs_re_le_norm _))
      · exact le_trans h (Complex.abs_im_le_norm _)
    have hed := T.edge_norm_le_dMax (hW_adj i)
    have hsub : T.pos W[i.val] = -(s : ℂ) * (T.pos (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (by omega))) - T.pos W[i.val]) := by
      push_cast at hzero; linear_combination -hzero
    have hle : ‖T.pos W[i.val]‖ ≤ T.dMax := by
      rw [hsub, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
      have h1 := mul_le_mul_of_nonneg_left hed hs0
      have h2 := mul_le_mul_of_nonneg_right hs1 (le_of_lt hd_pos)
      linarith
    linarith
  have hW_wind : windingSum (W.map T.pos) 0 = 2 * Real.pi := by
    let f : ℕ → ℝ := fun idx =>
      if h : idx < W.length then
        Complex.arg ((T.pos (W[(idx + 1) % W.length]'(Nat.mod_lt _ (by omega))) - 0) /
          (T.pos (W[idx]'h) - 0))
      else 0
    have hsum_range : windingSum (W.map T.pos) 0 = ∑ idx ∈ Finset.range W.length, f idx := by
      unfold windingSum
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_nbij (fun k : Fin (W.map T.pos).length => (⟨k.val, by simpa using k.isLt⟩ : Fin W.length))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ => ⟨⟨k.val, by simp⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
        (fun k _ => by
          have hk : k.val < W.length := by simpa using k.isLt
          simp only [f, hk, ↓reduceDIte, List.getElem_map, List.length_map])
    rw [hsum_range, hW_len, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
    have hpiece : ∀ (off : ℕ) (seg p : List T.V) (e : ℂ)
        (_he : e ≠ 0) (hseg : 2 ≤ seg.length) (hp : p.length = seg.length - 1) (hle : off + p.length ≤ W.length)
        (_hedge : ∀ i (hi : i < p.length), W[off + i]'(by omega) = seg[i]'(by omega) ∧
          W[(off + i + 1) % W.length]'(Nat.mod_lt _ (by omega)) = seg[i + 1]'(by omega))
        (_hpos : ∀ v ∈ seg, 0 < (e * (T.pos v - 0)).re),
        ∑ i ∈ Finset.range p.length, f (off + i) =
          Complex.arg (e * (T.pos (seg[seg.length - 1]'(by omega)) - 0)) -
          Complex.arg (e * (T.pos (seg[0]'(by omega)) - 0)) := by
      intro off seg p e he hseg hp hle hedge hpos
      have htel := walk_arg_telescope he (pts := seg.map T.pos) (x := 0) (by simp; omega)
        (fun z hz => by rcases List.mem_map.mp hz with ⟨v, hv, rfl⟩; exact hpos v hv)
      simp only [List.length_map, List.getElem_map] at htel
      rw [← htel, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_nbij (fun k : Fin p.length => (⟨k.val, by simp; omega⟩ : Fin ((seg.map T.pos).length - 1)))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ => ⟨⟨k.val, by have := k.isLt; simp at this; omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
        (fun k _ => by
          have hk := k.isLt
          have hltW : off + k.val < W.length := by omega
          have he' := hedge k.val hk
          simp only [f, hltW, ↓reduceDIte, List.getElem_map]
          rw [he'.1, he'.2])
    have hPB := hpiece 0 sB pB' Complex.I Complex.I_ne_zero hsB_2 hpB_len (by omega)
      (fun i hi => by simpa using hW_edge_B i hi)
      (fun v hv => by simp only [sub_zero, Complex.I_mul_re]; linarith [(hB_pos v (hsB_sub v hv)).2.2])
    have hPR := hpiece pB'.length sR pR' 1 one_ne_zero hsR_2 hpR_len (by omega) hW_edge_R
      (fun v hv => by simp only [sub_zero, one_mul]; linarith [(hR_pos v (hsR_sub v hv)).1])
    have hPT := hpiece (pB'.length + pR'.length) sT pT' (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
      hsT_2 hpT_len (by omega) hW_edge_T
      (fun v hv => by simp only [sub_zero, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]; linarith [(hT_pos v (hsT_sub v hv)).2.1])
    have hPL := hpiece (pB'.length + pR'.length + pT'.length) sL pL' (-1) (neg_ne_zero.mpr one_ne_zero)
      hsL_2 hpL_len (by omega) hW_edge_L
      (fun v hv => by simp only [sub_zero, neg_mul, one_mul, Complex.neg_re]; linarith [(hL_pos v (hsL_sub v hv)).2.1])
    simp only [zero_add, sub_zero, hsB_0, hsB_end, hsR_0, hsR_end, hsT_0, hsT_end, hsL_0, hsL_end,
      one_mul, neg_one_mul] at hPB hPR hPT hPL
    rw [hPB, hPR, hPT, hPL]
    have h1 := arg_I_mul_sub_arg_of_Q4 hQ4.1 hQ4.2
    have h2 := arg_sub_arg_neg_I_mul_of_Q1 hQ1.1 hQ1.2
    have h3 := arg_neg_I_mul_sub_arg_neg_of_Q2 hQ2.1 hQ2.2
    have h4 := arg_neg_sub_arg_I_mul_of_Q3 hQ3.1 hQ3.2
    linarith
  obtain ⟨cyc₀, hlen₀, hnd₀, hsub₀, hadj₀, hwind₀⟩ :=
    extract_simple_cycle_nonzero_winding T 0 W.length W rfl hW_pos hW_adj hW_avoid0
      (by rw [hW_wind]; positivity)
  have hcyc₀ : T.IsSimplePrimalCycle cyc₀ := ⟨hlen₀, hnd₀, hadj₀⟩
  obtain ⟨cyc, hcyc, hccw, hmem_eq, htrace_eq, hwind_eq⟩ := T.orient_lexMaxCCW hcyc₀
  have hcyc_prop : ∀ v ∈ cyc, ω v = b ∧
      |(T.pos v).re| ≤ (k + 0.65) * m ∧ |(T.pos v).im| ≤ (k + 0.65) * n ∧
      ((k - 0.55) * m ≤ |(T.pos v).re| ∨ (k - 0.55) * n ≤ |(T.pos v).im|) := fun v hv =>
    hW_prop v (hsub₀ v ((hmem_eq v).mp hv))
  have h0_not_trace0 : (0 : ℂ) ∉ polyTrace (cyc₀.map T.pos) := by
    rintro ⟨i, s, hs0, hs1, hzero⟩
    simp only [List.length_map, List.getElem_map] at hzero
    have hp := (hW_prop cyc₀[i.val] (hsub₀ _ (List.getElem_mem _))).2.2.2
    have hnorm : (k - 0.55) * n ≤ ‖T.pos cyc₀[i.val]‖ := by
      rcases hp with h | h
      · exact le_trans (mul_le_mul_of_nonneg_left hnm (by linarith)) (le_trans h (Complex.abs_re_le_norm _))
      · exact le_trans h (Complex.abs_im_le_norm _)
    have hed := T.edge_norm_le_dMax (hadj₀ ⟨i.val, by simpa using i.isLt⟩)
    have hsub : T.pos cyc₀[i.val] =
        -(s : ℂ) * (T.pos (cyc₀[(i.val + 1) % cyc₀.length]'(Nat.mod_lt _ (by omega))) - T.pos cyc₀[i.val]) := by
      push_cast at hzero; linear_combination -hzero
    have hle : ‖T.pos cyc₀[i.val]‖ ≤ T.dMax := by
      rw [hsub, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
      have h1 := mul_le_mul_of_nonneg_left hed hs0
      have h2 := mul_le_mul_of_nonneg_right hs1 (le_of_lt hd_pos)
      linarith
    linarith
  have h0_wind : windingSum (cyc.map T.pos) 0 = 2 * Real.pi := by
    have hne : windingSum (cyc.map T.pos) 0 ≠ 0 := by
      rcases hwind_eq 0 h0_not_trace0 with h | h
      · rwa [h]
      · rw [h]; exact neg_ne_zero.mpr hwind₀
    rcases windingSum_eq_zero_or_two_pi hccw (htrace_eq ▸ h0_not_trace0) with h0 | h2
    · exact absurd h0 hne
    · exact h2
  exact ⟨cyc, hcyc, hccw, hcyc_prop, h0_wind⟩

/-! ### 3. Coupling, Area Bound, and Lemma 2.12 (`bounded_aspect_ratio_of_br`) -/

/-- Under `T.critMeasure` (`p = 1/2`), any event `E` depending on a finite set `S` covered
injectively by `ιV : T_sph.V → Option T.V` has probability equal to the uniform fraction of
configurations on `T_sph.V → Bool` whose lift belongs to `E`. -/
lemma critMeasure_eq_uniform_sphere (T : PeriodicTriangulation)
    (T_sph : FiniteSphericalTriangulation) (ιV : T_sph.V → Option T.V)
    (S : Finset T.V) (E : Set (T.V → Bool)) (hE_dep : DependsOnFinset E S)
    (hinj : ∀ v₁ v₂ u, ιV v₁ = some u → ιV v₂ = some u → v₁ = v₂)
    (hcov : ∀ u ∈ S, ∃ v : T_sph.V, ιV v = some u) :
    (T.critMeasure).real E =
      (1 / (2 ^ Fintype.card T_sph.V : ℝ)) *
        ((Finset.univ.filter fun ω : T_sph.V → Bool =>
          (fun u : T.V => if h : ∃ v : T_sph.V, ιV v = some u then ω h.choose else false) ∈ E).card : ℝ) := by
  let lift : (T_sph.V → Bool) → (T.V → Bool) := fun ω u =>
    if h : ∃ v : T_sph.V, ιV v = some u then ω h.choose else false
  change (T.critMeasure).real E =
    (1 / (2 ^ Fintype.card T_sph.V : ℝ)) *
      ((Finset.univ.filter fun ω : T_sph.V → Bool => lift ω ∈ E).card : ℝ)
  rw [PeriodicTriangulation.critMeasure, PeriodicTriangulation.percMeasure,
    infinitePi_bernoulli_real_eq_finBoolProb PeriodicTriangulation.halfParam S E hE_dep]
  unfold finBoolProb finBoolExp
  have hwt : ∀ f : S → Bool, (∏ v : S, bitWeight PeriodicTriangulation.halfParam (f v)) =
      (1 / 2 : ℝ) ^ S.card := by
    intro f
    have h1 : ∀ b : Bool, bitWeight PeriodicTriangulation.halfParam b = (1 / 2 : ℝ) := by
      intro b; cases b <;> norm_num [bitWeight, PeriodicTriangulation.halfParam]
    simp [h1]
  simp_rw [hwt, ← Finset.mul_sum]
  -- Partition `T_sph.V` into `S_sph` (bijecting with `S`) and its complement `R_sph`!
  let emb : S → T_sph.V := fun u => (hcov u.1 u.2).choose
  have hemb_spec : ∀ u : S, ιV (emb u) = some u.1 := fun u => (hcov u.1 u.2).choose_spec
  have hemb_inj : Function.Injective emb := fun u₁ u₂ h => by
    have := (hemb_spec u₁).symm.trans ((congrArg ιV h).trans (hemb_spec u₂))
    exact Subtype.ext (Option.some.inj this)
  let S_sph : Finset T_sph.V := Finset.univ.image emb
  have hS_sph_card : S_sph.card = S.card := by
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_coe]
  let R_sph : Finset T_sph.V := Finset.univ \ S_sph
  have hR_card : R_sph.card + S.card = Fintype.card T_sph.V := by
    have hsub : S_sph ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_univ, hS_sph_card] at hc
    exact hc
  -- Biject `(T_sph.V → Bool) ≃ (S → Bool) × (R_sph → Bool)`!
  let splitEquiv : (T_sph.V → Bool) ≃ (S → Bool) × (R_sph → Bool) :=
    { toFun := fun ω => (fun u => ω (emb u), fun r => ω r.1)
      invFun := fun ⟨f, g⟩ v =>
        if h : v ∈ S_sph then
          f (Finset.mem_image.mp h).choose
        else
          g ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩⟩
      left_inv := fun ω => by
        funext v
        by_cases h : v ∈ S_sph
        · simp only [h, ↓reduceDIte]
          have hspec := (Finset.mem_image.mp h).choose_spec.2
          rw [hspec]
        · simp [h]
      right_inv := fun ⟨f, g⟩ => by
        ext u
        · have hmem : emb u ∈ S_sph := Finset.mem_image_of_mem emb (Finset.mem_univ u)
          simp only [hmem, ↓reduceDIte]
          congr 1
          exact hemb_inj (Finset.mem_image.mp hmem).choose_spec.2
        · have hnot : u.1 ∉ S_sph := (Finset.mem_sdiff.mp u.2).2
          simp [hnot] }
  -- `lift ω ∈ E ↔ extendFalse S (splitEquiv ω).1 ∈ E`!
  have hlift_iff : ∀ ω : T_sph.V → Bool, lift ω ∈ E ↔ extendFalse S (splitEquiv ω).1 ∈ E := by
    intro ω
    apply hE_dep
    intro u hu
    simp only [lift, extendFalse, hu, ↓reduceDIte, splitEquiv, Equiv.coe_fn_mk]
    have hex : ∃ v : T_sph.V, ιV v = some u := hcov u hu
    rw [dif_pos hex]
  -- Count the filtered cardinality via `splitEquiv`!
  have hcard : (Finset.univ.filter fun ω : T_sph.V → Bool => lift ω ∈ E).card =
      2 ^ R_sph.card * (Finset.univ.filter fun f : S → Bool => extendFalse S f ∈ E).card := by
    have hbij : (Finset.univ.filter fun ω : T_sph.V → Bool => lift ω ∈ E).card =
        (Finset.univ.filter fun p : (S → Bool) × (R_sph → Bool) => extendFalse S p.1 ∈ E).card := by
      refine Finset.card_bij (fun ω _ => splitEquiv ω)
        (fun ω hω => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlift_iff ω).mp (Finset.mem_filter.mp hω).2⟩)
        (fun _ _ _ _ h => splitEquiv.injective h)
        (fun p hp => ⟨splitEquiv.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hlift_iff, Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hp).2⟩,
          Equiv.apply_symm_apply _ _⟩)
    rw [hbij]
    have hprod : (Finset.univ.filter fun p : (S → Bool) × (R_sph → Bool) => extendFalse S p.1 ∈ E) =
        (Finset.univ.filter fun f : S → Bool => extendFalse S f ∈ E) ×ˢ (Finset.univ : Finset (R_sph → Bool)) := by
      ext ⟨f, g⟩; simp
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, mul_comm]
  have hsum_card : (∑ f : S → Bool, if extendFalse S f ∈ E then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun f : S → Bool => extendFalse S f ∈ E).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun f _ => by split_ifs <;> simp
  rw [hsum_card, hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← hR_card, pow_add, one_div_pow]
  have h2R : (2 : ℝ) ^ R_sph.card ≠ 0 := by positivity
  have h2S : (2 : ℝ) ^ S.card ≠ 0 := by positivity
  field_simp [h2R, h2S]

/-- Minimum triangle area `T.aMin` is positive and lower-bounds every triangle's signed area. -/
lemma PeriodicTriangulation.aMin_pos (T : PeriodicTriangulation) : 0 < T.aMin := by
  unfold PeriodicTriangulation.aMin
  rw [Finset.lt_inf'_iff]
  intro t _
  have ht : 0 < triSignedArea (T.triPos t) := T.tri_pos_area t
  unfold triArea
  rw [abs_of_pos ht]
  exact ht

lemma PeriodicTriangulation.aMin_le_triSignedArea (T : PeriodicTriangulation) (t : T.F) :
    T.aMin ≤ triSignedArea (T.triPos t) := by
  obtain ⟨⟨a, t₀⟩, ⟨ht₀, rfl⟩, _⟩ := T.fundFaces_tile t
  have hshift : triSignedArea (T.triPos (T.shiftF a t₀)) = triSignedArea (T.triPos t₀) := by
    unfold triSignedArea PeriodicTriangulation.triPos
    have hpos : ∀ j : Fin 3, T.pos (T.triVerts (T.shiftF a t₀) j) =
        T.pos (T.triVerts t₀ j) + (a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂ := fun j => by
      rw [T.shiftF_verts, T.shiftV_pos]
    simp only [hpos]
    have h1 : T.pos (T.triVerts t₀ 1) + (a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂ -
        (T.pos (T.triVerts t₀ 0) + (a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂) =
        T.pos (T.triVerts t₀ 1) - T.pos (T.triVerts t₀ 0) := by ring
    have h2 : T.pos (T.triVerts t₀ 2) + (a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂ -
        (T.pos (T.triVerts t₀ 0) + (a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂) =
        T.pos (T.triVerts t₀ 2) - T.pos (T.triVerts t₀ 0) := by ring
    rw [h1, h2]
  have ht₀_pos : 0 < triSignedArea (T.triPos t₀) := T.tri_pos_area t₀
  rw [hshift, ← abs_of_pos ht₀_pos]
  exact Finset.inf'_le (fun u => triArea (T.triPos u)) ht₀

/-- Exact triangle Lebesgue integral `∫ p in openTriProd v, (1 : ℝ) = triSignedArea v` via
`triangle_green_re` applied to `A(x) = 1, B(y) = y`! -/
private lemma integral_one_openTriProd (v : Fin 3 → ℂ) (harea : 0 < triSignedArea v) :
    ∫ _p in openTriProd v, (1 : ℝ) = triSignedArea v := by
  have hg := triangle_green_re v harea (fun _ => 1) (fun _ => 0) (fun y => y) (fun _ => 1)
    (fun _ => hasDerivAt_const _ _) (fun y => hasDerivAt_id y) continuous_const continuous_const
  simp only [one_mul] at hg
  have hedge : ∀ z w : ℂ, edgeLineInt (fun p => p.2) z w =
      (w.re - z.re) * ((z.im + w.im) / 2) := by
    intro z w
    unfold edgeLineInt
    have him : ∀ u : ℝ,
        (((1 - u : ℝ) : ℂ) * z + (u : ℂ) * w).im = (1 - u) * z.im + u * w.im := by
      intro u; simp [Complex.add_im]
    simp_rw [him]
    have hint : ∫ u in (0 : ℝ)..1, ((1 - u) * z.im + u * w.im) = (z.im + w.im) / 2 := by
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => (t - t ^ 2 / 2) * z.im + (t ^ 2 / 2) * w.im)
            ((1 - u) * z.im + u * w.im) u := by
        intro u _
        have h1 : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - u) u := by
          have hsub := (hasDerivAt_id' u).sub ((hasDerivAt_pow 2 u).div_const 2)
          convert hsub using 1
          norm_num
        have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) u u := by
          convert (hasDerivAt_pow 2 u).div_const 2 using 1
          norm_num
        exact (h1.mul_const z.im).add (h2.mul_const w.im)
      have hint_c : IntervalIntegrable (fun u : ℝ => (1 - u) * z.im + u * w.im) volume 0 1 :=
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_c]
      ring
    rw [hint, Complex.sub_re]
  rw [Fin.sum_univ_three] at hg
  simp only [Fin.reduceAdd, hedge] at hg
  unfold triSignedArea
  simp only [Complex.sub_re, Complex.sub_im]
  linarith

/-- Any finite set `K : Finset T.F` of faces whose triangles lie inside `[-A, A] × [B₁, B₂]`
satisfies `K.card * T.aMin ≤ (2 * A) * (B₂ - B₁)`. -/
lemma PeriodicTriangulation.card_faces_mul_aMin_le_box (T : PeriodicTriangulation)
    (K : Finset T.F) {A B₁ B₂ : ℝ} (hA : 0 ≤ A) (hB : B₁ ≤ B₂)
    (hbox : ∀ t ∈ K, ∀ j : Fin 3,
      |(T.pos (T.triVerts t j)).re| ≤ A ∧ B₁ ≤ (T.pos (T.triVerts t j)).im ∧
      (T.pos (T.triVerts t j)).im ≤ B₂) :
    (K.card : ℝ) * T.aMin ≤ (2 * A) * (B₂ - B₁) := by
  let Q : Set (ℝ × ℝ) := Set.Icc (-A) A ×ˢ Set.Icc B₁ B₂
  have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hQ_int : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) Q volume :=
    continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hopen_meas : ∀ t ∈ K, MeasurableSet (openTriProd (T.triPos t)) := fun t _ => by
    have ht_pos : 0 < triSignedArea (T.triPos t) := T.tri_pos_area t
    have hD : 0 < 2 * triSignedArea (T.triPos t) := by linarith
    have hEq : openTriProd (T.triPos t) = {p : ℝ × ℝ |
        0 < ((T.triPos t 1 - T.triPos t 0).re * (p.2 - (T.triPos t 0).im) -
             (T.triPos t 1 - T.triPos t 0).im * (p.1 - (T.triPos t 0).re)) ∧
        0 < ((T.triPos t 2 - T.triPos t 1).re * (p.2 - (T.triPos t 1).im) -
             (T.triPos t 2 - T.triPos t 1).im * (p.1 - (T.triPos t 1).re)) ∧
        0 < ((T.triPos t 0 - T.triPos t 2).re * (p.2 - (T.triPos t 2).im) -
             (T.triPos t 0 - T.triPos t 2).im * (p.1 - (T.triPos t 2).re))} := by
      ext ⟨x, y⟩
      simp only [openTriProd, openTriangle, Set.mem_setOf_eq]
      constructor
      · rintro ⟨a, b, c, ha, hb, hc, hsum, hz⟩
        have hre : x = a * (T.triPos t 0).re + b * (T.triPos t 1).re + c * (T.triPos t 2).re := by
          have := congrArg Complex.re hz; simpa [Complex.add_re, Complex.mul_re] using this
        have him : y = a * (T.triPos t 0).im + b * (T.triPos t 1).im + c * (T.triPos t 2).im := by
          have := congrArg Complex.im hz; simpa [Complex.add_im, Complex.mul_im] using this
        have h1 : (T.triPos t 1 - T.triPos t 0).re * (y - (T.triPos t 0).im) -
            (T.triPos t 1 - T.triPos t 0).im * (x - (T.triPos t 0).re) = c * (2 * triSignedArea (T.triPos t)) := by
          simp only [triSignedArea, Complex.sub_re, Complex.sub_im]
          have ha' : a = 1 - b - c := by linarith
          rw [ha'] at hre him; rw [hre, him]; ring
        have h2 : (T.triPos t 2 - T.triPos t 1).re * (y - (T.triPos t 1).im) -
            (T.triPos t 2 - T.triPos t 1).im * (x - (T.triPos t 1).re) = a * (2 * triSignedArea (T.triPos t)) := by
          simp only [triSignedArea, Complex.sub_re, Complex.sub_im]
          have hb' : b = 1 - a - c := by linarith
          rw [hb'] at hre him; rw [hre, him]; ring
        have h3 : (T.triPos t 0 - T.triPos t 2).re * (y - (T.triPos t 2).im) -
            (T.triPos t 0 - T.triPos t 2).im * (x - (T.triPos t 2).re) = b * (2 * triSignedArea (T.triPos t)) := by
          simp only [triSignedArea, Complex.sub_re, Complex.sub_im]
          have hc' : c = 1 - a - b := by linarith
          rw [hc'] at hre him; rw [hre, him]; ring
        exact ⟨by rw [h1]; positivity, by rw [h2]; positivity, by rw [h3]; positivity⟩
      · rintro ⟨hc, ha, hb⟩
        let D := 2 * triSignedArea (T.triPos t)
        let a := ((T.triPos t 2 - T.triPos t 1).re * (y - (T.triPos t 1).im) -
                  (T.triPos t 2 - T.triPos t 1).im * (x - (T.triPos t 1).re)) / D
        let b := ((T.triPos t 0 - T.triPos t 2).re * (y - (T.triPos t 2).im) -
                  (T.triPos t 0 - T.triPos t 2).im * (x - (T.triPos t 2).re)) / D
        let c := ((T.triPos t 1 - T.triPos t 0).re * (y - (T.triPos t 0).im) -
                  (T.triPos t 1 - T.triPos t 0).im * (x - (T.triPos t 0).re)) / D
        refine ⟨a, b, c, div_pos ha hD, div_pos hb hD, div_pos hc hD, ?_, ?_⟩
        · simp only [a, b, c]; rw [← add_div, ← add_div, div_eq_one_iff_eq (ne_of_gt hD)]
          simp only [D, triSignedArea, Complex.sub_re, Complex.sub_im]; ring
        · apply Complex.ext
          · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
            apply mul_right_cancel₀ (ne_of_gt hD)
            have haD : a * D = (T.triPos t 2 - T.triPos t 1).re * (y - (T.triPos t 1).im) -
                (T.triPos t 2 - T.triPos t 1).im * (x - (T.triPos t 1).re) := div_mul_cancel₀ _ (ne_of_gt hD)
            have hbD : b * D = (T.triPos t 0 - T.triPos t 2).re * (y - (T.triPos t 2).im) -
                (T.triPos t 0 - T.triPos t 2).im * (x - (T.triPos t 2).re) := div_mul_cancel₀ _ (ne_of_gt hD)
            have hcD : c * D = (T.triPos t 1 - T.triPos t 0).re * (y - (T.triPos t 0).im) -
                (T.triPos t 1 - T.triPos t 0).im * (x - (T.triPos t 0).re) := div_mul_cancel₀ _ (ne_of_gt hD)
            have hDval : D = ((T.triPos t 1).re - (T.triPos t 0).re) * ((T.triPos t 2).im - (T.triPos t 0).im) -
                ((T.triPos t 1).im - (T.triPos t 0).im) * ((T.triPos t 2).re - (T.triPos t 0).re) := by
              simp only [D, triSignedArea, Complex.sub_re, Complex.sub_im]; ring
            simp only [Complex.sub_re, Complex.sub_im] at haD hbD hcD
            linear_combination -((T.triPos t 0).re * haD + (T.triPos t 1).re * hbD + (T.triPos t 2).re * hcD) + x * hDval
          · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, add_zero]
            apply mul_right_cancel₀ (ne_of_gt hD)
            have haD : a * D = (T.triPos t 2 - T.triPos t 1).re * (y - (T.triPos t 1).im) -
                (T.triPos t 2 - T.triPos t 1).im * (x - (T.triPos t 1).re) := div_mul_cancel₀ _ (ne_of_gt hD)
            have hbD : b * D = (T.triPos t 0 - T.triPos t 2).re * (y - (T.triPos t 2).im) -
                (T.triPos t 0 - T.triPos t 2).im * (x - (T.triPos t 2).re) := div_mul_cancel₀ _ (ne_of_gt hD)
            have hcD : c * D = (T.triPos t 1 - T.triPos t 0).re * (y - (T.triPos t 0).im) -
                (T.triPos t 1 - T.triPos t 0).im * (x - (T.triPos t 0).re) := div_mul_cancel₀ _ (ne_of_gt hD)
            have hDval : D = ((T.triPos t 1).re - (T.triPos t 0).re) * ((T.triPos t 2).im - (T.triPos t 0).im) -
                ((T.triPos t 1).im - (T.triPos t 0).im) * ((T.triPos t 2).re - (T.triPos t 0).re) := by
              simp only [D, triSignedArea, Complex.sub_re, Complex.sub_im]; ring
            simp only [Complex.sub_re, Complex.sub_im] at haD hbD hcD
            linear_combination -((T.triPos t 0).im * haD + (T.triPos t 1).im * hbD + (T.triPos t 2).im * hcD) + y * hDval
    rw [hEq]
    have hc1 : Continuous fun p : ℝ × ℝ =>
        (T.triPos t 1 - T.triPos t 0).re * (p.2 - (T.triPos t 0).im) -
        (T.triPos t 1 - T.triPos t 0).im * (p.1 - (T.triPos t 0).re) := by fun_prop
    have hc2 : Continuous fun p : ℝ × ℝ =>
        (T.triPos t 2 - T.triPos t 1).re * (p.2 - (T.triPos t 1).im) -
        (T.triPos t 2 - T.triPos t 1).im * (p.1 - (T.triPos t 1).re) := by fun_prop
    have hc3 : Continuous fun p : ℝ × ℝ =>
        (T.triPos t 0 - T.triPos t 2).re * (p.2 - (T.triPos t 2).im) -
        (T.triPos t 0 - T.triPos t 2).im * (p.1 - (T.triPos t 2).re) := by fun_prop
    exact ((isOpen_lt continuous_const hc1).inter
      ((isOpen_lt continuous_const hc2).inter (isOpen_lt continuous_const hc3))).measurableSet
  have hsub_Q : ∀ t ∈ K, openTriProd (T.triPos t) ⊆ Q := by
    intro t ht ⟨x, y⟩ ⟨a, b, c, ha, hb, hc, hsum, hz⟩
    have hre : x = a * (T.pos (T.triVerts t 0)).re + b * (T.pos (T.triVerts t 1)).re +
        c * (T.pos (T.triVerts t 2)).re := by
      have := congrArg Complex.re hz; simpa [Complex.add_re, Complex.mul_re, PeriodicTriangulation.triPos] using this
    have him : y = a * (T.pos (T.triVerts t 0)).im + b * (T.pos (T.triVerts t 1)).im +
        c * (T.pos (T.triVerts t 2)).im := by
      have := congrArg Complex.im hz; simpa [Complex.add_im, Complex.mul_im, PeriodicTriangulation.triPos] using this
    have h0 := hbox t ht 0; have h1 := hbox t ht 1; have h2 := hbox t ht 2
    have hr0 := abs_le.mp h0.1; have hr1 := abs_le.mp h1.1; have hr2 := abs_le.mp h2.1
    simp only [Q, Set.mem_prod, Set.mem_Icc]
    have hm0l := mul_le_mul_of_nonneg_left h0.2.1 (le_of_lt ha)
    have hm1l := mul_le_mul_of_nonneg_left h1.2.1 (le_of_lt hb)
    have hm2l := mul_le_mul_of_nonneg_left h2.2.1 (le_of_lt hc)
    have hm0u := mul_le_mul_of_nonneg_left h0.2.2 (le_of_lt ha)
    have hm1u := mul_le_mul_of_nonneg_left h1.2.2 (le_of_lt hb)
    have hm2u := mul_le_mul_of_nonneg_left h2.2.2 (le_of_lt hc)
    have hB1s : a * B₁ + b * B₁ + c * B₁ = B₁ := by linear_combination B₁ * hsum
    have hB2s : a * B₂ + b * B₂ + c * B₂ = B₂ := by linear_combination B₂ * hsum
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by linarith, by linarith⟩⟩
  have hU_sub : (⋃ t ∈ K, openTriProd (T.triPos t)) ⊆ Q := Set.iUnion₂_subset hsub_Q
  have hdisj : Set.PairwiseDisjoint (K : Set T.F) (fun t => openTriProd (T.triPos t)) := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p h1 h2
    exact Set.disjoint_left.mp (T.openTri_disjoint t₁ t₂ hne) h1 h2
  have hsum_eq : ∑ t ∈ K, ∫ _p in openTriProd (T.triPos t), (1 : ℝ) =
      ∫ _p in (⋃ t ∈ K, openTriProd (T.triPos t)), (1 : ℝ) :=
    (integral_biUnion_finset K hopen_meas hdisj (fun t ht => hQ_int.mono_set (hsub_Q t ht))).symm
  have hQ_eval : ∫ _p in Q, (1 : ℝ) = (2 * A) * (B₂ - B₁) := by
    have h1 : Q.indicator (fun _ : ℝ × ℝ => (1 : ℝ)) = fun p =>
        (Set.Icc (-A) A).indicator (fun _ => (1 : ℝ)) p.1 *
        (Set.Icc B₁ B₂).indicator (fun _ => (1 : ℝ)) p.2 := by
      ext ⟨x, y⟩
      by_cases hx : x ∈ Set.Icc (-A) A <;> by_cases hy : y ∈ Set.Icc B₁ B₂
      · have hmem : (x, y) ∈ Q := ⟨hx, hy⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hx, Set.indicator_of_mem hy, mul_one]
      · have hmem : (x, y) ∉ Q := fun h => hy h.2
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hy, mul_zero]
      · have hmem : (x, y) ∉ Q := fun h => hx h.1
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hx, zero_mul]
      · have hmem : (x, y) ∉ Q := fun h => hx h.1
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hx, zero_mul]
    rw [← integral_indicator hQ_meas, h1, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      integral_prod_mul, integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hB]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  calc (K.card : ℝ) * T.aMin = ∑ _t ∈ K, T.aMin := by simp
    _ ≤ ∑ t ∈ K, triSignedArea (T.triPos t) := Finset.sum_le_sum fun t _ => T.aMin_le_triSignedArea t
    _ = ∑ t ∈ K, ∫ _p in openTriProd (T.triPos t), (1 : ℝ) :=
        Finset.sum_congr rfl fun t _ => (integral_one_openTriProd (T.triPos t) (T.tri_pos_area t)).symm
    _ = ∫ _p in (⋃ t ∈ K, openTriProd (T.triPos t)), (1 : ℝ) := hsum_eq
    _ ≤ ∫ _p in Q, (1 : ℝ) :=
        setIntegral_mono_set hQ_int (Filter.Eventually.of_forall fun _ => by norm_num)
          (MeasureTheory.ae_of_all _ fun _ hp => hU_sub hp)
    _ = (2 * A) * (B₂ - B₁) := hQ_eval

/-- **Any vertex in `T.vertsOfFaces (T.interiorFaces cyc)` has `.re ≤ (T.pos cyc[0]).re`** when
`IsLexMaxCCW (cyc.map T.pos)`! -/
private lemma re_le_lexMax_of_mem_vertsOfFaces (T : PeriodicTriangulation)
    {cyc : List T.V} (hcyc : T.IsSimplePrimalCycle cyc) (hccw : IsLexMaxCCW (cyc.map T.pos))
    {v : T.V} (hv : v ∈ T.vertsOfFaces (T.interiorFaces cyc)) :
    (T.pos v).re ≤ (T.pos (cyc[0]'(by have := hcyc.1; omega))).re := by
  have hk : 3 ≤ cyc.length := hcyc.1
  set xmax : ℝ := (T.pos (cyc[0]'(by omega))).re
  have hcyc_re : ∀ u ∈ cyc, (T.pos u).re ≤ xmax := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
    by_cases hj0 : j = 0
    · subst hj0; exact le_refl _
    · have hlex := hccw.2.2.1 ⟨j, by simpa using hj⟩ hj0
      simp only [List.getElem_map] at hlex
      rcases hlex with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
  have htrace_re : ∀ z ∈ polyTrace (cyc.map T.pos), z.re ≤ xmax := by
    rintro z ⟨i, s, hs0, hs1, rfl⟩
    simp only [List.length_map, List.getElem_map, Complex.add_re, Complex.re_ofReal_mul]
    have h1 := hcyc_re cyc[i.val] (List.getElem_mem _)
    have h2 := hcyc_re (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) (List.getElem_mem _)
    nlinarith
  obtain ⟨t, ht_in, j, rfl⟩ := (T.mem_vertsOfFaces_iff (T.interiorFaces cyc) v).mp hv
  by_contra hgt
  push Not at hgt
  -- Pick a point `z_near ∈ openTriangle (T.triPos t)` close to `T.pos (T.triVerts t j)` with `z_near.re > xmax`!
  let δ : ℝ := (T.pos (T.triVerts t j)).re - xmax
  have hδ_pos : 0 < δ := by linarith
  let M : ℝ := ‖T.pos (T.triVerts t (j + 1)) - T.pos (T.triVerts t j)‖ +
    ‖T.pos (T.triVerts t (j + 2)) - T.pos (T.triVerts t j)‖ + 1
  have hM_pos : 0 < M := by positivity
  let ε : ℝ := min (1 / 4) (δ / (4 * M))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  have hε_le : ε ≤ 1 / 4 := min_le_left _ _
  have hεM : ε * M ≤ δ / 4 := by
    have := min_le_right (1 / 4) (δ / (4 * M))
    have h1 : ε ≤ δ / (4 * M) := this
    have h2 := (le_div_iff₀ (show (0 : ℝ) < 4 * M by positivity)).mp h1
    linarith
  let z_near : ℂ := ((1 - 2 * ε : ℝ) : ℂ) * T.pos (T.triVerts t j) +
    (ε : ℂ) * T.pos (T.triVerts t (j + 1)) + (ε : ℂ) * T.pos (T.triVerts t (j + 2))
  have hz_open : z_near ∈ openTriangle (T.triPos t) := by
    rcases fin3_cases j with rfl | rfl | rfl
    · refine ⟨1 - 2 * ε, ε, ε, by linarith, hε_pos, hε_pos, by ring, ?_⟩
      simp only [z_near, PeriodicTriangulation.triPos, Fin.reduceAdd]
    · refine ⟨ε, 1 - 2 * ε, ε, hε_pos, by linarith, hε_pos, by ring, ?_⟩
      simp only [z_near, PeriodicTriangulation.triPos, Fin.reduceAdd]; ring
    · refine ⟨ε, ε, 1 - 2 * ε, hε_pos, hε_pos, by linarith, by ring, ?_⟩
      simp only [z_near, PeriodicTriangulation.triPos, Fin.reduceAdd]; ring
  have hz_re : xmax < z_near.re := by
    have hdiff : z_near - T.pos (T.triVerts t j) =
        (ε : ℂ) * (T.pos (T.triVerts t (j + 1)) - T.pos (T.triVerts t j)) +
        (ε : ℂ) * (T.pos (T.triVerts t (j + 2)) - T.pos (T.triVerts t j)) := by
      simp only [z_near]; push_cast; ring
    have hnd : |(z_near - T.pos (T.triVerts t j)).re| ≤ ε * M := by
      refine le_trans (Complex.abs_re_le_norm _) ?_
      rw [hdiff]
      calc ‖(ε : ℂ) * _ + (ε : ℂ) * _‖
          ≤ ‖(ε : ℂ) * (T.pos (T.triVerts t (j + 1)) - T.pos (T.triVerts t j))‖ +
            ‖(ε : ℂ) * (T.pos (T.triVerts t (j + 2)) - T.pos (T.triVerts t j))‖ := norm_add_le _ _
        _ = ε * ‖T.pos (T.triVerts t (j + 1)) - T.pos (T.triVerts t j)‖ +
            ε * ‖T.pos (T.triVerts t (j + 2)) - T.pos (T.triVerts t j)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
        _ ≤ ε * M := by simp only [M]; nlinarith
    have hsplit : z_near.re = (T.pos (T.triVerts t j)).re + (z_near - T.pos (T.triVerts t j)).re := by simp
    linarith [(abs_le.mp hnd).1]
  -- `windingSum` is `0` at `z_near` (connect horizontally right to outside a big disk!)
  let Rbig : ℝ := (cyc.map (fun u => ‖T.pos u‖)).foldr max 0 + ‖z_near‖ + 2
  have hcyc_R : ∀ p ∈ cyc.map T.pos, ‖p - 0‖ < Rbig := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨u, hu, rfl⟩
    simp only [sub_zero]
    have hle : ‖T.pos u‖ ≤ (cyc.map (fun u => ‖T.pos u‖)).foldr max 0 := by
      have : ∀ (L : List ℝ) (x : ℝ), x ∈ L → x ≤ L.foldr max 0 := by
        intro L; induction L with
        | nil => intro _ h; cases h
        | cons a L ih =>
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact le_max_left _ _
          · exact le_trans (ih x hx') (le_max_right _ _)
      exact this _ _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
    have : 0 ≤ ‖z_near‖ := norm_nonneg _
    linarith
  let z_far' : ℂ := z_near + ((2 * Rbig : ℝ) : ℂ)
  have hRnn : 0 ≤ Rbig := by
    have h0 : ∀ (L : List ℝ), 0 ≤ L.foldr max 0 := by
      intro L; induction L with
      | nil => exact le_refl 0
      | cons a L ih => exact le_trans ih (le_max_right _ _)
    linarith [h0 (cyc.map (fun u => ‖T.pos u‖)), norm_nonneg z_near]
  have hz_far'_out : Rbig ≤ ‖z_far' - 0‖ := by
    have h1 : -‖z_near‖ ≤ z_near.re := (abs_le.mp (Complex.abs_re_le_norm z_near)).1
    have h2 : z_far'.re = z_near.re + 2 * Rbig := by simp [z_far']
    have h0 : 0 ≤ (cyc.map (fun u => ‖T.pos u‖)).foldr max 0 := by
      have : ∀ (L : List ℝ), 0 ≤ L.foldr max 0 := by
        intro L; induction L with
        | nil => exact le_refl 0
        | cons a L ih => exact le_trans ih (le_max_right _ _)
      exact this _
    have hge : Rbig ≤ z_far'.re := by simp only [Rbig] at h2 ⊢; linarith
    exact le_trans hge (by simpa using le_trans (le_abs_self z_far'.re) (Complex.abs_re_le_norm z_far'))
  have hwind_far : windingSum (cyc.map T.pos) z_far' = 0 :=
    windingSum_eq_zero_of_outside_disk (cyc.map T.pos) (by simp; omega) hcyc_R hz_far'_out
  have hwind_near : windingSum (cyc.map T.pos) z_near = 0 := by
    let ray : ℝ → ℂ := fun s => z_near + ((s * (2 * Rbig) : ℝ) : ℂ)
    have hconst := windingSum_const_on_path (cyc.map T.pos) (by simp; omega)
      (by fun_prop : ContinuousOn ray (Set.Icc 0 1)) (fun s ⟨hs0, _⟩ i hi => by
        have hle := htrace_re (ray s) ⟨i, hi⟩
        have hre : (ray s).re = z_near.re + s * (2 * Rbig) := by simp [ray]
        nlinarith)
    have h0 : ray 0 = z_near := by simp [ray]
    have h1 : ray 1 = z_far' := by simp [ray, z_far']
    rw [h0, h1, hwind_far] at hconst; exact hconst
  -- Connect `z_near` to `T.barycenter t` inside `openTriangle (T.triPos t)` (disjoint from `polyTrace`)!
  have hb_open : T.barycenter t ∈ openTriangle (T.triPos t) :=
    ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp only [PeriodicTriangulation.barycenter, triBarycenter]; push_cast; ring⟩
  have hwind_bary : windingSum (cyc.map T.pos) (T.barycenter t) = 0 := by
    let seg : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * z_near + (s : ℂ) * T.barycenter t
    have hconst := windingSum_const_on_path (cyc.map T.pos) (by simp; omega)
      (by fun_prop : ContinuousOn seg (Set.Icc 0 1)) (fun s ⟨hs0, hs1⟩ i hi => by
        have hmem_open : seg s ∈ openTriangle (T.triPos t) := by
          rcases hz_open with ⟨a1, b1, c1, ha1, hb1, hc1, hsum1, hz1⟩
          rcases hb_open with ⟨a2, b2, c2, ha2, hb2, hc2, hsum2, hz2⟩
          refine ⟨(1 - s) * a1 + s * a2, (1 - s) * b1 + s * b2, (1 - s) * c1 + s * c2,
            ?_, ?_, ?_, by linear_combination (1 - s) * hsum1 + s * hsum2, ?_⟩
          · by_cases hs : s = 0
            · subst hs; simp [ha1]
            · have : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs); nlinarith
          · by_cases hs : s = 0
            · subst hs; simp [hb1]
            · have : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs); nlinarith
          · by_cases hs : s = 0
            · subst hs; simp [hc1]
            · have : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs); nlinarith
          · simp only [seg, hz1, hz2]; push_cast; ring
        simp only [List.length_map, List.getElem_map] at hi
        exact Set.disjoint_left.mp
          (T.openTriangle_disjoint_closedSeg t (hcyc.2.2 ⟨i.val, by simpa using i.isLt⟩)) hmem_open hi)
    have h0 : seg 0 = z_near := by simp [seg]
    have h1 : seg 1 = T.barycenter t := by simp [seg]
    rw [h0, h1, hwind_near] at hconst; exact hconst.symm
  have h2pi := (T.mem_interiorFaces_iff hcyc t).mp ht_in
  linarith [Real.pi_pos]

/-- Clean version: for any vertex `v = T.triVerts t₀ j₀` of a triangle `t₀`, there is a
`T.G`-neighbor `v'` with `(T.pos v).re < (T.pos v').re`! -/
private lemma exists_neighbor_gt_re_of_tri (T : PeriodicTriangulation) (t₀ : T.F) (j₀ : Fin 3) :
    ∃ v' : T.V, T.G.Adj (T.triVerts t₀ j₀) v' ∧
      (T.pos (T.triVerts t₀ j₀)).re < (T.pos v').re := by
  set v := T.triVerts t₀ j₀
  have hd_pos : 0 < T.dMax := T.dMax_pos
  have hnot_mem : ∀ t : T.F, (∀ j : Fin 3, T.triVerts t j ≠ v) →
      T.pos v ∉ closedTriangle (T.triPos t) := by
    intro t hne ⟨a, b, c, ha, hb, hc, hsum, hv_eq⟩
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hb0 : b = 0
      · subst hb0
        have hc1 : c = 1 := by linarith
        subst hc1; simp only [PeriodicTriangulation.triPos, Complex.ofReal_zero, zero_mul,
          zero_add, Complex.ofReal_one, one_mul] at hv_eq
        exact hne 2 (T.pos_injective hv_eq.symm)
      · by_cases hc0 : c = 0
        · subst hc0
          have hb1 : b = 1 := by linarith
          subst hb1; simp only [PeriodicTriangulation.triPos, Complex.ofReal_zero, zero_mul,
            zero_add, add_zero, Complex.ofReal_one, one_mul] at hv_eq
          exact hne 1 (T.pos_injective hv_eq.symm)
        · have hseg : T.pos v ∈ openSeg (T.pos (T.triVerts t 1)) (T.pos (T.triVerts t 2)) :=
            ⟨c, lt_of_le_of_ne hc (Ne.symm hc0), by linarith [lt_of_le_of_ne hb (Ne.symm hb0)], by
              rw [hv_eq]; simp only [PeriodicTriangulation.triPos]; have : 1 - c = b := by linarith
              rw [this]; simp⟩
          exact T.not_vertex_in_openSeg (T.tri_adj t 1 2 (by decide)) (rfl : T.triVerts t₀ j₀ = v) hseg
    · by_cases hb0 : b = 0
      · subst hb0
        by_cases hc0 : c = 0
        · subst hc0
          have ha1 : a = 1 := by linarith
          subst ha1; simp only [PeriodicTriangulation.triPos, Complex.ofReal_zero, zero_mul,
            add_zero, Complex.ofReal_one, one_mul] at hv_eq
          exact hne 0 (T.pos_injective hv_eq.symm)
        · have hseg : T.pos v ∈ openSeg (T.pos (T.triVerts t 0)) (T.pos (T.triVerts t 2)) :=
            ⟨c, lt_of_le_of_ne hc (Ne.symm hc0), by linarith [lt_of_le_of_ne ha (Ne.symm ha0)], by
              rw [hv_eq]; simp only [PeriodicTriangulation.triPos]; have : 1 - c = a := by linarith
              rw [this]; simp⟩
          exact T.not_vertex_in_openSeg (T.tri_adj t 0 2 (by decide)) (rfl : T.triVerts t₀ j₀ = v) hseg
      · by_cases hc0 : c = 0
        · subst hc0
          have hseg : T.pos v ∈ openSeg (T.pos (T.triVerts t 0)) (T.pos (T.triVerts t 1)) :=
            ⟨b, lt_of_le_of_ne hb (Ne.symm hb0), by linarith [lt_of_le_of_ne ha (Ne.symm ha0)], by
              rw [hv_eq]; simp only [PeriodicTriangulation.triPos]; have : 1 - b = a := by linarith
              rw [this]; simp⟩
          exact T.not_vertex_in_openSeg (T.tri_adj t 0 1 (by decide)) (rfl : T.triVerts t₀ j₀ = v) hseg
        · have hv_open : T.pos v ∈ openTriangle (T.triPos t) :=
            ⟨a, b, c, lt_of_le_of_ne ha (Ne.symm ha0), lt_of_le_of_ne hb (Ne.symm hb0),
              lt_of_le_of_ne hc (Ne.symm hc0), hsum, hv_eq⟩
          -- `t₀` has `T.pos v` as a vertex, so `openTriangle (T.triPos t₀)` contains points arbitrarily
          -- close to `T.pos v`, hence intersects the open set `openTriangle (T.triPos t)` -> `t = t₀`!
          have hopen_isOpen : IsOpen (openTriangle (T.triPos t)) := by
            have ht_pos : 0 < triSignedArea (T.triPos t) := T.tri_pos_area t
            have hD : 0 < 2 * triSignedArea (T.triPos t) := by linarith
            have hpre : openTriangle (T.triPos t) = (fun z : ℂ => (z.re, z.im)) ⁻¹' openTriProd (T.triPos t) := by
              ext z; simp only [Set.mem_preimage, openTriProd, Set.mem_setOf_eq, Complex.re_add_im]
            rw [hpre]
            have hopenProd : IsOpen (openTriProd (T.triPos t)) := by
              have hEq : openTriProd (T.triPos t) = {p : ℝ × ℝ |
                  0 < ((T.triPos t 1 - T.triPos t 0).re * (p.2 - (T.triPos t 0).im) -
                       (T.triPos t 1 - T.triPos t 0).im * (p.1 - (T.triPos t 0).re)) ∧
                  0 < ((T.triPos t 2 - T.triPos t 1).re * (p.2 - (T.triPos t 1).im) -
                       (T.triPos t 2 - T.triPos t 1).im * (p.1 - (T.triPos t 1).re)) ∧
                  0 < ((T.triPos t 0 - T.triPos t 2).re * (p.2 - (T.triPos t 2).im) -
                       (T.triPos t 0 - T.triPos t 2).im * (p.1 - (T.triPos t 2).re))} := by
                ext ⟨x, y⟩
                simp only [openTriProd, openTriangle, Set.mem_setOf_eq]
                constructor
                · rintro ⟨a', b', c', ha', hb', hc', hsum', hz'⟩
                  have hre : x = a' * (T.triPos t 0).re + b' * (T.triPos t 1).re + c' * (T.triPos t 2).re := by
                    have := congrArg Complex.re hz'; simpa [Complex.add_re, Complex.mul_re] using this
                  have him : y = a' * (T.triPos t 0).im + b' * (T.triPos t 1).im + c' * (T.triPos t 2).im := by
                    have := congrArg Complex.im hz'; simpa [Complex.add_im, Complex.mul_im] using this
                  have h1 : (T.triPos t 1 - T.triPos t 0).re * (y - (T.triPos t 0).im) -
                      (T.triPos t 1 - T.triPos t 0).im * (x - (T.triPos t 0).re) = c' * (2 * triSignedArea (T.triPos t)) := by
                    simp only [triSignedArea, Complex.sub_re, Complex.sub_im]
                    have ha'' : a' = 1 - b' - c' := by linarith
                    rw [ha''] at hre him; rw [hre, him]; ring
                  have h2 : (T.triPos t 2 - T.triPos t 1).re * (y - (T.triPos t 1).im) -
                      (T.triPos t 2 - T.triPos t 1).im * (x - (T.triPos t 1).re) = a' * (2 * triSignedArea (T.triPos t)) := by
                    simp only [triSignedArea, Complex.sub_re, Complex.sub_im]
                    have hb'' : b' = 1 - a' - c' := by linarith
                    rw [hb''] at hre him; rw [hre, him]; ring
                  have h3 : (T.triPos t 0 - T.triPos t 2).re * (y - (T.triPos t 2).im) -
                      (T.triPos t 0 - T.triPos t 2).im * (x - (T.triPos t 2).re) = b' * (2 * triSignedArea (T.triPos t)) := by
                    simp only [triSignedArea, Complex.sub_re, Complex.sub_im]
                    have hc'' : c' = 1 - a' - b' := by linarith
                    rw [hc''] at hre him; rw [hre, him]; ring
                  exact ⟨by rw [h1]; positivity, by rw [h2]; positivity, by rw [h3]; positivity⟩
                · rintro ⟨hc', ha', hb'⟩
                  let D := 2 * triSignedArea (T.triPos t)
                  let a' := ((T.triPos t 2 - T.triPos t 1).re * (y - (T.triPos t 1).im) -
                            (T.triPos t 2 - T.triPos t 1).im * (x - (T.triPos t 1).re)) / D
                  let b' := ((T.triPos t 0 - T.triPos t 2).re * (y - (T.triPos t 2).im) -
                            (T.triPos t 0 - T.triPos t 2).im * (x - (T.triPos t 2).re)) / D
                  let c' := ((T.triPos t 1 - T.triPos t 0).re * (y - (T.triPos t 0).im) -
                            (T.triPos t 1 - T.triPos t 0).im * (x - (T.triPos t 0).re)) / D
                  refine ⟨a', b', c', div_pos ha' hD, div_pos hb' hD, div_pos hc' hD, ?_, ?_⟩
                  · simp only [a', b', c']; rw [← add_div, ← add_div, div_eq_one_iff_eq (ne_of_gt hD)]
                    simp only [D, triSignedArea, Complex.sub_re, Complex.sub_im]; ring
                  · apply Complex.ext
                    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                        Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
                      apply mul_right_cancel₀ (ne_of_gt hD)
                      have haD : a' * D = _ := div_mul_cancel₀ _ (ne_of_gt hD)
                      have hbD : b' * D = _ := div_mul_cancel₀ _ (ne_of_gt hD)
                      have hcD : c' * D = _ := div_mul_cancel₀ _ (ne_of_gt hD)
                      have hDval : D = ((T.triPos t 1).re - (T.triPos t 0).re) * ((T.triPos t 2).im - (T.triPos t 0).im) -
                          ((T.triPos t 1).im - (T.triPos t 0).im) * ((T.triPos t 2).re - (T.triPos t 0).re) := by
                        simp only [D, triSignedArea, Complex.sub_re, Complex.sub_im]; ring
                      simp only [Complex.sub_re, Complex.sub_im] at haD hbD hcD
                      linear_combination -((T.triPos t 0).re * haD + (T.triPos t 1).re * hbD + (T.triPos t 2).re * hcD) + x * hDval
                    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                        Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, add_zero]
                      apply mul_right_cancel₀ (ne_of_gt hD)
                      have haD : a' * D = _ := div_mul_cancel₀ _ (ne_of_gt hD)
                      have hbD : b' * D = _ := div_mul_cancel₀ _ (ne_of_gt hD)
                      have hcD : c' * D = _ := div_mul_cancel₀ _ (ne_of_gt hD)
                      have hDval : D = ((T.triPos t 1).re - (T.triPos t 0).re) * ((T.triPos t 2).im - (T.triPos t 0).im) -
                          ((T.triPos t 1).im - (T.triPos t 0).im) * ((T.triPos t 2).re - (T.triPos t 0).re) := by
                        simp only [D, triSignedArea, Complex.sub_re, Complex.sub_im]; ring
                      simp only [Complex.sub_re, Complex.sub_im] at haD hbD hcD
                      linear_combination -((T.triPos t 0).im * haD + (T.triPos t 1).im * hbD + (T.triPos t 2).im * hcD) + y * hDval
              rw [hEq]
              have hc1 : Continuous fun p : ℝ × ℝ =>
                  (T.triPos t 1 - T.triPos t 0).re * (p.2 - (T.triPos t 0).im) -
                  (T.triPos t 1 - T.triPos t 0).im * (p.1 - (T.triPos t 0).re) := by fun_prop
              have hc2 : Continuous fun p : ℝ × ℝ =>
                  (T.triPos t 2 - T.triPos t 1).re * (p.2 - (T.triPos t 1).im) -
                  (T.triPos t 2 - T.triPos t 1).im * (p.1 - (T.triPos t 1).re) := by fun_prop
              have hc3 : Continuous fun p : ℝ × ℝ =>
                  (T.triPos t 0 - T.triPos t 2).re * (p.2 - (T.triPos t 2).im) -
                  (T.triPos t 0 - T.triPos t 2).im * (p.1 - (T.triPos t 2).re) := by fun_prop
              exact (isOpen_lt continuous_const hc1).inter
                ((isOpen_lt continuous_const hc2).inter (isOpen_lt continuous_const hc3))
            exact hopenProd.preimage (Complex.continuous_re.prodMk Complex.continuous_im)
          obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen_isOpen (T.pos v) hv_open
          let ε : ℝ := min (1 / 4) (δ / (4 * T.dMax + 1))
          have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
          let z' : ℂ := ((1 - 2 * ε : ℝ) : ℂ) * T.pos (T.triVerts t₀ j₀) +
            (ε : ℂ) * T.pos (T.triVerts t₀ (j₀ + 1)) + (ε : ℂ) * T.pos (T.triVerts t₀ (j₀ + 2))
          have hz'_open0 : z' ∈ openTriangle (T.triPos t₀) := by
            rcases fin3_cases j₀ with rfl | rfl | rfl
            · exact ⟨1 - 2 * ε, ε, ε, by linarith [min_le_left (1 / 4) (δ / (4 * T.dMax + 1))],
                hε_pos, hε_pos, by ring, rfl⟩
            · exact ⟨ε, 1 - 2 * ε, ε, hε_pos, by linarith [min_le_left (1 / 4) (δ / (4 * T.dMax + 1))],
                hε_pos, by ring, by simp only [z', PeriodicTriangulation.triPos, Fin.reduceAdd]; ring⟩
            · exact ⟨ε, ε, 1 - 2 * ε, hε_pos, hε_pos, by linarith [min_le_left (1 / 4) (δ / (4 * T.dMax + 1))],
                by ring, by simp only [z', PeriodicTriangulation.triPos, Fin.reduceAdd]; ring⟩
          have hz'_ball : z' ∈ Metric.ball (T.pos v) δ := by
            rw [Metric.mem_ball, Complex.dist_eq]
            have hdiff : z' - T.pos v =
                (ε : ℂ) * (T.pos (T.triVerts t₀ (j₀ + 1)) - T.pos (T.triVerts t₀ j₀)) +
                (ε : ℂ) * (T.pos (T.triVerts t₀ (j₀ + 2)) - T.pos (T.triVerts t₀ j₀)) := by
              simp only [z', v]; push_cast; ring
            rw [hdiff]
            have h1 := T.edge_norm_le_dMax (T.tri_adj t₀ j₀ (j₀ + 1) (fin3_add1_ne_self j₀).symm)
            have h2 := T.edge_norm_le_dMax (T.tri_adj t₀ j₀ (j₀ + 2) (fin3_add2_ne_self j₀).symm)
            have hle_ε : ε ≤ δ / (4 * T.dMax + 1) := min_le_right _ _
            have hmul : ε * (4 * T.dMax + 1) ≤ δ := (le_div_iff₀ (by positivity)).mp hle_ε
            calc ‖(ε : ℂ) * _ + (ε : ℂ) * _‖
                ≤ ε * ‖T.pos (T.triVerts t₀ (j₀ + 1)) - T.pos (T.triVerts t₀ j₀)‖ +
                  ε * ‖T.pos (T.triVerts t₀ (j₀ + 2)) - T.pos (T.triVerts t₀ j₀)‖ := by
                  calc _ ≤ ‖(ε : ℂ) * (T.pos (T.triVerts t₀ (j₀ + 1)) - T.pos (T.triVerts t₀ j₀))‖ +
                        ‖(ε : ℂ) * (T.pos (T.triVerts t₀ (j₀ + 2)) - T.pos (T.triVerts t₀ j₀))‖ := norm_add_le _ _
                    _ = _ := by rw [norm_mul, norm_mul, Complex.norm_real,
                        Real.norm_eq_abs, abs_of_pos hε_pos]
              _ ≤ ε * (2 * T.dMax) := by nlinarith
              _ < δ := by nlinarith
          have ht_eq : t = t₀ := by
            by_contra hneq
            exact Set.disjoint_left.mp (T.openTri_disjoint t t₀ hneq) (hball hz'_ball) hz'_open0
          exact hne j₀ (ht_eq ▸ rfl)
  -- For `k = 1, 2, ...`, pick `t_k` covering `T.pos v + 1/(k+1) * min 1 dMax`: all `t_k` lie in a
  -- finite set of triangles! By pigeonhole, some `t` covers infinitely many -> `T.pos v ∈ closedTriangle (T.triPos t)`!
  -- Hence `t` has `v` as a vertex AND contains `T.pos v + ε` with `ε > 0`, so some other vertex `v'`
  -- of `t` has `(T.pos v').re > (T.pos v).re`!
  let δseq : ℕ → ℝ := fun k => T.dMax / (2 * (k + 1 : ℝ))
  have hcov : ∀ k : ℕ, ∃ t : T.F, T.pos v + (δseq k : ℂ) ∈ closedTriangle (T.triPos t) :=
    fun k => T.closedTri_cover _
  choose tk htk using hcov
  -- Every `tk k` has all 3 vertices in `B(T.pos v, 2 * T.dMax)`, so `(tk k, 0)` lies in a finite set!
  let nearFaces : Finset T.F :=
    (T.ballVertsFinset (T.pos v) (2 * T.dMax) ×ˢ T.ballVertsFinset (T.pos v) (2 * T.dMax)).biUnion
      fun p => if h : T.G.Adj p.1 p.2 then {(T.edge_two_faces h).choose.1} else ∅
  have htk_mem : ∀ k : ℕ, tk k ∈ nearFaces := by
    intro k
    have hδ_le : δseq k ≤ T.dMax / 2 := by
      simp only [δseq]; exact div_le_div_of_nonneg_left (le_of_lt hd_pos) (by positivity) (by
        have : (1 : ℝ) ≤ (k + 1 : ℝ) := by norm_cast; omega
        linarith)
    have hv_ball : ∀ j : Fin 3, T.triVerts (tk k) j ∈ T.ballVertsFinset (T.pos v) (2 * T.dMax) := by
      intro j
      refine T.mem_ballVertsFinset_of_triVert (T.pos v) (2 * T.dMax) rfl ?_
      have hd1 := T.dist_vert_le_dMax_of_mem_closedTriangle (tk k) (htk k) j
      have hsub : T.pos (T.triVerts (tk k) j) - T.pos v =
          (T.pos (T.triVerts (tk k) j) - (T.pos v + (δseq k : ℂ))) + (δseq k : ℂ) := by ring
      rw [hsub]
      calc ‖_ + _‖ ≤ ‖T.pos (T.triVerts (tk k) j) - (T.pos v + (δseq k : ℂ))‖ + ‖(δseq k : ℂ)‖ := norm_add_le _ _
        _ ≤ T.dMax + δseq k := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by simp only [δseq]; positivity)]
            linarith
        _ ≤ 2 * T.dMax := by linarith
    refine Finset.mem_biUnion.mpr ⟨(T.triVerts (tk k) 1, T.triVerts (tk k) 2),
      Finset.mem_product.mpr ⟨hv_ball 1, hv_ball 2⟩, ?_⟩
    have hadj : T.G.Adj (T.triVerts (tk k) 1) (T.triVerts (tk k) 2) := T.tri_adj (tk k) 1 2 (by decide)
    rw [dif_pos hadj, Finset.mem_singleton]
    have huniq := (T.edge_two_faces hadj).choose_spec.2 (tk k, 0) ⟨rfl, rfl⟩
    exact congrArg Prod.fst huniq
  -- Since `nearFaces` is finite and `ℕ` is infinite, some `t ∈ nearFaces` occurs for arbitrarily large `k`!
  have hex_t : ∃ t ∈ nearFaces, ∀ N : ℕ, ∃ k ≥ N, tk k = t := by
    by_contra hall
    push Not at hall
    choose N hN using hall
    let M : ℕ := nearFaces.sup (fun t => if h : t ∈ nearFaces then N t h else 0)
    have hM := htk_mem M
    have hle : N (tk M) hM ≤ M := by
      have := Finset.le_sup (f := fun t => if h : t ∈ nearFaces then N t h else 0) hM
      simpa [hM] using this
    exact hN (tk M) hM M hle rfl
  obtain ⟨t, _, ht_inf⟩ := hex_t
  -- Show `T.pos v ∈ closedTriangle (T.triPos t)` because `closedTriangle` is closed!
  have hv_cl : T.pos v ∈ closedTriangle (T.triPos t) := by
    -- `closedTriangle (T.triPos t)` is the continuous image of the compact simplex!
    have hclosed : IsClosed (closedTriangle (T.triPos t)) := by
      let simplex : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
      have hcomp : IsCompact simplex := by
        refine IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) ?_ ?_
        · exact (isClosed_le continuous_const continuous_fst).inter
            ((isClosed_le continuous_const continuous_snd).inter
              (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
        · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩; exact ⟨⟨ha, by linarith⟩, ⟨hb, by linarith⟩⟩
      let φ : ℝ × ℝ → ℂ := fun p =>
        ((1 - p.1 - p.2 : ℝ) : ℂ) * T.triPos t 0 + (p.1 : ℂ) * T.triPos t 1 + (p.2 : ℂ) * T.triPos t 2
      have himg : closedTriangle (T.triPos t) = φ '' simplex := by
        ext z; constructor
        · rintro ⟨a, b, c, ha, hb, hc, hsum, rfl⟩
          refine ⟨(b, c), ⟨hb, hc, by linarith⟩, ?_⟩
          simp only [φ, show 1 - b - c = a by linarith]
        · rintro ⟨⟨b, c⟩, ⟨hb, hc, hab⟩, rfl⟩
          exact ⟨1 - b - c, b, c, by linarith, hb, hc, by ring, rfl⟩
      rw [himg]; exact (hcomp.image (by fun_prop : Continuous φ)).isClosed
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, hk_ge, hkeq⟩ := ht_inf (Nat.ceil (T.dMax / ε) + 1)
    refine ⟨T.pos v + (δseq k : ℂ), hkeq ▸ htk k, ?_⟩
    rw [Complex.dist_eq]
    have hsub : T.pos v - (T.pos v + (δseq k : ℂ)) = -(δseq k : ℂ) := by ring
    rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by simp only [δseq]; positivity)]
    have hk_real : T.dMax / ε < (k + 1 : ℝ) := by
      have hc := Nat.le_ceil (T.dMax / ε)
      have : (Nat.ceil (T.dMax / ε) + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
      linarith
    have h1 : T.dMax < (k + 1 : ℝ) * ε := (div_lt_iff₀ hε).mp hk_real
    rw [show δseq k = T.dMax / (2 * (k + 1 : ℝ)) from rfl, div_lt_iff₀ (by positivity)]
    nlinarith
  -- Hence `v` is one of the 3 vertices of `t`!
  have hv_vert : ∃ j : Fin 3, T.triVerts t j = v := by
    by_contra hno; push Not at hno
    exact hnot_mem t hno hv_cl
  obtain ⟨j, hj⟩ := hv_vert
  -- Pick `k` with `tk k = t`; then `T.pos v + δseq k ∈ closedTriangle (T.triPos t)` has `.re > (T.pos v).re`,
  -- so at least one of the 3 vertices of `t` has `.re > (T.pos v).re` (and cannot be `v`)!
  obtain ⟨k, _, hkeq⟩ := ht_inf 0
  rcases (hkeq ▸ htk k) with ⟨a, b, c, ha, hb, hc, hsum, hz⟩
  have hre : (T.pos v).re + δseq k =
      a * (T.pos (T.triVerts t 0)).re + b * (T.pos (T.triVerts t 1)).re + c * (T.pos (T.triVerts t 2)).re := by
    have := congrArg Complex.re hz
    simpa [Complex.add_re, Complex.mul_re, PeriodicTriangulation.triPos] using this
  have hδ_pos : 0 < δseq k := by simp only [δseq]; positivity
  have hex_j' : ∃ j' : Fin 3, (T.pos v).re < (T.pos (T.triVerts t j')).re := by
    by_contra hall; push Not at hall
    have h0 : a * (T.pos (T.triVerts t 0)).re ≤ a * (T.pos v).re := mul_le_mul_of_nonneg_left (hall 0) ha
    have h1 : b * (T.pos (T.triVerts t 1)).re ≤ b * (T.pos v).re := mul_le_mul_of_nonneg_left (hall 1) hb
    have h2 : c * (T.pos (T.triVerts t 2)).re ≤ c * (T.pos v).re := mul_le_mul_of_nonneg_left (hall 2) hc
    have hsum_re : a * (T.pos v).re + b * (T.pos v).re + c * (T.pos v).re = (T.pos v).re := by
      linear_combination (T.pos v).re * hsum
    linarith
  obtain ⟨j', hj'⟩ := hex_j'
  have hne : j ≠ j' := fun h => by rw [← h, hj] at hj'; exact lt_irrefl _ hj'
  exact ⟨T.triVerts t j', hj ▸ T.tri_adj t j j' hne, hj'⟩

/-- Any closed polygonal curve `P` whose vertices all lie in `[-A, A] × [-B, B]` has
`windingSum P z = 0` at every point `z` with `A < |z.re|` or `B < |z.im|`. -/
private lemma windingSum_eq_zero_of_outside_box (P : List ℂ) (hP : 1 ≤ P.length)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hP_box : ∀ p ∈ P, |p.re| ≤ A ∧ |p.im| ≤ B)
    {z : ℂ} (hz : A < |z.re| ∨ B < |z.im|) :
    windingSum P z = 0 := by
  let Rbig : ℝ := A + B + ‖z‖ + 2
  have hRnn : 0 ≤ Rbig := by simp only [Rbig]; linarith [norm_nonneg z]
  have hP_R : ∀ p ∈ P, ‖p - 0‖ < Rbig := fun p hp => by
    have hb := hP_box p hp
    simp only [sub_zero, Rbig]
    exact lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im p) (by linarith [norm_nonneg z])
  have htrace_box : ∀ w ∈ polyTrace P, |w.re| ≤ A ∧ |w.im| ≤ B := by
    rintro w ⟨i, s, hs0, hs1, rfl⟩
    have h1 := hP_box P[i.val] (List.getElem_mem _)
    have h2 := hP_box (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))) (List.getElem_mem _)
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    constructor
    · calc |(1 - s) * P[i.val].re + s * (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))).re|
          ≤ |(1 - s) * P[i.val].re| + |s * (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))).re| := abs_add_le _ _
        _ = (1 - s) * |P[i.val].re| + s * |(P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))).re| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hs0]
        _ ≤ A := by nlinarith [h1.1, h2.1]
    · calc |(1 - s) * P[i.val].im + s * (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))).im|
          ≤ |(1 - s) * P[i.val].im| + |s * (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))).im| := abs_add_le _ _
        _ = (1 - s) * |P[i.val].im| + s * |(P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega))).im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hs0]
        _ ≤ B := by nlinarith [h1.2, h2.2]
  rcases hz with hre | him
  · let sgn : ℝ := if 0 ≤ z.re then 1 else -1
    let z_far : ℂ := z + ((sgn * (2 * Rbig) : ℝ) : ℂ)
    have hfar_norm : Rbig ≤ ‖z_far - 0‖ := by
      have h1 : Rbig ≤ |z_far.re| := by
        by_cases hz0 : 0 ≤ z.re
        · have : z_far.re = z.re + 2 * Rbig := by simp [z_far, sgn, hz0]
          rw [this, abs_of_nonneg (by linarith)]; linarith
        · have : z_far.re = z.re - 2 * Rbig := by simp [z_far, sgn, hz0]; ring
          have hzneg : z.re < 0 := not_le.mp hz0
          rw [this, abs_of_neg (by linarith)]; linarith
      exact le_trans h1 (by simpa using Complex.abs_re_le_norm z_far)
    have hconst := windingSum_const_on_path P hP
      (γ := fun s => z + ((s * sgn * (2 * Rbig) : ℝ) : ℂ)) (by fun_prop)
      (fun s ⟨hs0, _⟩ i hi => by
        have h1 := (htrace_box _ ⟨i, hi⟩).1
        have h2 : A < |(z + ((s * sgn * (2 * Rbig) : ℝ) : ℂ)).re| := by
          have hsR : 0 ≤ s * (2 * Rbig) := mul_nonneg hs0 (by linarith)
          by_cases hz0 : 0 ≤ z.re
          · have heq : (z + ((s * sgn * (2 * Rbig) : ℝ) : ℂ)).re = z.re + s * (2 * Rbig) := by
              simp [sgn, hz0]
            rw [abs_of_nonneg hz0] at hre
            rw [heq, abs_of_nonneg (by linarith)]; linarith
          · have heq : (z + ((s * sgn * (2 * Rbig) : ℝ) : ℂ)).re = z.re - s * (2 * Rbig) := by
              simp [sgn, hz0]; ring
            have hzneg : z.re < 0 := not_le.mp hz0
            rw [abs_of_neg hzneg] at hre
            rw [heq, abs_of_neg (by linarith)]; linarith
        linarith)
    have h0 : z + (((0 : ℝ) * sgn * (2 * Rbig) : ℝ) : ℂ) = z := by simp
    have h1 : z + (((1 : ℝ) * sgn * (2 * Rbig) : ℝ) : ℂ) = z_far := by simp [z_far]
    rw [h0, h1, windingSum_eq_zero_of_outside_disk P hP hP_R hfar_norm] at hconst
    exact hconst
  · let sgn : ℝ := if 0 ≤ z.im then 1 else -1
    let z_far : ℂ := z + ((sgn * (2 * Rbig) : ℝ) : ℂ) * Complex.I
    have hfar_norm : Rbig ≤ ‖z_far - 0‖ := by
      have h1 : Rbig ≤ |z_far.im| := by
        by_cases hz0 : 0 ≤ z.im
        · have : z_far.im = z.im + 2 * Rbig := by simp [z_far, sgn, hz0]
          rw [this, abs_of_nonneg (by linarith)]; linarith
        · have : z_far.im = z.im - 2 * Rbig := by simp [z_far, sgn, hz0]; ring
          have hzneg : z.im < 0 := not_le.mp hz0
          rw [this, abs_of_neg (by linarith)]; linarith
      exact le_trans h1 (by simpa using Complex.abs_im_le_norm z_far)
    have hconst := windingSum_const_on_path P hP
      (γ := fun s => z + ((s * sgn * (2 * Rbig) : ℝ) : ℂ) * Complex.I) (by fun_prop)
      (fun s ⟨hs0, _⟩ i hi => by
        have h1 := (htrace_box _ ⟨i, hi⟩).2
        have h2 : B < |(z + ((s * sgn * (2 * Rbig) : ℝ) : ℂ) * Complex.I).im| := by
          have hsR : 0 ≤ s * (2 * Rbig) := mul_nonneg hs0 (by linarith)
          by_cases hz0 : 0 ≤ z.im
          · have heq : (z + ((s * sgn * (2 * Rbig) : ℝ) : ℂ) * Complex.I).im = z.im + s * (2 * Rbig) := by
              simp [sgn, hz0]
            rw [abs_of_nonneg hz0] at him
            rw [heq, abs_of_nonneg (by linarith)]; linarith
          · have heq : (z + ((s * sgn * (2 * Rbig) : ℝ) : ℂ) * Complex.I).im = z.im - s * (2 * Rbig) := by
              simp [sgn, hz0]; ring
            have hzneg : z.im < 0 := not_le.mp hz0
            rw [abs_of_neg hzneg] at him
            rw [heq, abs_of_neg (by linarith)]; linarith
        linarith)
    have h0 : z + (((0 : ℝ) * sgn * (2 * Rbig) : ℝ) : ℂ) * Complex.I = z := by simp
    have h1 : z + (((1 : ℝ) * sgn * (2 * Rbig) : ℝ) : ℂ) * Complex.I = z_far := by simp [z_far]
    rw [h0, h1, windingSum_eq_zero_of_outside_disk P hP hP_R hfar_norm] at hconst
    exact hconst

set_option maxHeartbeats 1600000 in
/-- **Axis-aligned Lemma 2.12 (`lem:bounded-aspect-ratio` for `θ = 0`, `n ≤ m`)**:
If `100 * (T.dMax + T.dLambda) ≤ n ≤ m`, `0 < c ≤ 1`, `c ≤ hProb T halfParam 0 (20 * m) n`, and
`c ≤ vProb T halfParam 0 m (20 * n)`, then `m / n` is bounded by an explicit constant depending
ONLY on `T.dMax, T.aMin, c` (hence invariant under `T.rotate`)! -/
theorem bounded_aspect_ratio_axis_aligned (T : PeriodicTriangulation)
    {c m n : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hn : 100 * (T.dMax + T.dLambda) ≤ n) (hnm : n ≤ m)
    (hH : c ≤ hProb T PeriodicTriangulation.halfParam 0 (20 * m) n)
    (hV : c ≤ vProb T PeriodicTriangulation.halfParam 0 m (20 * n)) :
    m / n ≤ max (2 * (56 * T.dMax ^ 2 / T.aMin))
                (max (4 * (84 * T.dMax ^ 2 / T.aMin) / c ^ 8) 1) := by
  have hd_pos : 0 < T.dMax := T.dMax_pos
  have ha_pos : 0 < T.aMin := T.aMin_pos
  have hdL_nn : 0 ≤ T.dLambda := by unfold PeriodicTriangulation.dLambda; positivity
  have hn_pos : 0 < n := by linarith
  have hm_pos : 0 < m := by linarith
  -- === STEP 1: Build the 4 inner black & 4 outer white lattice-shifted crossings ===
  obtain ⟨aB1, haB1⟩ := exists_lattice_approx T (-(2.5 * n : ℝ) * Complex.I)
  obtain ⟨aT1, haT1⟩ := exists_lattice_approx T ((2.5 * n : ℝ) * Complex.I)
  obtain ⟨aL1, haL1⟩ := exists_lattice_approx T (-(2.5 * m : ℝ))
  obtain ⟨aR1, haR1⟩ := exists_lattice_approx T (2.5 * m : ℝ)
  obtain ⟨aB2, haB2⟩ := exists_lattice_approx T (-(5.5 * n : ℝ) * Complex.I)
  obtain ⟨aT2, haT2⟩ := exists_lattice_approx T ((5.5 * n : ℝ) * Complex.I)
  obtain ⟨aL2, haL2⟩ := exists_lattice_approx T (-(5.5 * m : ℝ))
  obtain ⟨aR2, haR2⟩ := exists_lattice_approx T (5.5 * m : ℝ)
  let latPt : ℤ × ℤ → ℂ := fun a => (a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂
  let pB1 := latPt aB1; let pT1 := latPt aT1; let pL1 := latPt aL1; let pR1 := latPt aR1
  let pB2 := latPt aB2; let pT2 := latPt aT2; let pL2 := latPt aL2; let pR2 := latPt aR2
  -- Inner black crossings `B 0..3` (`6.2 m × n`, `m × 6.2 n`) and outer white crossings `W 0..3` (`12.2 m × n`, `m × 12.2 n`)!
  let B : Fin 4 → Set (T.V → Bool) := fun i =>
    match i with
    | 0 => horizBlackCross T 0 pB1 (6.2 * m) n
    | 1 => horizBlackCross T 0 pT1 (6.2 * m) n
    | 2 => vertBlackCross T 0 pL1 m (6.2 * n)
    | 3 => vertBlackCross T 0 pR1 m (6.2 * n)
  let W : Fin 4 → Set (T.V → Bool) := fun i =>
    match i with
    | 0 => horizWhiteCross T 0 pB2 (12.2 * m) n
    | 1 => horizWhiteCross T 0 pT2 (12.2 * m) n
    | 2 => vertWhiteCross T 0 pL2 m (12.2 * n)
    | 3 => vertWhiteCross T 0 pR2 m (12.2 * n)
  let rectFinset : ℂ → ℝ → ℝ → Finset T.V := fun x a b =>
    (T.ballVertsFinset x (a / 2 + b / 2 + 2 * T.dMax)).filter fun v =>
      |(T.pos v - x).re| ≤ a / 2 + T.dMax ∧ |(T.pos v - x).im| ≤ b / 2 + T.dMax
  let S₁ : Finset T.V :=
    rectFinset pB1 (6.2 * m) n ∪ rectFinset pT1 (6.2 * m) n ∪
    rectFinset pL1 m (6.2 * n) ∪ rectFinset pR1 m (6.2 * n)
  let S₂ : Finset T.V :=
    rectFinset pB2 (12.2 * m) n ∪ rectFinset pT2 (12.2 * m) n ∪
    rectFinset pL2 m (12.2 * n) ∪ rectFinset pR2 m (12.2 * n)
  -- Check `S₁` lies inside `[-3.2 m, 3.2 m] × [-3.2 n, 3.2 n]` and `S₂` lies outside `(-4.8 m, 4.8 m) × (-4.8 n, 4.8 n)`!
  have hS₁_box : ∀ v ∈ S₁, |(T.pos v).re| ≤ 3.2 * m ∧ |(T.pos v).im| ≤ 3.2 * n := by
    intro v hv
    have hpt : ∀ (p q : ℂ) (a b : ℝ), ‖p - q‖ ≤ T.dLambda → v ∈ rectFinset p a b →
        |(T.pos v - q).re| ≤ a / 2 + T.dMax + T.dLambda ∧
        |(T.pos v - q).im| ≤ b / 2 + T.dMax + T.dLambda := by
      intro p q a b hpq hvr
      have h1 := (Finset.mem_filter.mp hvr).2
      have h2 := le_trans (Complex.abs_re_le_norm _) hpq
      have h3 := le_trans (Complex.abs_im_le_norm _) hpq
      have hsr : (T.pos v - q).re = (T.pos v - p).re + (p - q).re := by simp
      have hsi : (T.pos v - q).im = (T.pos v - p).im + (p - q).im := by simp
      exact ⟨by rw [hsr]; exact le_trans (abs_add_le _ _) (by linarith [h1.1]),
             by rw [hsi]; exact le_trans (abs_add_le _ _) (by linarith [h1.2])⟩
    simp only [S₁, Finset.mem_union] at hv
    rcases hv with ((h | h) | h) | h
    · have hp := hpt pB1 (-(2.5 * n : ℝ) * Complex.I) (6.2 * m) n haB1 h
      have h1 := abs_le.mp hp.1; have h2 := abs_le.mp hp.2
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one,
        neg_zero, sub_neg_eq_add] at h1 h2
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · have hp := hpt pT1 ((2.5 * n : ℝ) * Complex.I) (6.2 * m) n haT1 h
      have h1 := abs_le.mp hp.1; have h2 := abs_le.mp hp.2
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, add_zero, mul_one] at h1 h2
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · have hp := hpt pL1 (-(2.5 * m : ℝ)) m (6.2 * n) haL1 h
      have h1 := abs_le.mp hp.1; have h2 := abs_le.mp hp.2
      simp only [sub_neg_eq_add, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, add_zero] at h1 h2
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · have hp := hpt pR1 (2.5 * m : ℝ) m (6.2 * n) haR1 h
      have h1 := abs_le.mp hp.1; have h2 := abs_le.mp hp.2
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h1 h2
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hS₂_box : ∀ v ∈ S₂, |(T.pos v).re| ≤ 6.2 * m ∧ |(T.pos v).im| ≤ 6.2 * n ∧
      (4.8 * m ≤ |(T.pos v).re| ∨ 4.8 * n ≤ |(T.pos v).im|) := by
    intro v hv
    have hpt : ∀ (p q : ℂ) (a b : ℝ), ‖p - q‖ ≤ T.dLambda → v ∈ rectFinset p a b →
        |(T.pos v - q).re| ≤ a / 2 + T.dMax + T.dLambda ∧
        |(T.pos v - q).im| ≤ b / 2 + T.dMax + T.dLambda := by
      intro p q a b hpq hvr
      have h1 := (Finset.mem_filter.mp hvr).2
      have h2 := le_trans (Complex.abs_re_le_norm _) hpq
      have h3 := le_trans (Complex.abs_im_le_norm _) hpq
      have hsr : (T.pos v - q).re = (T.pos v - p).re + (p - q).re := by simp
      have hsi : (T.pos v - q).im = (T.pos v - p).im + (p - q).im := by simp
      exact ⟨by rw [hsr]; exact le_trans (abs_add_le _ _) (by linarith [h1.1]),
             by rw [hsi]; exact le_trans (abs_add_le _ _) (by linarith [h1.2])⟩
    simp only [S₂, Finset.mem_union] at hv
    rcases hv with ((h | h) | h) | h
    · have hp := hpt pB2 (-(5.5 * n : ℝ) * Complex.I) (12.2 * m) n haB2 h
      have h1 := abs_le.mp hp.1; have h2 := abs_le.mp hp.2
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one,
        neg_zero, sub_neg_eq_add] at h1 h2
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
        Or.inr (by linarith [neg_le_abs (T.pos v).im])⟩
    · have hp := hpt pT2 ((5.5 * n : ℝ) * Complex.I) (12.2 * m) n haT2 h
      have h1 := abs_le.mp hp.1; have h2 := abs_le.mp hp.2
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, add_zero, mul_one] at h1 h2
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
        Or.inr (by linarith [le_abs_self (T.pos v).im])⟩
    · have hp := hpt pL2 (-(5.5 * m : ℝ)) m (12.2 * n) haL2 h
      have h1 := abs_le.mp hp.1; have h2 := abs_le.mp hp.2
      simp only [sub_neg_eq_add, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, add_zero] at h1 h2
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
        Or.inl (by linarith [neg_le_abs (T.pos v).re])⟩
    · have hp := hpt pR2 (5.5 * m : ℝ) m (12.2 * n) haR2 h
      have h1 := abs_le.mp hp.1; have h2 := abs_le.mp hp.2
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h1 h2
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
        Or.inl (by linarith [le_abs_self (T.pos v).re])⟩
  have hS_disj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 := hS₁_box v hv1
    have h2 := (hS₂_box v hv2).2.2
    rcases h2 with h | h <;> linarith
  let E₁ : Set (T.V → Bool) := ⋂ i : Fin 4, B i
  let E₂ : Set (T.V → Bool) := ⋂ i : Fin 4, W i
  have hB_dep : ∀ i : Fin 4, DependsOnFinset (B i) S₁ := by
    intro i; fin_cases i <;> intro ω₁ ω₂ hEq
    · exact dependsOnFinset_horizCross_rect T true pB1 (by positivity) (by positivity) ω₁ ω₂
        fun v hv => hEq v (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv)))
    · exact dependsOnFinset_horizCross_rect T true pT1 (by positivity) (by positivity) ω₁ ω₂
        fun v hv => hEq v (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv)))
    · exact dependsOnFinset_vertCross_rect T true pL1 (by positivity) (by positivity) ω₁ ω₂
        fun v hv => hEq v (Finset.mem_union_left _ (Finset.mem_union_right _ hv))
    · exact dependsOnFinset_vertCross_rect T true pR1 (by positivity) (by positivity) ω₁ ω₂
        fun v hv => hEq v (Finset.mem_union_right _ hv)
  have hW_dep : ∀ i : Fin 4, DependsOnFinset (W i) S₂ := by
    intro i; fin_cases i <;> intro ω₁ ω₂ hEq
    · exact dependsOnFinset_horizCross_rect T false pB2 (by positivity) (by positivity) ω₁ ω₂
        fun v hv => hEq v (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv)))
    · exact dependsOnFinset_horizCross_rect T false pT2 (by positivity) (by positivity) ω₁ ω₂
        fun v hv => hEq v (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv)))
    · exact dependsOnFinset_vertCross_rect T false pL2 (by positivity) (by positivity) ω₁ ω₂
        fun v hv => hEq v (Finset.mem_union_left _ (Finset.mem_union_right _ hv))
    · exact dependsOnFinset_vertCross_rect T false pR2 (by positivity) (by positivity) ω₁ ω₂
        fun v hv => hEq v (Finset.mem_union_right _ hv)
  have hE₁_dep : DependsOnFinset E₁ S₁ := fun ω₁ ω₂ hEq => by
    simp only [E₁, Set.mem_iInter]; exact forall_congr' fun i => hB_dep i ω₁ ω₂ hEq
  have hE₂_dep : DependsOnFinset E₂ S₂ := fun ω₁ ω₂ hEq => by
    simp only [E₂, Set.mem_iInter]; exact forall_congr' fun i => hW_dep i ω₁ ω₂ hEq
  have : IsProbabilityMeasure (T.percMeasure PeriodicTriangulation.halfParam) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  have : IsProbabilityMeasure T.critMeasure := this
  have hB_prob : ∀ i : Fin 4, c ≤ (T.critMeasure).real (B i) := by
    intro i; fin_cases i <;> simp only [B]
    · exact le_trans hH (by
        rw [← critMeasure_horizBlackCross_lattice T aB1 0 (20 * m) n]
        exact measureReal_mono (horizCross_mono_width T true pB1 (by positivity) hn_pos (by linarith)))
    · exact le_trans hH (by
        rw [← critMeasure_horizBlackCross_lattice T aT1 0 (20 * m) n]
        exact measureReal_mono (horizCross_mono_width T true pT1 (by positivity) hn_pos (by linarith)))
    · exact le_trans hV (by
        rw [← critMeasure_vertBlackCross_lattice T aL1 0 m (20 * n)]
        exact measureReal_mono (vertCross_mono_height T true pL1 hm_pos (by positivity) (by linarith)))
    · exact le_trans hV (by
        rw [← critMeasure_vertBlackCross_lattice T aR1 0 m (20 * n)]
        exact measureReal_mono (vertCross_mono_height T true pR1 hm_pos (by positivity) (by linarith)))
  have hW_prob : ∀ i : Fin 4, c ≤ (T.critMeasure).real (W i) := by
    intro i; fin_cases i <;> simp only [W]
    · rw [← flipConfig_preimage_horizBlackCross,
        critMeasure_flip_eq T (dependsOnFinset_horizBlackCross T 0 pB2 (12.2 * m) n)]
      exact le_trans hH (by
        rw [← critMeasure_horizBlackCross_lattice T aB2 0 (20 * m) n]
        exact measureReal_mono (horizCross_mono_width T true pB2 (by positivity) hn_pos (by linarith)))
    · rw [← flipConfig_preimage_horizBlackCross,
        critMeasure_flip_eq T (dependsOnFinset_horizBlackCross T 0 pT2 (12.2 * m) n)]
      exact le_trans hH (by
        rw [← critMeasure_horizBlackCross_lattice T aT2 0 (20 * m) n]
        exact measureReal_mono (horizCross_mono_width T true pT2 (by positivity) hn_pos (by linarith)))
    · rw [← flipConfig_preimage_vertBlackCross,
        critMeasure_flip_eq T (dependsOnFinset_vertBlackCross T 0 pL2 m (12.2 * n))]
      exact le_trans hV (by
        rw [← critMeasure_vertBlackCross_lattice T aL2 0 m (20 * n)]
        exact measureReal_mono (vertCross_mono_height T true pL2 hm_pos (by positivity) (by linarith)))
    · rw [← flipConfig_preimage_vertBlackCross,
        critMeasure_flip_eq T (dependsOnFinset_vertBlackCross T 0 pR2 m (12.2 * n))]
      exact le_trans hV (by
        rw [← critMeasure_vertBlackCross_lattice T aR2 0 m (20 * n)]
        exact measureReal_mono (vertCross_mono_height T true pR2 hm_pos (by positivity) (by linarith)))
  have hprob_E : c ^ 8 ≤ (T.critMeasure).real (E₁ ∩ E₂) :=
    bounded_aspect_ratio_step1 T (le_of_lt hc0) hS_disj hE₁_dep hE₂_dep B W
      (fun i => by fin_cases i <;> simp only [B]
                   · exact isUpperSet_horizBlackCross T _ _ _ _
                   · exact isUpperSet_horizBlackCross T _ _ _ _
                   · exact isUpperSet_vertBlackCross T _ _ _ _
                   · exact isUpperSet_vertBlackCross T _ _ _ _)
      hB_dep hB_prob (subset_refl _)
      (fun i => by fin_cases i <;> simp only [W]
                   · exact isLowerSet_horizWhiteCross T _ _ _ _
                   · exact isLowerSet_horizWhiteCross T _ _ _ _
                   · exact isLowerSet_vertWhiteCross T _ _ _ _
                   · exact isLowerSet_vertWhiteCross T _ _ _ _)
      hW_dep hW_prob (subset_refl _)
  -- === STEP 2: Embed in `T_sph = coneCycleToSphere cyc_sph` at `R = 100 * m` ===
  obtain ⟨cyc_sph, hcyc_sph, hccw_sph, hcyc_sph_ann, h0_sph_wind⟩ :=
    T.exists_annulus_ccw_cycle 0 (R := 100 * m) (by linarith)
  obtain ⟨⟨T_sph, P, ιV⟩, hinj, hembed, hfaces_in, hfaces_out,
      ⟨v_inf, hv_inf_iff, hV_in_iff, hadj_sph, hadj_inf, hcone_inf⟩⟩ :=
    T.coneCycleToSphere cyc_sph hcyc_sph hccw_sph
  set F_sph_in := T.interiorFaces cyc_sph
  set V_sph_in := T.vertsOfFaces F_sph_in
  -- Every point in `B(0, 50 * m)` has `windingSum cyc_sph = 2π`!
  have htrace_sph_ge : ∀ z ∈ polyTrace (cyc_sph.map T.pos), 98 * m ≤ ‖z‖ := by
    rintro z ⟨i, s, hs0, hs1, rfl⟩
    simp only [List.length_map, List.getElem_map]
    have hu := (hcyc_sph_ann cyc_sph[i.val] (List.getElem_mem _)).1
    simp only [sub_zero] at hu
    have hed := T.edge_norm_le_dMax (hcyc_sph.2.2 ⟨i.val, by simpa using i.isLt⟩)
    have hsub : T.pos cyc_sph[i.val] =
        (((1 - s : ℝ) : ℂ) * T.pos cyc_sph[i.val] +
          (s : ℂ) * T.pos (cyc_sph[(i.val + 1) % cyc_sph.length]'(Nat.mod_lt _ (by have := hcyc_sph.1; omega)))) -
        (s : ℂ) * (T.pos (cyc_sph[(i.val + 1) % cyc_sph.length]'(Nat.mod_lt _ (by have := hcyc_sph.1; omega))) -
          T.pos cyc_sph[i.val]) := by push_cast; ring
    have htri := norm_sub_le
      (((1 - s : ℝ) : ℂ) * T.pos cyc_sph[i.val] +
        (s : ℂ) * T.pos (cyc_sph[(i.val + 1) % cyc_sph.length]'(Nat.mod_lt _ (by have := hcyc_sph.1; omega))))
      ((s : ℂ) * (T.pos (cyc_sph[(i.val + 1) % cyc_sph.length]'(Nat.mod_lt _ (by have := hcyc_sph.1; omega))) -
        T.pos cyc_sph[i.val]))
    rw [← hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0] at htri
    nlinarith [norm_nonneg (T.pos (cyc_sph[(i.val + 1) % cyc_sph.length]'(Nat.mod_lt _ (by have := hcyc_sph.1; omega))) -
      T.pos cyc_sph[i.val])]
  have hwind_sph_50 : ∀ z : ℂ, ‖z‖ ≤ 50 * m → windingSum (cyc_sph.map T.pos) z = 2 * Real.pi := by
    intro z hz
    let seg : ℝ → ℂ := fun s => (s : ℂ) * z
    have hconst := windingSum_const_on_path (cyc_sph.map T.pos) (by simp; have := hcyc_sph.1; omega)
      (by fun_prop : ContinuousOn seg (Set.Icc 0 1)) (fun s ⟨hs0, hs1⟩ i hi => by
        have hge := htrace_sph_ge (seg s) ⟨i, hi⟩
        have hle : ‖seg s‖ ≤ 50 * m := by
          simp only [seg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
          nlinarith [norm_nonneg z]
        linarith)
    have h0 : seg 0 = 0 := by simp [seg]
    have h1 : seg 1 = z := by simp [seg]
    rw [h0, h1, h0_sph_wind] at hconst; exact hconst.symm
  -- Every triangle with a vertex inside `B(0, 40 * m)` lies in `F_sph_in`!
  have hface_40_in : ∀ t : T.F, (∃ j : Fin 3, ‖T.pos (T.triVerts t j)‖ ≤ 40 * m) → t ∈ F_sph_in := by
    rintro t ⟨j, hj⟩
    rw [T.mem_interiorFaces_iff hcyc_sph]
    apply hwind_sph_50
    have hdiff : T.barycenter t - T.pos (T.triVerts t j) =
        (1 / 3 : ℂ) * ((T.pos (T.triVerts t (j + 1)) - T.pos (T.triVerts t j)) +
                       (T.pos (T.triVerts t (j + 2)) - T.pos (T.triVerts t j))) := by
      unfold PeriodicTriangulation.barycenter triBarycenter PeriodicTriangulation.triPos
      rcases fin3_cases j with rfl | rfl | rfl <;> simp only [Fin.reduceAdd] <;> ring
    have h1 := T.edge_norm_le_dMax (T.tri_adj t j (j + 1) (fin3_add1_ne_self j).symm)
    have h2 := T.edge_norm_le_dMax (T.tri_adj t j (j + 2) (fin3_add2_ne_self j).symm)
    have htri := norm_add_le (T.barycenter t - T.pos (T.triVerts t j)) (T.pos (T.triVerts t j))
    rw [sub_add_cancel] at htri
    have hbd : ‖T.barycenter t - T.pos (T.triVerts t j)‖ ≤ T.dMax := by
      rw [hdiff, norm_mul]; norm_num
      have := norm_add_le (T.pos (T.triVerts t (j + 1)) - T.pos (T.triVerts t j))
        (T.pos (T.triVerts t (j + 2)) - T.pos (T.triVerts t j))
      linarith
    linarith
  -- Define the test function `g : ℝ × ℝ → ℝ` and discrete weight `f : T_sph.F → ℂ`!
  let g : ℝ × ℝ → ℝ := fun p => phiBump (p.1 / m) * psiBump (p.2 / n)
  let f : T_sph.F → ℂ := fun t' =>
    let zb := triBarycenter (fun j => P.embed (T_sph.verts t' j))
    ((g (zb.re, zb.im) : ℝ) : ℂ)
  -- Support of `f` inside `P.Fpl`: triangles in `[-1.1 m, 1.1 m] × [1.4 n, 6.6 n]`!
  let supp : Finset T_sph.F :=
    P.Fpl.filter fun t' =>
      let zb := triBarycenter (fun j => P.embed (T_sph.verts t' j))
      |zb.re| ≤ m ∧ 1.5 * n ≤ zb.im ∧ zb.im ≤ 6.5 * n
  have hsupp_zero : ∀ t' ∈ P.Fpl, t' ∉ supp → f t' = 0 := by
    intro t' ht' hnot
    simp only [supp, Finset.mem_filter, ht', true_and] at hnot
    push Not at hnot
    simp only [f, g, Complex.ofReal_eq_zero]
    set zb := triBarycenter (fun j => P.embed (T_sph.verts t' j))
    by_cases hre : |zb.re| ≤ m
    · have him := hnot hre
      by_cases hlo : 1.5 * n ≤ zb.im
      · have hhi : 6.5 * n < zb.im := him hlo
        have hpsi : psiBump (zb.im / n) = 0 := psiBump_eq_zero_of_ge _ ((le_div_iff₀ hn_pos).mpr (le_of_lt hhi))
        simp [hpsi]
      · have hpsi : psiBump (zb.im / n) = 0 := psiBump_eq_zero_of_le _ ((div_le_iff₀ hn_pos).mpr (le_of_lt (not_le.mp hlo)))
        simp [hpsi]
    · have hgt : 1 < |zb.re / m| := by rw [abs_div, abs_of_pos hm_pos, one_lt_div hm_pos]; exact not_le.mp hre
      simp [phiBump, not_le.mpr hgt]
  have hf_bound : ∀ t' ∈ P.Fpl, ‖f t'‖ ≤ 1 := by
    intro t' _
    simp only [f, g, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have h1 := phiBump_nonneg ((triBarycenter (fun j => P.embed (T_sph.verts t' j))).re / m)
    have h2 := phiBump_le_one ((triBarycenter (fun j => P.embed (T_sph.verts t' j))).re / m)
    have h3 := psiBump_nonneg ((triBarycenter (fun j => P.embed (T_sph.verts t' j))).im / n)
    have h4 := psiBump_le_one ((triBarycenter (fun j => P.embed (T_sph.verts t' j))).im / n)
    rw [abs_of_nonneg h1, abs_of_nonneg h3]; nlinarith
  have hdiam_bound : ∀ t' ∈ P.Fpl, triDiam (fun j => P.embed (T_sph.verts t' j)) ≤ T.dMax := by
    intro t' ht'
    obtain ⟨t, _, hverts⟩ := hfaces_out t' ht'
    have hpos_eq : (fun j => P.embed (T_sph.verts t' j)) = T.triPos t := by
      funext j; exact hembed _ _ (hverts j)
    rw [hpos_eq]
    obtain ⟨⟨a, t₀⟩, ⟨ht₀, rfl⟩, _⟩ := T.fundFaces_tile t
    have hshift : triDiam (T.triPos (T.shiftF a t₀)) = triDiam (T.triPos t₀) := by
      unfold triDiam PeriodicTriangulation.triPos
      have hd : ∀ i j : Fin 3,
          T.pos (T.triVerts (T.shiftF a t₀) i) - T.pos (T.triVerts (T.shiftF a t₀) j) =
          T.pos (T.triVerts t₀ i) - T.pos (T.triVerts t₀ j) := fun i j => by
        rw [T.shiftF_verts, T.shiftF_verts, T.shiftV_pos, T.shiftV_pos]; ring
      rw [hd, hd, hd]
    rw [hshift]
    exact Finset.le_sup' (fun u => triDiam (T.triPos u)) ht₀
  -- Map `supp` injectively into `T.F` inside `[-1.1 m, 1.1 m] × [1.4 n, 6.6 n]` -> `supp.card ≤ (14 / T.aMin) * (m * n)`!
  have hsupp_card : (supp.card : ℝ) * T.aMin ≤ 14 * m * n := by
    let toF : T_sph.F → T.F := fun t' =>
      if h : t' ∈ P.Fpl then (hfaces_out t' h).choose else T.fundFaces_nonempty.choose
    have htoF_inj : ∀ t₁ ∈ supp, ∀ t₂ ∈ supp, toF t₁ = toF t₂ → t₁ = t₂ := by
      intro t₁ ht₁ t₂ ht₂ heq
      have h1P : t₁ ∈ P.Fpl := (Finset.mem_filter.mp ht₁).1
      have h2P : t₂ ∈ P.Fpl := (Finset.mem_filter.mp ht₂).1
      simp only [toF, h1P, h2P, ↓reduceDIte] at heq
      have hv1 := (hfaces_out t₁ h1P).choose_spec.2
      have hv2 := (hfaces_out t₂ h2P).choose_spec.2
      have hveq : ∀ j : Fin 3, T_sph.verts t₁ j = T_sph.verts t₂ j := fun j =>
        hinj _ _ _ (hv1 j) (by rw [heq]; exact hv2 j)
      exact (T_sph.oriented_edge_unique (j₁ := 0) (j₂ := 0) (hveq 1) (hveq 2)).1
    let K : Finset T.F := supp.image toF
    have hK_card : K.card = supp.card := Finset.card_image_of_injOn fun a ha b hb h => htoF_inj a ha b hb h
    rw [← hK_card]
    refine le_trans (T.card_faces_mul_aMin_le_box K (A := 1.1 * m) (B₁ := 1.4 * n) (B₂ := 6.6 * n)
      (by positivity) (by linarith) ?_) (by nlinarith)
    intro t ht j
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp ht
    have hP' : t' ∈ P.Fpl := (Finset.mem_filter.mp ht').1
    have hzb := (Finset.mem_filter.mp ht').2
    simp only [toF, hP', ↓reduceDIte]
    have hverts := (hfaces_out t' hP').choose_spec.2
    have hpos_eq : (fun k => P.embed (T_sph.verts t' k)) = T.triPos (hfaces_out t' hP').choose := by
      funext k; exact hembed _ _ (hverts k)
    have hdist : ‖T.pos (T.triVerts (hfaces_out t' hP').choose j) -
        triBarycenter (fun k => P.embed (T_sph.verts t' k))‖ ≤ T.dMax := by
      rw [hpos_eq]
      have hdiff : T.pos (T.triVerts (hfaces_out t' hP').choose j) -
          triBarycenter (T.triPos (hfaces_out t' hP').choose) =
          (1 / 3 : ℂ) * ((T.pos (T.triVerts (hfaces_out t' hP').choose j) -
                          T.pos (T.triVerts (hfaces_out t' hP').choose (j + 1))) +
                         (T.pos (T.triVerts (hfaces_out t' hP').choose j) -
                          T.pos (T.triVerts (hfaces_out t' hP').choose (j + 2)))) := by
        unfold triBarycenter PeriodicTriangulation.triPos
        rcases fin3_cases j with rfl | rfl | rfl <;> simp only [Fin.reduceAdd] <;> ring
      rw [hdiff, norm_mul]; norm_num
      have h1 := T.edge_norm_le_dMax (T.tri_adj (hfaces_out t' hP').choose (j + 1) j (fin3_add1_ne_self j))
      have h2 := T.edge_norm_le_dMax (T.tri_adj (hfaces_out t' hP').choose (j + 2) j (fin3_add2_ne_self j))
      have := norm_add_le
        (T.pos (T.triVerts (hfaces_out t' hP').choose j) - T.pos (T.triVerts (hfaces_out t' hP').choose (j + 1)))
        (T.pos (T.triVerts (hfaces_out t' hP').choose j) - T.pos (T.triVerts (hfaces_out t' hP').choose (j + 2)))
      linarith
    have hre := le_trans (Complex.abs_re_le_norm _) hdist
    have him := le_trans (Complex.abs_im_le_norm _) hdist
    have hr := abs_le.mp hre; have hi' := abs_le.mp him
    have hzr := abs_le.mp hzb.1
    simp only [Complex.sub_re, Complex.sub_im] at hr hi'
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith [hzb.2.1], by linarith [hzb.2.2]⟩
  -- Bessel upper bound!
  let E_bessel : ℝ :=
    (1 / (2 ^ Fintype.card T_sph.V : ℝ)) *
      ∑ ω : T_sph.V → Bool, ∑ lam ∈ T_sph.labelsOf ω, ‖T_sph.Vfield P f ω lam‖ ^ 2
  have hbessel : E_bessel ≤ (84 * T.dMax ^ 2 / T.aMin) * (m * n) := by
    have h1 := bounded_aspect_ratio_bessel_upper T_sph P f supp 1 T.dMax (by norm_num) (le_of_lt hd_pos)
      hsupp_zero hf_bound hdiam_bound
    have h2 : (supp.card : ℝ) ≤ 14 * m * n / T.aMin := (le_div_iff₀ ha_pos).mpr hsupp_card
    calc E_bessel ≤ 6 * T.dMax ^ 2 * 1 ^ 2 * (supp.card : ℝ) := h1
      _ ≤ 6 * T.dMax ^ 2 * 1 ^ 2 * (14 * m * n / T.aMin) := by
          apply mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (84 * T.dMax ^ 2 / T.aMin) * (m * n) := by ring
  -- === STEP 2–3: On EVERY `ω_sph` whose lift lies in `E₁ ∩ E₂`, construct `lam = (L, C) ∈ labelsOf ω_sph`
  -- with `‖V_lam(f)‖ ≥ m - (56 * T.dMax^2 / T.aMin) * n`! ===
  let lift : (T_sph.V → Bool) → (T.V → Bool) := fun ω u =>
    if h : ∃ v : T_sph.V, ιV v = some u then ω h.choose else false
  have hpointwise : ∀ ω_sph : T_sph.V → Bool, lift ω_sph ∈ E₁ ∩ E₂ →
      ∃ lam ∈ T_sph.labelsOf ω_sph,
        m - (56 * T.dMax ^ 2 / T.aMin) * n ≤ ‖T_sph.Vfield P f ω_sph lam‖ := by
    intro ω_sph ⟨hE1, hE2⟩
    -- 1. Extract the simple lex-max-CCW cycles `γ_in` (black) and `γ_out` (white)!
    have h62 : (2 * 2.5 + 1.2 : ℝ) = 6.2 := by norm_num
    have h122 : (2 * 5.5 + 1.2 : ℝ) = 12.2 := by norm_num
    obtain ⟨γ_in, hγin, hccw_in, hγin_prop, h0_in_wind⟩ :=
      four_rects_frame_cycle T true hn hnm (k := 2.5) (by norm_num)
        (by simpa [pB1, latPt, Complex.ofReal_neg] using haB1) (by simpa [pT1, latPt] using haT1)
        (by simpa [pL1, latPt, Complex.ofReal_neg] using haL1) (by simpa [pR1, latPt] using haR1)
        (by rw [h62]; exact Set.mem_iInter.mp hE1 0)
        (by rw [h62]; exact Set.mem_iInter.mp hE1 1)
        (by rw [h62]; exact Set.mem_iInter.mp hE1 2)
        (by rw [h62]; exact Set.mem_iInter.mp hE1 3)
    obtain ⟨γ_out, hγout, hccw_out, hγout_prop, h0_out_wind⟩ :=
      four_rects_frame_cycle T false hn hnm (k := 5.5) (by norm_num)
        (by simpa [pB2, latPt, Complex.ofReal_neg] using haB2) (by simpa [pT2, latPt] using haT2)
        (by simpa [pL2, latPt, Complex.ofReal_neg] using haL2) (by simpa [pR2, latPt] using haR2)
        (by rw [h122]; exact Set.mem_iInter.mp hE2 0)
        (by rw [h122]; exact Set.mem_iInter.mp hE2 1)
        (by rw [h122]; exact Set.mem_iInter.mp hE2 2)
        (by rw [h122]; exact Set.mem_iInter.mp hE2 3)
    set F_in := T.interiorFaces γ_in
    set F_out := T.interiorFaces γ_out
    have hbd_in := T.exact_boundary_interiorFaces hγin hccw_in
    have hbd_out := T.exact_boundary_interiorFaces hγout hccw_out
    have hdisk_in := T.interiorFaces_disk_properties F_in.card γ_in rfl hγin hccw_in
    -- Basic geometric inclusions:
    -- (a) `Q_bot = [-1.5 m, 1.5 m] × [1.5 n, 1.8 n]` lies strictly inside `γ_in` (so `windingSum γ_in = 2π` on `[-1.8 m, 1.8 m] × [-1.8 n, 1.8 n]`)!
    have htrace_in_out : ∀ z ∈ polyTrace (γ_in.map T.pos), 1.9 * m ≤ |z.re| ∨ 1.9 * n ≤ |z.im| := by
      rintro z ⟨i, s, hs0, hs1, rfl⟩
      simp only [List.length_map, List.getElem_map]
      have hp := (hγin_prop γ_in[i.val] (List.getElem_mem _)).2.2.2
      have hed := T.edge_norm_le_dMax (hγin.2.2 ⟨i.val, by simpa using i.isLt⟩)
      have hdiff : (((1 - s : ℝ) : ℂ) * T.pos γ_in[i.val] +
          (s : ℂ) * T.pos (γ_in[(i.val + 1) % γ_in.length]'(Nat.mod_lt _ (by have := hγin.1; omega)))) -
          T.pos γ_in[i.val] =
          (s : ℂ) * (T.pos (γ_in[(i.val + 1) % γ_in.length]'(Nat.mod_lt _ (by have := hγin.1; omega))) -
            T.pos γ_in[i.val]) := by push_cast; ring
      have hnd : ‖(((1 - s : ℝ) : ℂ) * T.pos γ_in[i.val] +
          (s : ℂ) * T.pos (γ_in[(i.val + 1) % γ_in.length]'(Nat.mod_lt _ (by have := hγin.1; omega)))) -
          T.pos γ_in[i.val]‖ ≤ T.dMax := by
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
        nlinarith [norm_nonneg (T.pos (γ_in[(i.val + 1) % γ_in.length]'(Nat.mod_lt _ (by have := hγin.1; omega))) -
          T.pos γ_in[i.val])]
      have hre := le_trans (Complex.abs_re_le_norm _) hnd
      have him := le_trans (Complex.abs_im_le_norm _) hnd
      rcases hp with h | h
      · left; have := abs_sub_abs_le_abs_sub (T.pos γ_in[i.val]).re
          ((((1 - s : ℝ) : ℂ) * T.pos γ_in[i.val] +
            (s : ℂ) * T.pos (γ_in[(i.val + 1) % γ_in.length]'(Nat.mod_lt _ (by have := hγin.1; omega))))).re
        rw [abs_sub_comm] at this; simp only [Complex.sub_re] at hre; linarith
      · right; have := abs_sub_abs_le_abs_sub (T.pos γ_in[i.val]).im
          ((((1 - s : ℝ) : ℂ) * T.pos γ_in[i.val] +
            (s : ℂ) * T.pos (γ_in[(i.val + 1) % γ_in.length]'(Nat.mod_lt _ (by have := hγin.1; omega))))).im
        rw [abs_sub_comm] at this; simp only [Complex.sub_im] at him; linarith
    have hwind_in_box : ∀ z : ℂ, |z.re| ≤ 1.85 * m → |z.im| ≤ 1.85 * n →
        windingSum (γ_in.map T.pos) z = 2 * Real.pi := by
      intro z hzr hzi
      let seg : ℝ → ℂ := fun s => (s : ℂ) * z
      have hconst := windingSum_const_on_path (γ_in.map T.pos) (by simp; have := hγin.1; omega)
        (by fun_prop : ContinuousOn seg (Set.Icc 0 1)) (fun s ⟨hs0, hs1⟩ i hi => by
          have hout := htrace_in_out (seg s) ⟨i, hi⟩
          have hr : |(seg s).re| ≤ 1.85 * m := by
            simp only [seg, Complex.re_ofReal_mul, abs_mul, abs_of_nonneg hs0]; nlinarith [abs_nonneg z.re]
          have hi' : |(seg s).im| ≤ 1.85 * n := by
            simp only [seg, Complex.im_ofReal_mul, abs_mul, abs_of_nonneg hs0]; nlinarith [abs_nonneg z.im]
          rcases hout with h | h <;> linarith)
      have h0 : seg 0 = 0 := by simp [seg]
      have h1 : seg 1 = z := by simp [seg]
      rw [h0, h1, h0_in_wind] at hconst; exact hconst.symm
    -- (b) Every point in `[-4.8 m, 4.8 m] × [-4.8 n, 4.8 n]` has `windingSum γ_out = 2π`!
    have htrace_out_in : ∀ z ∈ polyTrace (γ_out.map T.pos), 4.9 * m ≤ |z.re| ∨ 4.9 * n ≤ |z.im| := by
      rintro z ⟨i, s, hs0, hs1, rfl⟩
      simp only [List.length_map, List.getElem_map]
      have hp := (hγout_prop γ_out[i.val] (List.getElem_mem _)).2.2.2
      have hed := T.edge_norm_le_dMax (hγout.2.2 ⟨i.val, by simpa using i.isLt⟩)
      have hdiff : (((1 - s : ℝ) : ℂ) * T.pos γ_out[i.val] +
          (s : ℂ) * T.pos (γ_out[(i.val + 1) % γ_out.length]'(Nat.mod_lt _ (by have := hγout.1; omega)))) -
          T.pos γ_out[i.val] =
          (s : ℂ) * (T.pos (γ_out[(i.val + 1) % γ_out.length]'(Nat.mod_lt _ (by have := hγout.1; omega))) -
            T.pos γ_out[i.val]) := by push_cast; ring
      have hnd : ‖(((1 - s : ℝ) : ℂ) * T.pos γ_out[i.val] +
          (s : ℂ) * T.pos (γ_out[(i.val + 1) % γ_out.length]'(Nat.mod_lt _ (by have := hγout.1; omega)))) -
          T.pos γ_out[i.val]‖ ≤ T.dMax := by
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
        nlinarith [norm_nonneg (T.pos (γ_out[(i.val + 1) % γ_out.length]'(Nat.mod_lt _ (by have := hγout.1; omega))) -
          T.pos γ_out[i.val])]
      have hre := le_trans (Complex.abs_re_le_norm _) hnd
      have him := le_trans (Complex.abs_im_le_norm _) hnd
      rcases hp with h | h
      · left; have := abs_sub_abs_le_abs_sub (T.pos γ_out[i.val]).re
          ((((1 - s : ℝ) : ℂ) * T.pos γ_out[i.val] +
            (s : ℂ) * T.pos (γ_out[(i.val + 1) % γ_out.length]'(Nat.mod_lt _ (by have := hγout.1; omega))))).re
        rw [abs_sub_comm] at this; simp only [Complex.sub_re] at hre; linarith
      · right; have := abs_sub_abs_le_abs_sub (T.pos γ_out[i.val]).im
          ((((1 - s : ℝ) : ℂ) * T.pos γ_out[i.val] +
            (s : ℂ) * T.pos (γ_out[(i.val + 1) % γ_out.length]'(Nat.mod_lt _ (by have := hγout.1; omega))))).im
        rw [abs_sub_comm] at this; simp only [Complex.sub_im] at him; linarith
    have hwind_out_box : ∀ z : ℂ, |z.re| ≤ 4.8 * m → |z.im| ≤ 4.8 * n →
        windingSum (γ_out.map T.pos) z = 2 * Real.pi := by
      intro z hzr hzi
      let seg : ℝ → ℂ := fun s => (s : ℂ) * z
      have hconst := windingSum_const_on_path (γ_out.map T.pos) (by simp; have := hγout.1; omega)
        (by fun_prop : ContinuousOn seg (Set.Icc 0 1)) (fun s ⟨hs0, hs1⟩ i hi => by
          have hout := htrace_out_in (seg s) ⟨i, hi⟩
          have hr : |(seg s).re| ≤ 4.8 * m := by
            simp only [seg, Complex.re_ofReal_mul, abs_mul, abs_of_nonneg hs0]; nlinarith [abs_nonneg z.re]
          have hi' : |(seg s).im| ≤ 4.8 * n := by
            simp only [seg, Complex.im_ofReal_mul, abs_mul, abs_of_nonneg hs0]; nlinarith [abs_nonneg z.im]
          rcases hout with h | h <;> linarith)
      have h0 : seg 0 = 0 := by simp [seg]
      have h1 : seg 1 = z := by simp [seg]
      rw [h0, h1, h0_out_wind] at hconst; exact hconst.symm
    -- (c) Every point with `|z.re| ≥ 6.18 * m` or `|z.im| ≥ 6.18 * n` has `windingSum γ_out = 0`!
    have hwind_out_zero : ∀ z : ℂ, 6.18 * m ≤ |z.re| ∨ 6.18 * n ≤ |z.im| →
        windingSum (γ_out.map T.pos) z = 0 := fun z hfar =>
      windingSum_eq_zero_of_outside_box (γ_out.map T.pos) (by simp; have := hγout.1; omega)
        (A := 6.15 * m) (B := 6.15 * n) (by positivity) (by positivity)
        (fun p hp => by
          rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
          have hb := hγout_prop v hv
          exact ⟨by linarith [hb.2.1], by linarith [hb.2.2.1]⟩)
        (hfar.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith)))
    -- Every face `t ∈ F_out` has barycenter in `[-6.18 m, 6.18 m] × [-6.18 n, 6.18 n]`, hence all vertices
    -- inside `[-6.19 m, 6.19 m] × [-6.19 n, 6.19 n]`, hence `F_out ⊆ F_sph_in`!
    have hFout_box : ∀ t ∈ F_out, ∀ j : Fin 3,
        |(T.pos (T.triVerts t j)).re| ≤ 6.19 * m ∧ |(T.pos (T.triVerts t j)).im| ≤ 6.19 * n := by
      intro t ht j
      have hw := (T.mem_interiorFaces_iff hγout t).mp ht
      have hzb : |(T.barycenter t).re| < 6.18 * m ∧ |(T.barycenter t).im| < 6.18 * n := by
        constructor <;> (by_contra h; push Not at h)
        · have := hwind_out_zero (T.barycenter t) (Or.inl h); linarith [Real.pi_pos]
        · have := hwind_out_zero (T.barycenter t) (Or.inr h); linarith [Real.pi_pos]
      have hdist : ‖T.pos (T.triVerts t j) - T.barycenter t‖ ≤ T.dMax := by
        have hdiff : T.pos (T.triVerts t j) - T.barycenter t =
            (1 / 3 : ℂ) * ((T.pos (T.triVerts t j) - T.pos (T.triVerts t (j + 1))) +
                           (T.pos (T.triVerts t j) - T.pos (T.triVerts t (j + 2)))) := by
          unfold PeriodicTriangulation.barycenter triBarycenter PeriodicTriangulation.triPos
          rcases fin3_cases j with rfl | rfl | rfl <;> simp only [Fin.reduceAdd] <;> ring
        rw [hdiff, norm_mul]; norm_num
        have h1 := T.edge_norm_le_dMax (T.tri_adj t (j + 1) j (fin3_add1_ne_self j))
        have h2 := T.edge_norm_le_dMax (T.tri_adj t (j + 2) j (fin3_add2_ne_self j))
        have := norm_add_le
          (T.pos (T.triVerts t j) - T.pos (T.triVerts t (j + 1)))
          (T.pos (T.triVerts t j) - T.pos (T.triVerts t (j + 2)))
        linarith
      have hre := le_trans (Complex.abs_re_le_norm _) hdist
      have him := le_trans (Complex.abs_im_le_norm _) hdist
      have hsr : (T.pos (T.triVerts t j)).re = (T.pos (T.triVerts t j) - T.barycenter t).re + (T.barycenter t).re := by simp
      have hsi : (T.pos (T.triVerts t j)).im = (T.pos (T.triVerts t j) - T.barycenter t).im + (T.barycenter t).im := by simp
      exact ⟨by rw [hsr]; exact le_trans (abs_add_le _ _) (by linarith),
             by rw [hsi]; exact le_trans (abs_add_le _ _) (by linarith)⟩
    have hFout_sub_sph : F_out ⊆ F_sph_in := by
      intro t ht
      apply hface_40_in t
      refine ⟨0, ?_⟩
      have hb := hFout_box t ht 0
      exact le_trans (Complex.norm_le_abs_re_add_abs_im _) (by linarith)
    -- Every face `t ∈ F_in` lies in `F_out` (because its vertices lie inside `[-3.2 m, 3.2 m] × [-3.2 n, 3.2 n]`)!
    have hFin_sub_Fout : F_in ⊆ F_out := by
      intro t ht
      have hw := (T.mem_interiorFaces_iff hγin t).mp ht
      have hnotin_far : ∀ z : ℂ, 4.8 * m < |z.re| ∨ 4.8 * n < |z.im| → windingSum (γ_in.map T.pos) z = 0 :=
        fun z hfar =>
          windingSum_eq_zero_of_outside_box (γ_in.map T.pos) (by simp; have := hγin.1; omega)
            (A := 3.15 * m) (B := 3.15 * n) (by positivity) (by positivity)
            (fun p hp => by
              rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
              have hb := hγin_prop v hv
              exact ⟨by linarith [hb.2.1], by linarith [hb.2.2.1]⟩)
            (hfar.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith)))
      have hzb : |(T.barycenter t).re| ≤ 4.8 * m ∧ |(T.barycenter t).im| ≤ 4.8 * n := by
        constructor <;> (by_contra h; push Not at h)
        · have := hnotin_far (T.barycenter t) (Or.inl h); linarith [Real.pi_pos]
        · have := hnotin_far (T.barycenter t) (Or.inr h); linarith [Real.pi_pos]
      exact (T.mem_interiorFaces_iff hγout t).mpr (hwind_out_box _ hzb.1 hzb.2)
    -- Every vertex of `γ_in` and `γ_out` lifts into `T_sph.V` with the same color!
    have hVout_sub_sph : T.vertsOfFaces F_out ⊆ V_sph_in := fun u hu => by
      obtain ⟨t, ht, j, rfl⟩ := (T.mem_vertsOfFaces_iff F_out u).mp hu
      exact (T.mem_vertsOfFaces_iff F_sph_in _).mpr ⟨t, hFout_sub_sph ht, j, rfl⟩
    have hγin_in_Vout : ∀ u ∈ γ_in, u ∈ T.vertsOfFaces F_out ∧ u ∉ γ_out := by
      intro u hu
      refine ⟨?_, fun hu2 => ?_⟩
      · have h1 := T.cyc_subset_vertsOfFaces hγin hccw_in u hu
        obtain ⟨t, ht, j, rfl⟩ := (T.mem_vertsOfFaces_iff F_in u).mp h1
        exact (T.mem_vertsOfFaces_iff F_out _).mpr ⟨t, hFin_sub_Fout ht, j, rfl⟩
      · have h1 := (hγin_prop u hu).1
        have h2 := (hγout_prop u hu2).1
        rw [h1] at h2; exact Bool.noConfusion h2
    have hγout_in_Vout : ∀ u ∈ γ_out, u ∈ T.vertsOfFaces F_out := T.cyc_subset_vertsOfFaces hγout hccw_out
    have hcolor_sph : ∀ (v : T_sph.V) (u : T.V), ιV v = some u → ω_sph v = lift ω_sph u := by
      intro v u hv
      simp only [lift]
      have hex : ∃ w : T_sph.V, ιV w = some u := ⟨v, hv⟩
      rw [dif_pos hex]
      congr 1; exact hinj v hex.choose u hv hex.choose_spec
    -- Define `v0_in ∈ T_sph.V` for `γ_in[0]`!
    have hu0_sph : γ_in[0]'(by have := hγin.1; omega) ∈ V_sph_in :=
      hVout_sub_sph (hγin_in_Vout _ (List.getElem_mem _)).1
    obtain ⟨v0_in, hv0_in⟩ := (hV_in_iff _).mp hu0_sph
    have hv0_black : ω_sph v0_in = true := by
      rw [hcolor_sph v0_in _ hv0_in]; exact (hγin_prop _ (List.getElem_mem _)).1
    -- Define `B_in` = black connected component of `v0_in` in `T_sph.G`!
    let B_in : Finset T_sph.V :=
      Finset.univ.filter fun v =>
        ∃ hv : ω_sph v = true,
          (T_sph.G.induce {w : T_sph.V | ω_sph w = true}).Reachable ⟨v0_in, hv0_black⟩ ⟨v, hv⟩
    have hv0_Bin : v0_in ∈ B_in :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0_black, SimpleGraph.Reachable.refl _⟩
    -- Every vertex of `γ_in` lies in `B_in`!
    have hγin_sub_Bin : ∀ v : T_sph.V, ∀ u ∈ γ_in, ιV v = some u → v ∈ B_in := by
      intro v u hu hv
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hu
      suffices ∀ (k : ℕ) (hk : k < γ_in.length) (w : T_sph.V), ιV w = some (γ_in[k]'hk) → w ∈ B_in by
        exact this idx hidx v hv
      intro k
      induction k with
      | zero =>
        intro hk w hw
        have heq : w = v0_in := hinj w v0_in _ hw hv0_in
        exact heq ▸ hv0_Bin
      | succ k ih =>
        intro hk w hw
        have hk' : k < γ_in.length := by omega
        obtain ⟨w_prev, hw_prev⟩ := (hV_in_iff _).mp (hVout_sub_sph (hγin_in_Vout _ (List.getElem_mem hk')).1)
        have hprev_Bin := ih hk' w_prev hw_prev
        have hw_black : ω_sph w = true := by
          rw [hcolor_sph w _ hw]; exact (hγin_prop _ (List.getElem_mem hk)).1
        have hadj_T : s(γ_in[k]'hk', γ_in[k + 1]'hk) ∈ T.edgesOfFaces F_sph_in := by
          have h1 := (hbd_in.1 ⟨k, hk'⟩).1
          have hmod : (k + 1) % γ_in.length = k + 1 := Nat.mod_eq_of_lt hk
          have hspec1 : T.triVerts (T.edge_two_faces (hγin.2.2 ⟨k, hk'⟩)).choose.1
              ((T.edge_two_faces (hγin.2.2 ⟨k, hk'⟩)).choose.2 + 1) = γ_in[k]'hk' :=
            (T.edge_two_faces (hγin.2.2 ⟨k, hk'⟩)).choose_spec.1.1
          have hspec2 : T.triVerts (T.edge_two_faces (hγin.2.2 ⟨k, hk'⟩)).choose.1
              ((T.edge_two_faces (hγin.2.2 ⟨k, hk'⟩)).choose.2 + 2) = γ_in[k + 1]'hk := by
            have h2 := (T.edge_two_faces (hγin.2.2 ⟨k, hk'⟩)).choose_spec.1.2
            simpa only [hmod] using h2
          exact (T.mem_edgesOfFaces_iff F_sph_in _).mpr
            ⟨(T.edge_two_faces (hγin.2.2 ⟨k, hk'⟩)).choose.1, hFout_sub_sph (hFin_sub_Fout h1),
              (T.edge_two_faces (hγin.2.2 ⟨k, hk'⟩)).choose.2, by rw [hspec1, hspec2]⟩
        have hadj_w : T_sph.G.Adj w_prev w := (hadj_sph w_prev w _ _ hw_prev hw).mpr hadj_T
        obtain ⟨hprev_b, hreach⟩ := (Finset.mem_filter.mp hprev_Bin).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_black,
          hreach.trans (SimpleGraph.Adj.reachable (show (T_sph.G.induce _).Adj ⟨w_prev, hprev_b⟩ ⟨w, hw_black⟩ from hadj_w))⟩
    -- Every vertex of `B_in` has `ιV v = some u` with `u ∈ T.vertsOfFaces F_out` and `u ∉ γ_out`!
    have hBin_inside_out : ∀ v ∈ B_in, ∃ u ∈ T.vertsOfFaces F_out, u ∉ γ_out ∧ ιV v = some u := by
      intro v hv
      obtain ⟨hvb, hreach⟩ := (Finset.mem_filter.mp hv).2
      obtain ⟨p⟩ := hreach
      suffices ∀ (a b : {w : T_sph.V | ω_sph w = true}),
          (T_sph.G.induce {w : T_sph.V | ω_sph w = true}).Walk a b →
          (∃ u ∈ T.vertsOfFaces F_out, u ∉ γ_out ∧ ιV a.1 = some u) →
          (∃ u ∈ T.vertsOfFaces F_out, u ∉ γ_out ∧ ιV b.1 = some u) by
        exact this ⟨v0_in, hv0_black⟩ ⟨v, hvb⟩ p ⟨_, (hγin_in_Vout _ (List.getElem_mem _)).1,
          (hγin_in_Vout _ (List.getElem_mem _)).2, hv0_in⟩
      intro a b p
      induction p with
      | nil => exact id
      | @cons x y z hstep _ ih =>
        intro ⟨ux, hux_V, hux_not, hux_eq⟩
        apply ih
        have hy_not_inf : y.1 ≠ v_inf := by
          intro hinf
          have hcyc_mem : ux ∈ cyc_sph := (hadj_inf x.1 ux hux_eq).mp (hinf ▸ hstep)
          have hnorm_sph := (hcyc_sph_ann ux hcyc_mem).1
          simp only [sub_zero] at hnorm_sph
          obtain ⟨t, ht, j, rfl⟩ := (T.mem_vertsOfFaces_iff F_out ux).mp hux_V
          have hbox := hFout_box t ht j
          have hnorm_out : ‖T.pos (T.triVerts t j)‖ ≤ 13 * m :=
            le_trans (Complex.norm_le_abs_re_add_abs_im _) (by linarith)
          linarith
        cases hy_opt : ιV y.1 with
        | none => exact absurd ((hv_inf_iff y.1).mp hy_opt) hy_not_inf
        | some uy =>
          have huy_not_out : uy ∉ γ_out := fun hmem => by
            have h1 := (hγout_prop uy hmem).1
            have h2 := hcolor_sph y.1 uy hy_opt
            rw [y.2] at h2; rw [← h2] at h1; exact Bool.noConfusion h1
          have hedge_in : s(ux, uy) ∈ T.edgesOfFaces F_sph_in := (hadj_sph x.1 y.1 ux uy hux_eq hy_opt).mp hstep
          obtain ⟨t, _, j, hj⟩ := (T.mem_edgesOfFaces_iff F_sph_in _).mp hedge_in
          have ht_in_out : t ∈ F_out := by
            by_contra hout
            obtain ⟨t_x, htx_in, jx, hjx⟩ := (T.mem_vertsOfFaces_iff F_out ux).mp hux_V
            have ht_ux : ∃ k : Fin 3, T.triVerts t k = ux := by
              rcases Sym2.eq_iff.mp hj with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact ⟨j + 1, h1⟩
              · exact ⟨j + 2, h2⟩
            obtain ⟨k, hk⟩ := ht_ux
            obtain ⟨ta, ja, hta_in, hta_v, hta_out⟩ :=
              T.exists_boundary_edge_at_shared_vertex F_out htx_in hout hjx hk
            obtain ⟨i, hi1, hi2⟩ := (hbd_out.2 ta hta_in ja).mp hta_out
            apply hux_not
            rcases hta_v with h1 | h2
            · rw [← h1, ← hi1]; exact List.getElem_mem _
            · rw [← h2, ← hi2]; exact List.getElem_mem _
          have huy_V : uy ∈ T.vertsOfFaces F_out := by
            rcases Sym2.eq_iff.mp hj with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact (T.mem_vertsOfFaces_iff F_out uy).mpr ⟨t, ht_in_out, j + 2, h2⟩
            · exact (T.mem_vertsOfFaces_iff F_out uy).mpr ⟨t, ht_in_out, j + 1, h1⟩
          exact ⟨uy, huy_V, huy_not_out, rfl⟩
    have hv_inf_none : ιV v_inf = none := (hv_inf_iff v_inf).mpr rfl
    have hv_inf_not_Bin : v_inf ∉ B_in := fun h => by
      obtain ⟨u, _, _, hu⟩ := hBin_inside_out v_inf h
      rw [hv_inf_none] at hu; cases hu
    -- Define `W_out` = connected component of `v_inf` in `T_sph.G \ B_in`, and `B_filled = univ \ W_out`!
    let W_out : Finset T_sph.V :=
      Finset.univ.filter fun v =>
        ∃ hv : v ∉ B_in,
          (T_sph.G.induce {w : T_sph.V | w ∉ B_in}).Reachable ⟨v_inf, hv_inf_not_Bin⟩ ⟨v, hv⟩
    let B_filled : Finset T_sph.V := Finset.univ \ W_out
    have hv_inf_Wout : v_inf ∈ W_out :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_inf_not_Bin, SimpleGraph.Reachable.refl _⟩
    have hBin_sub_Bfilled : B_in ⊆ B_filled := fun v hv =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hW => (Finset.mem_filter.mp hW).2.1 hv⟩
    -- (2a) Show `γ_out ⊆ W_out` by walking strictly rightward from `γ_out[0]` to `cyc_sph`!
    have hγout_sub_Wout : ∀ v : T_sph.V, ∀ u ∈ γ_out, ιV v = some u → v ∈ W_out := by
      -- First prove `γ_out[0]` lifts into `W_out` by strictly increasing `.re` walk!
      have hstart_Wout : ∃ v0 : T_sph.V, ιV v0 = some (γ_out[0]'(by have := hγout.1; omega)) ∧ v0 ∈ W_out := by
        obtain ⟨v0, hv0⟩ := (hV_in_iff _).mp (hVout_sub_sph (hγout_in_Vout _ (List.getElem_mem _)))
        refine ⟨v0, hv0, ?_⟩
        -- Strong induction on the number of vertices in `V_sph_in` with strictly larger `.re`!
        set xmax : ℝ := (T.pos (γ_out[0]'(by have := hγout.1; omega))).re
        have hstep_to_Wout : ∀ (N : ℕ) (v : T_sph.V) (u : T.V),
            ιV v = some u → xmax ≤ (T.pos u).re → v ∉ B_in →
            (V_sph_in.filter fun w => (T.pos u).re < (T.pos w).re).card = N →
            v ∈ W_out := by
          intro N
          induction N using Nat.strong_induction_on with
          | ind N ih =>
            intro v u hv hre hv_notB hcard
            by_cases hcyc_u : u ∈ cyc_sph
            · have hadj : T_sph.G.Adj v_inf v := ((hadj_inf v u hv).mpr hcyc_u).symm
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_notB,
                SimpleGraph.Adj.reachable (show (T_sph.G.induce _).Adj ⟨v_inf, hv_inf_not_Bin⟩ ⟨v, hv_notB⟩ from hadj)⟩
            · -- Since `u ∈ V_sph_in \ cyc_sph`, pick a face `t₀ ∈ F_sph_in` containing `u`, get a
              -- `T.G`-neighbor `u'` with `(T.pos u).re < (T.pos u').re`; its edge lies in `E_sph_in`!
              have hu_V : u ∈ V_sph_in := (hV_in_iff u).mpr ⟨v, hv⟩
              obtain ⟨t₀, ht₀_in, j₀, hj₀⟩ := (T.mem_vertsOfFaces_iff F_sph_in u).mp hu_V
              obtain ⟨u', hadj_u', hre_u'⟩ := exists_neighbor_gt_re_of_tri T t₀ j₀
              rw [hj₀] at hadj_u' hre_u'
              -- The face `t₁` of edge `(u, u')` lies in `F_sph_in` (else `u ∈ cyc_sph` by `exists_boundary_edge_at_shared_vertex`!)
              set p₁ := (T.edge_two_faces hadj_u').choose
              have hp₁_spec := (T.edge_two_faces hadj_u').choose_spec.1
              have ht₁_in : p₁.1 ∈ F_sph_in := by
                by_contra hout
                obtain ⟨ta, ja, hta_in, hta_v, hta_out⟩ :=
                  T.exists_boundary_edge_at_shared_vertex F_sph_in ht₀_in hout hj₀ hp₁_spec.1
                obtain ⟨i, hi1, hi2⟩ := ((T.exact_boundary_interiorFaces hcyc_sph hccw_sph).2 ta hta_in ja).mp hta_out
                apply hcyc_u
                rcases hta_v with h1 | h2
                · rw [← h1, ← hi1]; exact List.getElem_mem _
                · rw [← h2, ← hi2]; exact List.getElem_mem _
              have hu'_V : u' ∈ V_sph_in :=
                (T.mem_vertsOfFaces_iff F_sph_in u').mpr ⟨p₁.1, ht₁_in, p₁.2 + 2, hp₁_spec.2⟩
              obtain ⟨v', hv'⟩ := (hV_in_iff u').mp hu'_V
              have hv'_notB : v' ∉ B_in := fun hB => by
                obtain ⟨u'', hu''_V, _, hu''_eq⟩ := hBin_inside_out v' hB
                have : u'' = u' := Option.some.inj (hu''_eq.symm.trans hv')
                subst this
                have hle := re_le_lexMax_of_mem_vertsOfFaces T hγout hccw_out hu''_V
                linarith
              have hcard_lt : (V_sph_in.filter fun w => (T.pos u').re < (T.pos w).re).card < N := by
                rw [← hcard]
                refine Finset.card_lt_card ⟨fun w hw => ?_, ?_⟩
                · simp only [Finset.mem_filter] at hw ⊢
                  exact ⟨hw.1, lt_trans hre_u' hw.2⟩
                · intro hsub
                  have hu'_mem : u' ∈ V_sph_in.filter fun w => (T.pos u).re < (T.pos w).re :=
                    Finset.mem_filter.mpr ⟨hu'_V, hre_u'⟩
                  exact lt_irrefl _ (Finset.mem_filter.mp (hsub hu'_mem)).2
              have hv'_W := ih _ hcard_lt v' u' hv' (le_of_lt (lt_of_le_of_lt hre hre_u')) hv'_notB rfl
              have hedge_sph : s(u, u') ∈ T.edgesOfFaces F_sph_in :=
                (T.mem_edgesOfFaces_iff F_sph_in _).mpr ⟨p₁.1, ht₁_in, p₁.2, by rw [hp₁_spec.1, hp₁_spec.2]⟩
              have hadj_vv' : T_sph.G.Adj v' v := ((hadj_sph v v' u u' hv hv').mpr hedge_sph).symm
              obtain ⟨hv'_nB, hreach'⟩ := (Finset.mem_filter.mp hv'_W).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_notB,
                hreach'.trans (SimpleGraph.Adj.reachable (show (T_sph.G.induce _).Adj ⟨v', hv'_nB⟩ ⟨v, hv_notB⟩ from hadj_vv'))⟩
        have hv0_notB : v0 ∉ B_in := fun hB => by
          obtain ⟨u, _, hu_not, hu_eq⟩ := hBin_inside_out v0 hB
          have : u = γ_out[0]'(by have := hγout.1; omega) := Option.some.inj (hu_eq.symm.trans hv0)
          exact hu_not (this ▸ List.getElem_mem _)
        exact hstep_to_Wout _ v0 _ hv0 (le_refl _) hv0_notB rfl
      -- Now walk along `γ_out` from `γ_out[0]` (disjoint from `B_in`!) to reach every vertex of `γ_out`!
      obtain ⟨v0, hv0, hv0_W⟩ := hstart_Wout
      intro v u hu hv
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hu
      suffices ∀ (k : ℕ) (hk : k < γ_out.length) (w : T_sph.V), ιV w = some (γ_out[k]'hk) → w ∈ W_out by
        exact this idx hidx v hv
      intro k
      induction k with
      | zero =>
        intro hk w hw
        have heq : w = v0 := hinj w v0 _ hw hv0
        exact heq ▸ hv0_W
      | succ k ih =>
        intro hk w hw
        have hk' : k < γ_out.length := by omega
        obtain ⟨w_prev, hw_prev⟩ := (hV_in_iff _).mp (hVout_sub_sph (hγout_in_Vout _ (List.getElem_mem hk')))
        have hprev_W := ih hk' w_prev hw_prev
        have hw_notB : w ∉ B_in := fun hB => by
          obtain ⟨u', _, hu'_not, hu'_eq⟩ := hBin_inside_out w hB
          have : u' = γ_out[k + 1]'hk := Option.some.inj (hu'_eq.symm.trans hw)
          exact hu'_not (this ▸ List.getElem_mem hk)
        have hadj_T : s(γ_out[k]'hk', γ_out[k + 1]'hk) ∈ T.edgesOfFaces F_sph_in := by
          have h1 := (hbd_out.1 ⟨k, hk'⟩).1
          have hmod : (k + 1) % γ_out.length = k + 1 := Nat.mod_eq_of_lt hk
          have hspec1 : T.triVerts (T.edge_two_faces (hγout.2.2 ⟨k, hk'⟩)).choose.1
              ((T.edge_two_faces (hγout.2.2 ⟨k, hk'⟩)).choose.2 + 1) = γ_out[k]'hk' :=
            (T.edge_two_faces (hγout.2.2 ⟨k, hk'⟩)).choose_spec.1.1
          have hspec2 : T.triVerts (T.edge_two_faces (hγout.2.2 ⟨k, hk'⟩)).choose.1
              ((T.edge_two_faces (hγout.2.2 ⟨k, hk'⟩)).choose.2 + 2) = γ_out[k + 1]'hk := by
            have h2 := (T.edge_two_faces (hγout.2.2 ⟨k, hk'⟩)).choose_spec.1.2
            simpa only [hmod] using h2
          exact (T.mem_edgesOfFaces_iff F_sph_in _).mpr
            ⟨(T.edge_two_faces (hγout.2.2 ⟨k, hk'⟩)).choose.1, hFout_sub_sph h1,
              (T.edge_two_faces (hγout.2.2 ⟨k, hk'⟩)).choose.2, by rw [hspec1, hspec2]⟩
        have hadj_w : T_sph.G.Adj w_prev w := (hadj_sph w_prev w _ _ hw_prev hw).mpr hadj_T
        obtain ⟨hprev_nB, hreach⟩ := (Finset.mem_filter.mp hprev_W).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_notB,
          hreach.trans (SimpleGraph.Adj.reachable (show (T_sph.G.induce _).Adj ⟨w_prev, hprev_nB⟩ ⟨w, hw_notB⟩ from hadj_w))⟩
    -- (2b) Show `B_filled` is connected in `T_sph.G`!
    have hBfilled_conn : ∀ a (ha : a ∈ B_filled) b (hb : b ∈ B_filled),
        (T_sph.G.induce (B_filled : Set T_sph.V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      -- First show every `a ∈ B_filled` reaches `v0_in` inside `B_filled`!
      have hto_v0 : ∀ a (ha : a ∈ B_filled),
          (T_sph.G.induce (B_filled : Set T_sph.V)).Reachable ⟨a, ha⟩ ⟨v0_in, hBin_sub_Bfilled hv0_Bin⟩ := by
        intro a ha
        -- Walk from `a` to `v_inf` in `T_sph.G`; by induction on walk length, it must hit `B_in` before `W_out`!
        have hstep : ∀ (x y : T_sph.V) (p : T_sph.G.Walk x y)
            (hx : x ∈ B_filled) (_hy : y ∈ W_out),
            ∃ (z : T_sph.V) (hz : z ∈ B_in),
              (T_sph.G.induce (B_filled : Set T_sph.V)).Reachable ⟨x, hx⟩ ⟨z, hBin_sub_Bfilled hz⟩ := by
          intro x y p
          induction p with
          | nil => intro hx hy; exact absurd hy (Finset.mem_sdiff.mp hx).2
          | @cons x y z hxy _ ih =>
            intro hx hz
            by_cases hxB : x ∈ B_in
            · exact ⟨x, hxB, SimpleGraph.Reachable.refl _⟩
            · have hy_notW : y ∉ W_out := fun hyW => by
                obtain ⟨hy_nB, hreach⟩ := (Finset.mem_filter.mp hyW).2
                have hxW : x ∈ W_out := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB,
                  hreach.trans (SimpleGraph.Adj.reachable (show (T_sph.G.induce _).Adj ⟨y, hy_nB⟩ ⟨x, hxB⟩ from hxy.symm))⟩
                exact (Finset.mem_sdiff.mp hx).2 hxW
              have hy_Bf : y ∈ B_filled := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy_notW⟩
              obtain ⟨w, hwB, hw_reach⟩ := ih hy_Bf hz
              exact ⟨w, hwB, (SimpleGraph.Adj.reachable (show (T_sph.G.induce _).Adj ⟨x, hx⟩ ⟨y, hy_Bf⟩ from hxy)).trans hw_reach⟩
        obtain ⟨p⟩ := T_sph.connectedG.preconnected a v_inf
        obtain ⟨z, hzB, haz⟩ := hstep a v_inf p ha hv_inf_Wout
        -- Inside `B_in ⊆ B_filled`, `z` reaches `v0_in`!
        obtain ⟨hzb, hrz⟩ := (Finset.mem_filter.mp hzB).2
        have hlift_Bin : ∀ (x y : {w : T_sph.V | ω_sph w = true}),
            (T_sph.G.induce {w : T_sph.V | ω_sph w = true}).Walk x y →
            ∀ (hx : x.1 ∈ B_in),
            ∃ hy : y.1 ∈ B_in,
              (T_sph.G.induce (B_filled : Set T_sph.V)).Reachable
                ⟨x.1, hBin_sub_Bfilled hx⟩ ⟨y.1, hBin_sub_Bfilled hy⟩ := by
          intro x y q
          induction q with
          | nil => intro hx; exact ⟨hx, SimpleGraph.Reachable.refl _⟩
          | @cons x y z' hxy _ ih =>
            intro hx
            obtain ⟨_, hrx⟩ := (Finset.mem_filter.mp hx).2
            have hyB : y.1 ∈ B_in := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2,
              hrx.trans (SimpleGraph.Adj.reachable hxy)⟩
            obtain ⟨hz', hyz⟩ := ih hyB
            exact ⟨hz', (SimpleGraph.Adj.reachable (show (T_sph.G.induce _).Adj
              ⟨x.1, hBin_sub_Bfilled hx⟩ ⟨y.1, hBin_sub_Bfilled hyB⟩ from hxy)).trans hyz⟩
        obtain ⟨q⟩ := hrz
        obtain ⟨_, h0z⟩ := hlift_Bin ⟨v0_in, hv0_black⟩ ⟨z, hzb⟩ q hv0_Bin
        exact haz.trans h0z.symm
      intro a ha b hb
      exact (hto_v0 a ha).trans (hto_v0 b hb).symm
    -- (2c) Define `L = T_sph.occupiedDualEdges (fun v => decide (v ∈ B_filled))` and prove:
    -- `L ⊆ T_sph.occupiedDualEdges ω_sph` AND `T_sph.IsSimpleDualCircuit L`!
    let χ_fill : T_sph.V → Bool := fun v => decide (v ∈ B_filled)
    let L : Finset (Sym2 T_sph.F) := T_sph.occupiedDualEdges χ_fill
    have hL_occ : L ⊆ T_sph.occupiedDualEdges ω_sph := by
      intro e he
      simp only [L, FiniteSphericalTriangulation.occupiedDualEdges, Finset.mem_filter] at he ⊢
      refine ⟨he.1, ?_⟩
      obtain ⟨d, rfl, hne⟩ := he.2
      refine ⟨d, rfl, ?_⟩
      set u := T_sph.verts d.1 (d.2 + 1)
      set v := T_sph.verts d.1 (d.2 + 2)
      have hadj_uv : T_sph.G.Adj u v := T_sph.verts_adj d.1 (d.2 + 1) (d.2 + 2) (fin3_add1_ne_add2 d.2)
      have hcut : ∀ a b : T_sph.V, T_sph.G.Adj a b → a ∈ B_filled → b ∈ W_out →
          ω_sph a = true ∧ ω_sph b = false := by
        intro a b hab haF hbW
        have haB : a ∈ B_in := by
          by_contra ha_nB
          obtain ⟨hb_nB, hrb⟩ := (Finset.mem_filter.mp hbW).2
          have haW : a ∈ W_out := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_nB,
            hrb.trans (SimpleGraph.Adj.reachable (show (T_sph.G.induce _).Adj ⟨b, hb_nB⟩ ⟨a, ha_nB⟩ from hab.symm))⟩
          exact (Finset.mem_sdiff.mp haF).2 haW
        have hab_black : ω_sph a = true := (Finset.mem_filter.mp haB).2.1
        have hb_white : ω_sph b = false := by
          cases hb_c : ω_sph b
          · rfl
          · exfalso
            obtain ⟨ha_b, hra⟩ := (Finset.mem_filter.mp haB).2
            have hbB : b ∈ B_in := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_c,
              hra.trans (SimpleGraph.Adj.reachable (show (T_sph.G.induce _).Adj ⟨a, ha_b⟩ ⟨b, hb_c⟩ from hab))⟩
            exact (Finset.mem_filter.mp hbW).2.1 hbB
        exact ⟨hab_black, hb_white⟩
      by_cases hu : u ∈ B_filled
      · have hv_nF : v ∉ B_filled := fun hv => hne (by simp [χ_fill, hu, hv])
        have hvW : v ∈ W_out := by by_contra h; exact hv_nF (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
        have hcol := hcut u v hadj_uv hu hvW
        rw [hcol.1, hcol.2]; decide
      · have hv : v ∈ B_filled := by by_contra hv; exact hne (by simp [χ_fill, hu, hv])
        have huW : u ∈ W_out := by by_contra h; exact hu (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
        have hcol := hcut v u hadj_uv.symm hv huW
        rw [hcol.1, hcol.2]; decide
    have hL_circ : T_sph.IsSimpleDualCircuit L := by
      have hL_even := occupiedDualEdges_mem_evenDualSubgraphs T_sph χ_fill
      have hL_sub : L ⊆ T_sph.dualGraph.edgeFinset := (Finset.mem_filter.mp hL_even).2.1
      have hL_deg : ∀ t : T_sph.F,
          let deg := (Finset.univ.filter (fun j : Fin 3 => T_sph.dualEdgeOfSpoke (t, j) ∈ L)).card
          deg = 0 ∨ deg = 2 := by
        intro t
        have hev : Even (Finset.univ.filter (fun j : Fin 3 => T_sph.dualEdgeOfSpoke (t, j) ∈ L)).card :=
          (Finset.mem_filter.mp hL_even).2.2 t
        have hle : (Finset.univ.filter (fun j : Fin 3 => T_sph.dualEdgeOfSpoke (t, j) ∈ L)).card ≤ 3 :=
          le_trans (Finset.card_filter_le _ _) (by simp)
        rcases hev with ⟨r, hr⟩; omega
      have hL_ne : L.Nonempty := by
        have hex_edge : ∃ a b : T_sph.V, T_sph.G.Adj a b ∧ χ_fill a ≠ χ_fill b := by
          obtain ⟨p⟩ := T_sph.connectedG.preconnected v0_in v_inf
          suffices ∀ (x y : T_sph.V) (q : T_sph.G.Walk x y), χ_fill x ≠ χ_fill y →
              ∃ a b : T_sph.V, T_sph.G.Adj a b ∧ χ_fill a ≠ χ_fill b by
            have hv0_f : v0_in ∈ B_filled := hBin_sub_Bfilled hv0_Bin
            have hvinf_nf : v_inf ∉ B_filled := fun h => (Finset.mem_sdiff.mp h).2 hv_inf_Wout
            exact this v0_in v_inf p (by simp [χ_fill, hv0_f, hvinf_nf])
          intro x y q
          induction q with
          | nil => intro h; exact absurd rfl h
          | @cons x y z hxy _ ih =>
            intro hxz
            by_cases hne : χ_fill x = χ_fill y
            · exact ih (hne ▸ hxz)
            · exact ⟨x, y, hxy, hne⟩
        rcases hex_edge with ⟨a, b, hab, hne⟩
        obtain ⟨t, j, h1, h2⟩ := T_sph.edge_covered hab
        refine ⟨T_sph.dualEdgeOfSpoke (t, j), Finset.mem_filter.mpr ⟨?_, ⟨(t, j), rfl, by rwa [h1, h2]⟩⟩⟩
        rw [SimpleGraph.mem_edgeFinset, FiniteSphericalTriangulation.dualEdgeOfSpoke, SimpleGraph.mem_edgeSet]
        exact ⟨j, rfl⟩
      -- Connectedness of `L` via `even_subgraph_fiber_card`!!
      refine ⟨hL_sub, hL_ne, hL_deg, ?_⟩
      intro t₁ t₂ ht₁ ht₂
      let gL : SimpleGraph T_sph.F := SimpleGraph.fromEdgeSet (L : Set (Sym2 T_sph.F))
      let L₁ : Finset (Sym2 T_sph.F) :=
        L.filter fun e => ∃ t : T_sph.F, t ∈ e ∧ gL.Reachable t₁ t
      have hL₁_sub_L : L₁ ⊆ L := Finset.filter_subset _ _
      have hL₁_ne : L₁.Nonempty := by
        rcases ht₁ with ⟨j₁, hj₁⟩
        exact ⟨T_sph.dualEdgeOfSpoke (t₁, j₁), Finset.mem_filter.mpr
          ⟨hj₁, t₁, Sym2.mem_mk_left _ _, SimpleGraph.Reachable.refl _⟩⟩
      have hL₁_even : L₁ ∈ T_sph.evenDualSubgraphs := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hL₁_sub_L.trans hL_sub),
          hL₁_sub_L.trans hL_sub, fun t => ?_⟩
        by_cases hr : gL.Reachable t₁ t
        · have heq : Finset.univ.filter (fun j : Fin 3 => T_sph.dualEdgeOfSpoke (t, j) ∈ L₁) =
              Finset.univ.filter (fun j : Fin 3 => T_sph.dualEdgeOfSpoke (t, j) ∈ L) := by
            ext j; simp only [L₁, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.1, fun h => ⟨h, t, Sym2.mem_mk_left _ _, hr⟩⟩
          rw [heq]; exact (Finset.mem_filter.mp hL_even).2.2 t
        · have hempty : Finset.univ.filter (fun j : Fin 3 => T_sph.dualEdgeOfSpoke (t, j) ∈ L₁) = ∅ := by
            ext j; simp only [L₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rintro ⟨hjL, s, hs_mem, hrs⟩
            apply hr
            rcases Sym2.mem_iff.mp hs_mem with rfl | rfl
            · exact hrs
            · have hadj_gL : gL.Adj (T_sph.oppSpoke (t, j)).1 t := by
                refine ⟨?_, T_sph.oppSpoke_ne_face (t, j)⟩
                show s((T_sph.oppSpoke (t, j)).1, t) ∈ (L : Set (Sym2 T_sph.F))
                rw [Sym2.eq_swap]; exact hjL
              exact hrs.trans hadj_gL.reachable
          rw [hempty]; simp
      -- By `even_subgraph_fiber_card`, `∃ χ₁, T_sph.occupiedDualEdges χ₁ = L₁`!
      have hfib := even_subgraph_fiber_card T_sph L₁ hL₁_even
      obtain ⟨χ₁, hχ₁⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter fun ω => T_sph.occupiedDualEdges ω = L₁).card by omega)
      have hχ₁_eq : T_sph.occupiedDualEdges χ₁ = L₁ := (Finset.mem_filter.mp hχ₁).2
      -- Since `L₁ ⊆ L`, `χ₁` is constant on connected `B_filled` and constant on connected `W_out`!
      have hχ₁_edge_eq : ∀ a b : T_sph.V, T_sph.G.Adj a b → χ_fill a = χ_fill b → χ₁ a = χ₁ b := by
        intro a b hab hsame
        by_contra hne
        obtain ⟨t, j, h1, h2⟩ := T_sph.edge_covered hab
        have hmem_L₁ : T_sph.dualEdgeOfSpoke (t, j) ∈ L₁ := by
          rw [← hχ₁_eq]
          refine Finset.mem_filter.mpr ⟨?_, (t, j), rfl, by rwa [h1, h2]⟩
          rw [SimpleGraph.mem_edgeFinset, FiniteSphericalTriangulation.dualEdgeOfSpoke, SimpleGraph.mem_edgeSet]
          exact ⟨j, rfl⟩
        have hmem_L := hL₁_sub_L hmem_L₁
        obtain ⟨d, hd_eq, hd_ne⟩ := (Finset.mem_filter.mp hmem_L).2
        have hprim_eq : T_sph.primalEdgeOfSpoke d = s(a, b) := by
          have hd_cases := dualEdgeOfSpoke_eq_iff T_sph d (t, j) |>.mp hd_eq
          rcases hd_cases with rfl | rfl
          · simp [FiniteSphericalTriangulation.primalEdgeOfSpoke, h1, h2]
          · simp [FiniteSphericalTriangulation.primalEdgeOfSpoke, T_sph.oppSpoke_verts_1,
              T_sph.oppSpoke_verts_2, h1, h2, Sym2.eq_swap]
        rcases Sym2.eq_iff.mp hprim_eq with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
        · rw [ha', hb'] at hd_ne; exact hd_ne hsame
        · rw [ha', hb'] at hd_ne; exact hd_ne hsame.symm
      have hχ₁_const_Bf : ∀ v ∈ B_filled, χ₁ v = χ₁ v0_in := by
        intro v hv
        obtain ⟨p⟩ := hBfilled_conn v hv v0_in (hBin_sub_Bfilled hv0_Bin)
        suffices ∀ (a b : {w : T_sph.V | w ∈ B_filled}),
            (T_sph.G.induce (B_filled : Set T_sph.V)).Walk a b → χ₁ a.1 = χ₁ b.1 from
          this ⟨v, hv⟩ ⟨v0_in, hBin_sub_Bfilled hv0_Bin⟩ p
        intro a b q
        induction q with
        | nil => rfl
        | @cons x y z hxy _ ih =>
          exact (hχ₁_edge_eq x.1 y.1 hxy (by simp [χ_fill, x.2, y.2])).trans ih
      have hχ₁_const_W : ∀ v ∈ W_out, χ₁ v = χ₁ v_inf := by
        intro v hv
        obtain ⟨hv_nB, hreach⟩ := (Finset.mem_filter.mp hv).2
        obtain ⟨p⟩ := hreach
        suffices ∀ (x y : {w : T_sph.V | w ∉ B_in})
            (q : (T_sph.G.induce {w : T_sph.V | w ∉ B_in}).Walk x y),
            x.1 ∈ W_out → χ₁ y.1 = χ₁ x.1 by
          exact this ⟨v_inf, hv_inf_not_Bin⟩ ⟨v, hv_nB⟩ p hv_inf_Wout
        intro x y q
        induction q with
        | nil => intro _; rfl
        | @cons x y z hxy _ ih =>
          intro hxW
          obtain ⟨hx_nB, hrx⟩ := (Finset.mem_filter.mp hxW).2
          have hyW : y.1 ∈ W_out := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2,
            hrx.trans (SimpleGraph.Adj.reachable hxy)⟩
          have hx_nF : x.1 ∉ B_filled := fun h => (Finset.mem_sdiff.mp h).2 hxW
          have hy_nF : y.1 ∉ B_filled := fun h => (Finset.mem_sdiff.mp h).2 hyW
          exact (ih hyW).trans (hχ₁_edge_eq x.1 y.1 hxy (by simp [χ_fill, hx_nF, hy_nF])).symm
      -- Since `L₁.Nonempty`, `χ₁ v0_in ≠ χ₁ v_inf`, forcing `L₁ = L`!
      have hχ₁_opp : χ₁ v0_in ≠ χ₁ v_inf := by
        intro hsame
        rcases hL₁_ne with ⟨e, he⟩
        rw [← hχ₁_eq] at he
        obtain ⟨d, _, hne⟩ := (Finset.mem_filter.mp he).2
        have hall : ∀ v : T_sph.V, χ₁ v = χ₁ v0_in := fun v => by
          by_cases hv : v ∈ B_filled
          · exact hχ₁_const_Bf v hv
          · have hvW : v ∈ W_out := by by_contra h; exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
            exact (hχ₁_const_W v hvW).trans hsame.symm
        exact hne ((hall _).trans (hall _).symm)
      have hL₁_eq_L : L₁ = L := by
        apply Finset.Subset.antisymm hL₁_sub_L
        intro e he
        rw [← hχ₁_eq]
        simp only [L, FiniteSphericalTriangulation.occupiedDualEdges, Finset.mem_filter] at he ⊢
        refine ⟨he.1, ?_⟩
        obtain ⟨d, rfl, hne⟩ := he.2
        refine ⟨d, rfl, ?_⟩
        by_cases h1 : T_sph.verts d.1 (d.2 + 1) ∈ B_filled
        · have h2 : T_sph.verts d.1 (d.2 + 2) ∉ B_filled := fun h2 => hne (by simp [χ_fill, h1, h2])
          have h2W : T_sph.verts d.1 (d.2 + 2) ∈ W_out := by
            by_contra h; exact h2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
          rw [hχ₁_const_Bf _ h1, hχ₁_const_W _ h2W]; exact hχ₁_opp
        · have h2 : T_sph.verts d.1 (d.2 + 2) ∈ B_filled := by
            by_contra h2; exact hne (by simp [χ_fill, h1, h2])
          have h1W : T_sph.verts d.1 (d.2 + 1) ∈ W_out := by
            by_contra h; exact h1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
          rw [hχ₁_const_W _ h1W, hχ₁_const_Bf _ h2]; exact hχ₁_opp.symm
      rcases ht₂ with ⟨j₂, hj₂⟩
      rw [← hL₁_eq_L] at hj₂
      obtain ⟨_, s, hs_mem, hrs⟩ := Finset.mem_filter.mp hj₂
      rcases Sym2.mem_iff.mp hs_mem with rfl | rfl
      · exact hrs
      · have hadj_gL : gL.Adj (T_sph.oppSpoke (t₂, j₂)).1 t₂ := by
          refine ⟨?_, T_sph.oppSpoke_ne_face (t₂, j₂)⟩
          show s((T_sph.oppSpoke (t₂, j₂)).1, t₂) ∈ (L : Set (Sym2 T_sph.F))
          rw [Sym2.eq_swap]; exact hL₁_sub_L hj₂
        exact hrs.trans hadj_gL.reachable
    -- (2d) Show `W_out` never enters `T.vertsOfFaces F_in`, so every face of `F_in` has all 3 vertices in `B_filled`!
    have hWout_outside_in : ∀ v ∈ W_out, ∀ u : T.V, ιV v = some u → u ∉ T.vertsOfFaces F_in := by
      intro v hv
      obtain ⟨hv_nB, hreach⟩ := (Finset.mem_filter.mp hv).2
      obtain ⟨p⟩ := hreach
      suffices ∀ (a b : {w : T_sph.V | w ∉ B_in}),
          (T_sph.G.induce {w : T_sph.V | w ∉ B_in}).Walk a b →
          (∀ u : T.V, ιV a.1 = some u → u ∉ T.vertsOfFaces F_in) →
          (∀ u : T.V, ιV b.1 = some u → u ∉ T.vertsOfFaces F_in) by
        exact this ⟨v_inf, hv_inf_not_Bin⟩ ⟨v, hv_nB⟩ p (fun u hu => by
          rw [hv_inf_none] at hu; cases hu)
      intro a b p
      induction p with
      | nil => exact id
      | @cons x y z hstep _ ih =>
        intro hx_out
        apply ih
        intro uy hy_eq hy_in
        -- `x.1` is adjacent to `y.1`, and `uy ∉ γ_in` (since `y.1 ∉ B_in`)!
        have huy_not_in : uy ∉ γ_in := fun hmem => y.2 (hγin_sub_Bin y.1 uy hmem hy_eq)
        cases hx_opt : ιV x.1 with
        | none =>
          have hx_inf : x.1 = v_inf := (hv_inf_iff x.1).mp hx_opt
          have hcyc_uy : uy ∈ cyc_sph := (hadj_inf y.1 uy hy_eq).mp (hx_inf ▸ hstep.symm)
          have hnorm_sph := (hcyc_sph_ann uy hcyc_uy).1; simp only [sub_zero] at hnorm_sph
          obtain ⟨t, ht, j, rfl⟩ := (T.mem_vertsOfFaces_iff F_in uy).mp hy_in
          have hbox := hFout_box t (hFin_sub_Fout ht) j
          have hnorm_in : ‖T.pos (T.triVerts t j)‖ ≤ 13 * m :=
            le_trans (Complex.norm_le_abs_re_add_abs_im _) (by linarith)
          linarith
        | some ux =>
          have hux_out : ux ∉ T.vertsOfFaces F_in := hx_out ux hx_opt
          have hedge_in : s(ux, uy) ∈ T.edgesOfFaces F_sph_in := (hadj_sph x.1 y.1 ux uy hx_opt hy_eq).mp hstep
          obtain ⟨t, _, j, hj⟩ := (T.mem_edgesOfFaces_iff F_sph_in _).mp hedge_in
          have ht_not_in : t ∉ F_in := fun ht => by
            apply hux_out
            rcases Sym2.eq_iff.mp hj with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact (T.mem_vertsOfFaces_iff F_in ux).mpr ⟨t, ht, j + 1, h1⟩
            · exact (T.mem_vertsOfFaces_iff F_in ux).mpr ⟨t, ht, j + 2, h2⟩
          obtain ⟨ty, hty_in, jy, hjy⟩ := (T.mem_vertsOfFaces_iff F_in uy).mp hy_in
          have ht_uy : ∃ k : Fin 3, T.triVerts t k = uy := by
            rcases Sym2.eq_iff.mp hj with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact ⟨j + 2, h2⟩
            · exact ⟨j + 1, h1⟩
          obtain ⟨k, hk⟩ := ht_uy
          obtain ⟨ta, ja, hta_in, hta_v, hta_out⟩ :=
            T.exists_boundary_edge_at_shared_vertex F_in hty_in ht_not_in hjy hk
          obtain ⟨i, hi1, hi2⟩ := (hbd_in.2 ta hta_in ja).mp hta_out
          apply huy_not_in
          rcases hta_v with h1 | h2
          · rw [← h1, ← hi1]; exact List.getElem_mem _
          · rw [← h2, ← hi2]; exact List.getElem_mem _
    -- Pick base face `t0_in ∈ F_in` (`(hbd_in.1 0).1`), lift it to `u0_sph ∈ P.Fpl`, and form `lam = (L, C)`!
    let t0_in : T.F := (T.edge_two_faces (hγin.2.2 ⟨0, by have := hγin.1; omega⟩)).choose.1
    have ht0_in : t0_in ∈ F_in := (hbd_in.1 ⟨0, by have := hγin.1; omega⟩).1
    obtain ⟨u0_sph, hu0_Fpl, hu0_verts⟩ := hfaces_in t0_in (hFout_sub_sph (hFin_sub_Fout ht0_in))
    -- Every face `t' ∈ P.Fpl` corresponding to `t ∈ F_in` has all 3 vertices in `B_filled`, hence `∉ V(L)`!
    have hFin_notL : ∀ (t : T.F) (t' : T_sph.F), t ∈ F_in →
        (∀ j : Fin 3, ιV (T_sph.verts t' j) = some (T.triVerts t j)) →
        (∀ j : Fin 3, T_sph.verts t' j ∈ B_filled) ∧ ¬ T_sph.vertexOnDualSet L t' := by
      intro t t' ht hverts
      have hBf : ∀ j : Fin 3, T_sph.verts t' j ∈ B_filled := fun j =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hW =>
          hWout_outside_in _ hW _ (hverts j) ((T.mem_vertsOfFaces_iff F_in _).mpr ⟨t, ht, j, rfl⟩)⟩
      refine ⟨hBf, ?_⟩
      rintro ⟨j, hjL⟩
      obtain ⟨d, hd_eq, hd_ne⟩ := (Finset.mem_filter.mp hjL).2
      have hprim_eq : T_sph.primalEdgeOfSpoke d = s(T_sph.verts t' (j + 1), T_sph.verts t' (j + 2)) := by
        rcases (dualEdgeOfSpoke_eq_iff T_sph d (t', j)).mp hd_eq with rfl | rfl
        · rfl
        · simp [FiniteSphericalTriangulation.primalEdgeOfSpoke, T_sph.oppSpoke_verts_1,
            T_sph.oppSpoke_verts_2, Sym2.eq_swap]
      rcases Sym2.eq_iff.mp hprim_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hd_ne (by rw [h1, h2]; simp [χ_fill, hBf (j + 1), hBf (j + 2)])
      · exact hd_ne (by rw [h1, h2]; simp [χ_fill, hBf (j + 1), hBf (j + 2)])
    have hu0_notL : ¬ T_sph.vertexOnDualSet L u0_sph := (hFin_notL t0_in u0_sph ht0_in hu0_verts).2
    let d0 : T_sph.F × Fin 3 := (u0_sph, 0)
    have hd0_notL : T_sph.dualEdgeOfSpoke d0 ∉ L := fun h => hu0_notL ⟨0, h⟩
    let C : Finset (T_sph.F × Fin 3) := Finset.univ.filter fun d' => T_sph.spokeInSameComp L d0 d'
    have hlam_mem : (L, C) ∈ T_sph.labelsOf ω_sph := by
      simp only [FiniteSphericalTriangulation.labelsOf, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨L, ⟨hL_circ, hL_occ⟩, d0, hd0_notL, rfl⟩
    let C_faces : Finset T_sph.F :=
      Finset.univ.filter fun t' : T_sph.F => ¬ T_sph.vertexOnDualSet L t' ∧ ∃ j : Fin 3, (t', j) ∈ C
    let bdrySpokes : Finset (T_sph.F × Fin 3) :=
      Finset.univ.filter fun d : T_sph.F × Fin 3 => d.1 ∉ C_faces ∧ (T_sph.oppSpoke d).1 ∈ C_faces
    -- Characterize `C_faces`:
    -- (i) Every `t' ∈ C_faces` has all 3 vertices in `B_filled`, lies in `P.Fpl`, AND its `T`-face lies in `F_out`!
    have hCfaces_in_Fout : ∀ t' ∈ C_faces,
        (∀ j : Fin 3, T_sph.verts t' j ∈ B_filled) ∧ t' ∈ P.Fpl ∧
        ∃ t ∈ F_out, ∀ j : Fin 3, ιV (T_sph.verts t' j) = some (T.triVerts t j) := by
      -- Walk in `T_sph.dualGraph \ V(L)` from `u0_sph` to `t'`!
      have hreach_C : ∀ t' ∈ C_faces,
          ∃ ht' : ¬ T_sph.vertexOnDualSet L t',
            (T_sph.dualGraph.induce {v : T_sph.F | ¬ T_sph.vertexOnDualSet L v}).Reachable ⟨u0_sph, hu0_notL⟩ ⟨t', ht'⟩ := by
        intro t' ht'
        obtain ⟨ht'_notL, j, hjC⟩ := (Finset.mem_filter.mp ht').2
        refine ⟨ht'_notL, ?_⟩
        obtain ⟨_, _, hsame | ⟨w₁, w₂, hw₁, hw₂, h1e, h2e, hr⟩⟩ := (Finset.mem_filter.mp hjC).2
        · rcases (dualEdgeOfSpoke_eq_iff T_sph (t', j) d0).mp hsame.symm with h | h
          · have : t' = u0_sph := congrArg Prod.fst h
            subst this; exact SimpleGraph.Reachable.refl _
          · have hadj : T_sph.dualGraph.Adj u0_sph t' := ⟨0, (congrArg Prod.fst h).symm⟩
            exact SimpleGraph.Adj.reachable (show (T_sph.dualGraph.induce _).Adj ⟨u0_sph, hu0_notL⟩ ⟨t', ht'_notL⟩ from hadj)
        · have h1r : (T_sph.dualGraph.induce {v : T_sph.F | ¬ T_sph.vertexOnDualSet L v}).Reachable ⟨u0_sph, hu0_notL⟩ ⟨w₁, hw₁⟩ := by
            rcases h1e with rfl | rfl
            · exact SimpleGraph.Reachable.refl _
            · exact SimpleGraph.Adj.reachable (show (T_sph.dualGraph.induce _).Adj ⟨u0_sph, hu0_notL⟩ ⟨(T_sph.oppSpoke d0).1, hw₁⟩ from ⟨0, rfl⟩)
          have h2r : (T_sph.dualGraph.induce {v : T_sph.F | ¬ T_sph.vertexOnDualSet L v}).Reachable ⟨w₂, hw₂⟩ ⟨t', ht'_notL⟩ := by
            rcases h2e with rfl | rfl
            · exact SimpleGraph.Reachable.refl _
            · exact SimpleGraph.Adj.reachable (show (T_sph.dualGraph.induce _).Adj ⟨(T_sph.oppSpoke (t', j)).1, hw₂⟩ ⟨t', ht'_notL⟩ from
                ⟨(T_sph.oppSpoke (t', j)).2, congrArg Prod.fst (T_sph.oppSpoke_invol (t', j))⟩)
          exact (h1r.trans hr).trans h2r
      intro t' ht'
      obtain ⟨ht'_notL, hreach⟩ := hreach_C t' ht'
      obtain ⟨p⟩ := hreach
      suffices ∀ (a b : {v : T_sph.F | ¬ T_sph.vertexOnDualSet L v}),
          (T_sph.dualGraph.induce {v : T_sph.F | ¬ T_sph.vertexOnDualSet L v}).Walk a b →
          ((∀ j : Fin 3, T_sph.verts a.1 j ∈ B_filled) ∧ a.1 ∈ P.Fpl ∧
            ∃ t ∈ F_out, ∀ j : Fin 3, ιV (T_sph.verts a.1 j) = some (T.triVerts t j)) →
          ((∀ j : Fin 3, T_sph.verts b.1 j ∈ B_filled) ∧ b.1 ∈ P.Fpl ∧
            ∃ t ∈ F_out, ∀ j : Fin 3, ιV (T_sph.verts b.1 j) = some (T.triVerts t j)) by
        exact this ⟨u0_sph, hu0_notL⟩ ⟨t', ht'_notL⟩ p
          ⟨(hFin_notL t0_in u0_sph ht0_in hu0_verts).1, hu0_Fpl, t0_in, hFin_sub_Fout ht0_in, hu0_verts⟩
      intro a b p
      induction p with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        intro ⟨hx_Bf, _, tx, htx_out, htx_verts⟩
        apply ih
        rcases hxy with ⟨jx, hjx⟩
        have hy_eq : y.1 = (T_sph.oppSpoke (x.1, jx)).1 := hjx.symm
        -- `y.1 = (T_sph.oppSpoke (x.1, jx)).1`, sharing vertex `T_sph.verts x.1 (jx + 2) ∈ B_filled`!
        have hy_v1 : T_sph.verts y.1 ((T_sph.oppSpoke (x.1, jx)).2 + 1) ∈ B_filled := by
          rw [hy_eq, T_sph.oppSpoke_verts_1]; exact hx_Bf (jx + 2)
        -- Since `y.1 ∉ V(L)`, ALL 3 vertices of `y.1` have the same `χ_fill` value -> all in `B_filled`!
        have hy_Bf : ∀ k : Fin 3, T_sph.verts y.1 k ∈ B_filled := by
          intro k
          by_contra hk_nF
          have hne_k : k ≠ (T_sph.oppSpoke (x.1, jx)).2 + 1 := fun h => hk_nF (h ▸ hy_v1)
          -- Find spoke `js` of `y.1` separating `k` and `(oppSpoke (x.1, jx)).2 + 1`!
          have hex_js : ∃ js : Fin 3, (js + 1 = k ∧ js + 2 = (T_sph.oppSpoke (x.1, jx)).2 + 1) ∨
              (js + 2 = k ∧ js + 1 = (T_sph.oppSpoke (x.1, jx)).2 + 1) := by
            generalize (T_sph.oppSpoke (x.1, jx)).2 + 1 = r at hne_k ⊢
            rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases r with rfl | rfl | rfl <;>
              first | exact absurd rfl hne_k | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
          obtain ⟨js, hjs⟩ := hex_js
          have hmem_L : T_sph.dualEdgeOfSpoke (y.1, js) ∈ L := by
            refine Finset.mem_filter.mpr ⟨?_, (y.1, js), rfl, ?_⟩
            · rw [SimpleGraph.mem_edgeFinset, FiniteSphericalTriangulation.dualEdgeOfSpoke, SimpleGraph.mem_edgeSet]
              exact ⟨js, rfl⟩
            · rcases hjs with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2]; simp [χ_fill, hk_nF, hy_v1]
              · rw [h1, h2]; simp [χ_fill, hk_nF, hy_v1]
          exact y.2 ⟨js, hmem_L⟩
        have hy_Fpl : y.1 ∈ P.Fpl := by
          by_contra hnotP
          obtain ⟨k, hk⟩ := hcone_inf y.1 hnotP
          exact (Finset.mem_sdiff.mp (hy_Bf k)).2 (hk ▸ hv_inf_Wout)
        obtain ⟨ty, _, hty_verts⟩ := hfaces_out y.1 hy_Fpl
        -- Show `ty = (T.oppFace (tx, jx)).1` and `ty ∈ F_out` (else the shared edge lies on `γ_out ⊆ W_out`!)
        have hty_eq : ty = (T.oppFace (tx, jx)).1 := by
          have hv1 : T.triVerts ty ((T_sph.oppSpoke (x.1, jx)).2 + 1) = T.triVerts tx (jx + 2) := by
            apply Option.some.inj
            rw [← hty_verts, ← htx_verts, hy_eq, T_sph.oppSpoke_verts_1]
          have hv2 : T.triVerts ty ((T_sph.oppSpoke (x.1, jx)).2 + 2) = T.triVerts tx (jx + 1) := by
            apply Option.some.inj
            rw [← hty_verts, ← htx_verts, hy_eq, T_sph.oppSpoke_verts_2]
          have huniq := (T.edge_two_faces (T.tri_adj tx (jx + 2) (jx + 1) (fin3_add2_ne_add1 jx))).choose_spec.2
            (ty, (T_sph.oppSpoke (x.1, jx)).2) ⟨hv1, hv2⟩
          exact congrArg Prod.fst huniq
        have hty_out : ty ∈ F_out := by
          by_contra hout
          rw [hty_eq] at hout
          obtain ⟨i, hi1, _⟩ := (hbd_out.2 tx htx_out jx).mp hout
          have hv_W : T_sph.verts x.1 (jx + 1) ∈ W_out :=
            hγout_sub_Wout _ (T.triVerts tx (jx + 1)) (hi1 ▸ List.getElem_mem _) (htx_verts (jx + 1))
          exact (Finset.mem_sdiff.mp (hx_Bf (jx + 1))).2 hv_W
        exact ⟨hy_Bf, hy_Fpl, ty, hty_out, hty_verts⟩
    -- (ii) Every `t ∈ F_in` lifts into `C_faces`!
    have hFin_sub_Cfaces' : ∀ t ∈ F_in, ∃ t' ∈ C_faces,
        ∀ j : Fin 3, ιV (T_sph.verts t' j) = some (T.triVerts t j) := by
      have hlift_walk : ∀ (a b : {f : T.F // f ∈ F_in}), (T.dualGraphOn F_in).Walk a b →
          (∃ ta' ∈ C_faces, ∀ j : Fin 3, ιV (T_sph.verts ta' j) = some (T.triVerts a.1 j)) →
          (∃ tb' ∈ C_faces, ∀ j : Fin 3, ιV (T_sph.verts tb' j) = some (T.triVerts b.1 j)) := by
        intro a b p
        induction p with
        | nil => exact id
        | @cons x y z hxy _ ih =>
          rintro ⟨tx', htx'C, htx'_v⟩
          apply ih
          obtain ⟨ty', hty'_Fpl, hty'_v⟩ := hfaces_in y.1 (hFout_sub_sph (hFin_sub_Fout y.2))
          have hty'_notL : ¬ T_sph.vertexOnDualSet L ty' := (hFin_notL y.1 ty' y.2 hty'_v).2
          have hadj_dual : T_sph.dualGraph.Adj tx' ty' := by
            rcases hxy.2 with ⟨jx, hjx⟩ | ⟨jy, hjy⟩
            · refine ⟨jx, ?_⟩
              have hv1 : T_sph.verts (T_sph.oppSpoke (tx', jx)).1 ((T_sph.oppSpoke (tx', jx)).2 + 1) =
                  T_sph.verts ty' ((T.oppFace (x.1, jx)).2 + 1) := by
                apply hinj _ _ (T.triVerts x.1 (jx + 2))
                · rw [T_sph.oppSpoke_verts_1]; exact htx'_v (jx + 2)
                · rw [hty'_v, ← hjx, T.oppFace_verts_1]
              have hv2 : T_sph.verts (T_sph.oppSpoke (tx', jx)).1 ((T_sph.oppSpoke (tx', jx)).2 + 2) =
                  T_sph.verts ty' ((T.oppFace (x.1, jx)).2 + 2) := by
                apply hinj _ _ (T.triVerts x.1 (jx + 1))
                · rw [T_sph.oppSpoke_verts_2]; exact htx'_v (jx + 1)
                · rw [hty'_v, ← hjx, T.oppFace_verts_2]
              exact (T_sph.oriented_edge_unique hv1 hv2).1
            · refine SimpleGraph.Adj.symm (show T_sph.dualGraph.Adj ty' tx' from ⟨jy, ?_⟩)
              have hv1 : T_sph.verts (T_sph.oppSpoke (ty', jy)).1 ((T_sph.oppSpoke (ty', jy)).2 + 1) =
                  T_sph.verts tx' ((T.oppFace (y.1, jy)).2 + 1) := by
                apply hinj _ _ (T.triVerts y.1 (jy + 2))
                · rw [T_sph.oppSpoke_verts_1]; exact hty'_v (jy + 2)
                · change ιV (T_sph.verts tx' ((T.oppFace (y.1, jy)).2 + 1)) = some (T.triVerts y.1 (jy + 2))
                  rw [htx'_v, ← hjy, T.oppFace_verts_1]
              have hv2 : T_sph.verts (T_sph.oppSpoke (ty', jy)).1 ((T_sph.oppSpoke (ty', jy)).2 + 2) =
                  T_sph.verts tx' ((T.oppFace (y.1, jy)).2 + 2) := by
                apply hinj _ _ (T.triVerts y.1 (jy + 1))
                · rw [T_sph.oppSpoke_verts_2]; exact hty'_v (jy + 1)
                · change ιV (T_sph.verts tx' ((T.oppFace (y.1, jy)).2 + 2)) = some (T.triVerts y.1 (jy + 1))
                  rw [htx'_v, ← hjy, T.oppFace_verts_2]
              exact (T_sph.oriented_edge_unique hv1 hv2).1
          -- Since `tx' ∈ C_faces` and `ty' ∉ V(L)` is dual-adjacent to `tx'`, `ty' ∈ C_faces`!
          have htx'_notL : ¬ T_sph.vertexOnDualSet L tx' := (Finset.mem_filter.mp htx'C).2.1
          obtain ⟨j_x, hj_xC⟩ := (Finset.mem_filter.mp htx'C).2.2
          have hty'_0C : (ty', (0 : Fin 3)) ∈ C := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0_notL, fun h => hty'_notL ⟨0, h⟩, Or.inr ?_⟩
            obtain ⟨_, _, hsame | ⟨w₁, w₂, hw₁, hw₂, h1e, h2e, hr⟩⟩ := (Finset.mem_filter.mp hj_xC).2
            · refine ⟨u0_sph, ty', hu0_notL, hty'_notL, Or.inl rfl, Or.inl rfl, ?_⟩
              have hux : (T_sph.dualGraph.induce {v : T_sph.F | ¬ T_sph.vertexOnDualSet L v}).Reachable ⟨u0_sph, hu0_notL⟩ ⟨tx', htx'_notL⟩ := by
                rcases (dualEdgeOfSpoke_eq_iff T_sph (tx', j_x) d0).mp hsame.symm with h | h
                · have : tx' = u0_sph := congrArg Prod.fst h; subst this; exact SimpleGraph.Reachable.refl _
                · exact SimpleGraph.Adj.reachable (show (T_sph.dualGraph.induce _).Adj ⟨u0_sph, hu0_notL⟩ ⟨tx', htx'_notL⟩ from
                    ⟨0, (congrArg Prod.fst h).symm⟩)
              exact hux.trans (SimpleGraph.Adj.reachable (show (T_sph.dualGraph.induce _).Adj ⟨tx', htx'_notL⟩ ⟨ty', hty'_notL⟩ from hadj_dual))
            · have h2r : (T_sph.dualGraph.induce {v : T_sph.F | ¬ T_sph.vertexOnDualSet L v}).Reachable ⟨w₂, hw₂⟩ ⟨tx', htx'_notL⟩ := by
                rcases h2e with rfl | rfl
                · exact SimpleGraph.Reachable.refl _
                · exact SimpleGraph.Adj.reachable (show (T_sph.dualGraph.induce _).Adj ⟨(T_sph.oppSpoke (tx', j_x)).1, hw₂⟩ ⟨tx', htx'_notL⟩ from
                    ⟨(T_sph.oppSpoke (tx', j_x)).2, congrArg Prod.fst (T_sph.oppSpoke_invol (tx', j_x))⟩)
              exact ⟨w₁, ty', hw₁, hty'_notL, h1e, Or.inl rfl,
                (hr.trans h2r).trans (SimpleGraph.Adj.reachable (show (T_sph.dualGraph.induce _).Adj ⟨tx', htx'_notL⟩ ⟨ty', hty'_notL⟩ from hadj_dual))⟩
          exact ⟨ty', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hty'_notL, 0, hty'_0C⟩, hty'_v⟩
      intro t ht
      obtain ⟨p⟩ := hdisk_in.2.preconnected ⟨t0_in, ht0_in⟩ ⟨t, ht⟩
      have hu0_C : u0_sph ∈ C_faces := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0_notL, 0,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0_notL, hd0_notL, Or.inl rfl⟩⟩
      exact hlift_walk ⟨t0_in, ht0_in⟩ ⟨t, ht⟩ p ⟨u0_sph, hu0_C, hu0_verts⟩
    -- (iii) Every boundary spoke `d ∈ bdrySpokes` has `d.1 ∈ P.Fpl` AND its `T`-face lies in `F_out`!
    have hbdry_Fpl : ∀ d ∈ bdrySpokes, d.1 ∈ P.Fpl ∧
        ∃ t ∈ F_out, (∀ j : Fin 3, ιV (T_sph.verts d.1 j) = some (T.triVerts t j)) ∧
          (∃ j : Fin 3, T_sph.verts d.1 j ∈ W_out) := by
      intro d hd
      obtain ⟨hd_notC, hopp_C⟩ := (Finset.mem_filter.mp hd).2
      obtain ⟨hopp_Bf, _, t_opp, htopp_out, htopp_v⟩ := hCfaces_in_Fout _ hopp_C
      have hd_onL : T_sph.vertexOnDualSet L d.1 := by
        by_contra hnotL
        have hd_notL : T_sph.dualEdgeOfSpoke d ∉ L := fun h => hnotL ⟨d.2, h⟩
        obtain ⟨hopp_notL, j', hj'C⟩ := (Finset.mem_filter.mp hopp_C).2
        have hd_inC : d ∈ C := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0_notL, hd_notL, Or.inr ?_⟩
          obtain ⟨_, _, hsame | ⟨w₁, w₂, hw₁, hw₂, h1e, h2e, hr⟩⟩ := (Finset.mem_filter.mp hj'C).2
          · refine ⟨u0_sph, d.1, hu0_notL, hnotL, Or.inl rfl, Or.inl rfl, ?_⟩
            have hux : (T_sph.dualGraph.induce {v : T_sph.F | ¬ T_sph.vertexOnDualSet L v}).Reachable ⟨u0_sph, hu0_notL⟩ ⟨(T_sph.oppSpoke d).1, hopp_notL⟩ := by
              rcases (dualEdgeOfSpoke_eq_iff T_sph ((T_sph.oppSpoke d).1, j') d0).mp hsame.symm with h | h
              · have hsub : (⟨u0_sph, hu0_notL⟩ : {v : T_sph.F | ¬ T_sph.vertexOnDualSet L v}) =
                    ⟨(T_sph.oppSpoke d).1, hopp_notL⟩ := Subtype.ext (congrArg Prod.fst h).symm
                rw [hsub]
              · exact SimpleGraph.Adj.reachable (show (T_sph.dualGraph.induce _).Adj ⟨u0_sph, hu0_notL⟩ ⟨(T_sph.oppSpoke d).1, hopp_notL⟩ from
                  ⟨0, (congrArg Prod.fst h).symm⟩)
            exact hux.trans (SimpleGraph.Adj.reachable (show (T_sph.dualGraph.induce _).Adj ⟨(T_sph.oppSpoke d).1, hopp_notL⟩ ⟨d.1, hnotL⟩ from
              ⟨(T_sph.oppSpoke d).2, congrArg Prod.fst (T_sph.oppSpoke_invol d)⟩))
          · have h2r : (T_sph.dualGraph.induce {v : T_sph.F | ¬ T_sph.vertexOnDualSet L v}).Reachable ⟨w₂, hw₂⟩ ⟨(T_sph.oppSpoke d).1, hopp_notL⟩ := by
              rcases h2e with rfl | rfl
              · exact SimpleGraph.Reachable.refl _
              · exact SimpleGraph.Adj.reachable (show (T_sph.dualGraph.induce _).Adj
                  ⟨(T_sph.oppSpoke ((T_sph.oppSpoke d).1, j')).1, hw₂⟩ ⟨(T_sph.oppSpoke d).1, hopp_notL⟩ from
                  ⟨(T_sph.oppSpoke ((T_sph.oppSpoke d).1, j')).2, by
                    simpa using congrArg Prod.fst (T_sph.oppSpoke_invol ((T_sph.oppSpoke d).1, j'))⟩)
            exact ⟨w₁, d.1, hw₁, hnotL, h1e, Or.inl rfl,
              (hr.trans h2r).trans (SimpleGraph.Adj.reachable (show (T_sph.dualGraph.induce _).Adj ⟨(T_sph.oppSpoke d).1, hopp_notL⟩ ⟨d.1, hnotL⟩ from
                ⟨(T_sph.oppSpoke d).2, congrArg Prod.fst (T_sph.oppSpoke_invol d)⟩))⟩
        exact hd_notC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotL, d.2, hd_inC⟩)
      -- `d.1` has vertices `d.2 + 1` and `d.2 + 2` in `B_filled` (shared with `(oppSpoke d).1 ∈ C_faces`!),
      -- AND since `d.1 ∈ V(L)`, its third vertex `T_sph.verts d.1 d.2` MUST be in `W_out` (so `d.2+1, d.2+2 ∈ B_in`!)!
      have hv1_Bf : T_sph.verts d.1 (d.2 + 1) ∈ B_filled := by
        rw [← T_sph.oppSpoke_verts_2 d.1 d.2]; exact hopp_Bf _
      have hv2_Bf : T_sph.verts d.1 (d.2 + 2) ∈ B_filled := by
        rw [← T_sph.oppSpoke_verts_1 d.1 d.2]; exact hopp_Bf _
      have hv0_W : T_sph.verts d.1 d.2 ∈ W_out := by
        by_contra hnotW
        have hv0_Bf : T_sph.verts d.1 d.2 ∈ B_filled := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotW⟩
        have hall_Bf : ∀ k : Fin 3, T_sph.verts d.1 k ∈ B_filled := fun k => by
          rcases fin3_tri_cases d.2 k with rfl | rfl | rfl
          · exact hv0_Bf
          · exact hv1_Bf
          · exact hv2_Bf
        rcases hd_onL with ⟨jl, hjl⟩
        obtain ⟨d', hd'_eq, hd'_ne⟩ := (Finset.mem_filter.mp hjl).2
        have hprim_eq : T_sph.primalEdgeOfSpoke d' = s(T_sph.verts d.1 (jl + 1), T_sph.verts d.1 (jl + 2)) := by
          rcases (dualEdgeOfSpoke_eq_iff T_sph d' (d.1, jl)).mp hd'_eq with rfl | rfl
          · rfl
          · simp [FiniteSphericalTriangulation.primalEdgeOfSpoke, T_sph.oppSpoke_verts_1,
              T_sph.oppSpoke_verts_2, Sym2.eq_swap]
        rcases Sym2.eq_iff.mp hprim_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hd'_ne (by rw [h1, h2]; simp [χ_fill, hall_Bf (jl + 1), hall_Bf (jl + 2)])
        · exact hd'_ne (by rw [h1, h2]; simp [χ_fill, hall_Bf (jl + 1), hall_Bf (jl + 2)])
      -- Since `T_sph.verts d.1 (d.2 + 1) ∈ B_filled` is adjacent to `T_sph.verts d.1 d.2 ∈ W_out`, it lies in `B_in`!
      have hv1_Bin : T_sph.verts d.1 (d.2 + 1) ∈ B_in := by
        by_contra hnotB
        obtain ⟨h0_nB, hr0⟩ := (Finset.mem_filter.mp hv0_W).2
        have hadj := T_sph.verts_adj d.1 d.2 (d.2 + 1) (fin3_add1_ne_self d.2).symm
        have h1W : T_sph.verts d.1 (d.2 + 1) ∈ W_out := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotB,
          hr0.trans (SimpleGraph.Adj.reachable (show (T_sph.G.induce _).Adj ⟨T_sph.verts d.1 d.2, h0_nB⟩ ⟨T_sph.verts d.1 (d.2 + 1), hnotB⟩ from hadj))⟩
        exact (Finset.mem_sdiff.mp hv1_Bf).2 h1W
      -- An exterior face would force a vertex of `B_in` to be adjacent to `v_inf`.
      have hd_Fpl : d.1 ∈ P.Fpl := by
        by_contra hnotP
        obtain ⟨k, hk⟩ := hcone_inf d.1 hnotP
        have hk0 : k = d.2 := by
          rcases fin3_tri_cases d.2 k with rfl | rfl | rfl
          · rfl
          · exact absurd (hk ▸ hv_inf_Wout) (Finset.mem_sdiff.mp hv1_Bf).2
          · exact absurd (hk ▸ hv_inf_Wout) (Finset.mem_sdiff.mp hv2_Bf).2
        subst hk0
        obtain ⟨u1, hu1_V, _, hu1_eq⟩ := hBin_inside_out _ hv1_Bin
        have hcyc_u1 : u1 ∈ cyc_sph := (hadj_inf _ u1 hu1_eq).mp
          (hk ▸ T_sph.verts_adj d.1 (d.2 + 1) d.2 (fin3_add1_ne_self d.2))
        have hnorm_sph := (hcyc_sph_ann u1 hcyc_u1).1; simp only [sub_zero] at hnorm_sph
        obtain ⟨t1, ht1_out, j1, rfl⟩ := (T.mem_vertsOfFaces_iff F_out u1).mp hu1_V
        have hbox := hFout_box t1 ht1_out j1
        have hnorm_in : ‖T.pos (T.triVerts t1 j1)‖ ≤ 13 * m :=
          le_trans (Complex.norm_le_abs_re_add_abs_im _) (by linarith)
        linarith
      obtain ⟨td, _, htd_v⟩ := hfaces_out d.1 hd_Fpl
      have htd_out : td ∈ F_out := by
        -- `td` shares a vertex `u1 ∈ B_in ⊆ T.vertsOfFaces F_out \ γ_out`!
        obtain ⟨u1, hu1_V, hu1_not, hu1_eq⟩ := hBin_inside_out _ hv1_Bin
        have htd_u1 : T.triVerts td (d.2 + 1) = u1 := Option.some.inj ((htd_v (d.2 + 1)).symm.trans hu1_eq)
        by_contra hout
        obtain ⟨t1, ht1_out, j1, hj1⟩ := (T.mem_vertsOfFaces_iff F_out u1).mp hu1_V
        obtain ⟨ta, ja, hta_in, hta_v, hta_out⟩ :=
          T.exists_boundary_edge_at_shared_vertex F_out ht1_out hout hj1 htd_u1
        obtain ⟨i, hi1, hi2⟩ := (hbd_out.2 ta hta_in ja).mp hta_out
        apply hu1_not
        rcases hta_v with h1 | h2
        · rw [← h1, ← hi1]; exact List.getElem_mem _
        · rw [← h2, ← hi2]; exact List.getElem_mem _
      exact ⟨hd_Fpl, td, htd_out, htd_v, ⟨d.2, hv0_W⟩⟩
    -- === STEP 3: Exact Green identity + discretization bound -> `‖Vfield P f ω_sph (L, C)‖ ≥ m - 56 dMax^2 / aMin * n`! ===
    refine ⟨(L, C), hlam_mem, ?_⟩
    have hV_sum := Vfield_eq_sum_bdrySpokes T_sph P ω_sph L C hL_circ hL_occ d0 hd0_notL rfl
      ⟨u0_sph, hu0_notL, Or.inl rfl⟩ f (fun d hd1 hd2 => (hbdry_Fpl d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1, hd2⟩)).1)
    have hgreen := sum_boundary_edgeLineInt_eq_neg_sum_area T_sph P C_faces
      (fun t' ht' => (hCfaces_in_Fout t' ht').2.1)
      (fun x => phiBump (x / m)) (fun x => (1 / m) * phiBump' (x / m))
      (fun y => psiBump (y / n)) (fun y => (1 / n) * psiBump' (y / n))
      (fun x => by
        have hdiv : HasDerivAt (fun t : ℝ => t / m) (1 / m) x := (hasDerivAt_id x).div_const m
        convert (hasDerivAt_phiBump (x / m)).comp x hdiv using 1
        · funext t; rfl
        · ring)
      (fun y => by
        have hdiv : HasDerivAt (fun t : ℝ => t / n) (1 / n) y := (hasDerivAt_id y).div_const n
        convert (hasDerivAt_psiBump (y / n)).comp y hdiv using 1
        · funext t; rfl
        · ring)
      (continuous_const.mul (continuous_phiBump'.comp (continuous_id.div_const m)))
      (continuous_const.mul (continuous_psiBump'.comp (continuous_id.div_const n)))
    -- Exact `-m` evaluation of the area integral!
    have harea_m :
        ∑ t' ∈ C_faces,
          ∫ p in openTriProd (fun j => P.embed (T_sph.verts t' j)),
            phiBump (p.1 / m) * ((1 / n) * psiBump' (p.2 / n)) = m := by
      refine exact_green_area_integral_eq_m C_faces (fun t' j => P.embed (T_sph.verts t' j))
        hm_pos hn_pos
        (fun t' ht' => P.pos_area t' (hCfaces_in_Fout t' ht').2.1)
        (fun t₁ ht₁ t₂ ht₂ hne => by
          obtain ⟨_, _, f₁, _, hf₁⟩ := hCfaces_in_Fout t₁ ht₁
          obtain ⟨_, _, f₂, _, hf₂⟩ := hCfaces_in_Fout t₂ ht₂
          have hpos1 : (fun j => P.embed (T_sph.verts t₁ j)) = T.triPos f₁ := funext fun j => hembed _ _ (hf₁ j)
          have hpos2 : (fun j => P.embed (T_sph.verts t₂ j)) = T.triPos f₂ := funext fun j => hembed _ _ (hf₂ j)
          rw [hpos1, hpos2]
          have hf_ne : f₁ ≠ f₂ := fun heq => hne (by
            have hveq : ∀ j : Fin 3, T_sph.verts t₁ j = T_sph.verts t₂ j := fun j =>
              hinj _ _ _ (hf₁ j) (heq ▸ hf₂ j)
            exact (T_sph.oriented_edge_unique (j₁ := 0) (j₂ := 0) (hveq 1) (hveq 2)).1)
          rw [Set.disjoint_left]; intro p h1 h2
          exact Set.disjoint_left.mp (T.openTri_disjoint f₁ f₂ hf_ne) h1 h2)
        (fun p hpx hpy => by
          let z : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
          obtain ⟨t, ht_cov⟩ := T.closedTri_cover z
          have hzb_in : |(T.barycenter t).re| ≤ 1.85 * m ∧ |(T.barycenter t).im| ≤ 1.85 * n := by
            have hdist : ‖T.barycenter t - z‖ ≤ T.dMax := by
              have h0 := T.dist_vert_le_dMax_of_mem_closedTriangle t ht_cov 0
              have h1 := T.dist_vert_le_dMax_of_mem_closedTriangle t ht_cov 1
              have h2 := T.dist_vert_le_dMax_of_mem_closedTriangle t ht_cov 2
              have hEq : T.barycenter t - z =
                  (1 / 3 : ℂ) * ((T.pos (T.triVerts t 0) - z) + (T.pos (T.triVerts t 1) - z) +
                    (T.pos (T.triVerts t 2) - z)) := by
                unfold PeriodicTriangulation.barycenter triBarycenter PeriodicTriangulation.triPos; ring
              rw [hEq, norm_mul]; norm_num
              have := norm_add_le ((T.pos (T.triVerts t 0) - z) + (T.pos (T.triVerts t 1) - z)) (T.pos (T.triVerts t 2) - z)
              have := norm_add_le (T.pos (T.triVerts t 0) - z) (T.pos (T.triVerts t 1) - z)
              linarith
            have hre := le_trans (Complex.abs_re_le_norm _) hdist
            have him := le_trans (Complex.abs_im_le_norm _) hdist
            have hsr : (T.barycenter t).re = (T.barycenter t - z).re + p.1 := by simp [z]
            have hsi : (T.barycenter t).im = (T.barycenter t - z).im + p.2 := by simp [z]
            have hp1 : |p.1| ≤ 1.5 * m := abs_le.mpr ⟨by linarith [hpx.1], hpx.2⟩
            have hp2 : |p.2| ≤ 1.8 * n := abs_le.mpr ⟨by linarith [hpy.1], hpy.2⟩
            exact ⟨by rw [hsr]; exact le_trans (abs_add_le _ _) (by linarith),
                   by rw [hsi]; exact le_trans (abs_add_le _ _) (by linarith)⟩
          have ht_in : t ∈ F_in := (T.mem_interiorFaces_iff hγin t).mpr (hwind_in_box _ hzb_in.1 hzb_in.2)
          obtain ⟨t', ht'C, ht'_v⟩ := hFin_sub_Cfaces' t ht_in
          have hpos_eq : (fun j => P.embed (T_sph.verts t' j)) = T.triPos t := funext fun j => hembed _ _ (ht'_v j)
          exact ⟨t', ht'C, by rw [hpos_eq]; exact ht_cov⟩)
        (fun t' ht' p hp ⟨_, hpy⟩ => by
          obtain ⟨_, _, t, ht_out, ht_v⟩ := hCfaces_in_Fout t' ht'
          have hpos_eq : (fun j => P.embed (T_sph.verts t' j)) = T.triPos t := funext fun j => hembed _ _ (ht_v j)
          rw [hpos_eq] at hp
          rcases hp with ⟨a, b, c, ha, hb, hc, hsum, hz⟩
          have him : p.2 = a * (T.pos (T.triVerts t 0)).im + b * (T.pos (T.triVerts t 1)).im +
              c * (T.pos (T.triVerts t 2)).im := by
            have := congrArg Complex.im hz
            simpa [Complex.add_im, Complex.mul_im, PeriodicTriangulation.triPos] using this
          have h0 := (abs_le.mp (hFout_box t ht_out 0).2).2
          have h1 := (abs_le.mp (hFout_box t ht_out 1).2).2
          have h2 := (abs_le.mp (hFout_box t ht_out 2).2).2
          have hm0 := mul_le_mul_of_nonneg_left h0 (le_of_lt ha)
          have hm1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hb)
          have hm2 := mul_le_mul_of_nonneg_left h2 (le_of_lt hc)
          have hs619 : a * (6.19 * n) + b * (6.19 * n) + c * (6.19 * n) = 6.19 * n := by
            linear_combination (6.19 * n) * hsum
          linarith [hpy.1])
    -- Split `bdrySpokes` into `E_P` (spokes with `|x_bary| ≤ 1.05 m ∧ 1.8 n ≤ y_bary ≤ 6.2 n`) and the rest (where BOTH discrete and continuous terms vanish!)
    let E_P : Finset (T_sph.F × Fin 3) :=
      bdrySpokes.filter fun d =>
        let v := fun j => P.embed (T_sph.verts d.1 j)
        ∀ k : Fin 3, |(v k).re| ≤ 1.05 * m ∧ 1.8 * n ≤ (v k).im ∧ (v k).im ≤ 6.2 * n
    have hoff_zero : ∀ d ∈ bdrySpokes, d ∉ E_P →
        (f d.1 * clockwiseSide (fun j => P.embed (T_sph.verts d.1 j)) d.2).re = 0 ∧
        edgeLineInt g (P.embed (T_sph.verts d.1 (d.2 + 2))) (P.embed (T_sph.verts d.1 (d.2 + 1))) = 0 := by
      intro d hd hnotE
      obtain ⟨hd_Fpl, td, htd_out, htd_v, ⟨kW, hkW⟩⟩ := hbdry_Fpl d hd
      have hpos_eq : (fun j => P.embed (T_sph.verts d.1 j)) = T.triPos td := funext fun j => hembed _ _ (htd_v j)
      have hre_or_im : (∀ k : Fin 3, m < |(T.pos (T.triVerts td k)).re|) ∨
          (∀ k : Fin 3, (T.pos (T.triVerts td k)).im ≤ 1.5 * n) := by
        -- Since `d ∉ E_P`, some vertex `k0` fails `|re| ≤ 1.05 m ∧ 1.8 n ≤ im ≤ 6.2 n`!
        have hpt : ∀ k : Fin 3, P.embed (T_sph.verts d.1 k) = T.pos (T.triVerts td k) :=
          fun k => hembed _ _ (htd_v k)
        simp only [E_P, Finset.mem_filter, hd, true_and, hpt] at hnotE
        push Not at hnotE
        obtain ⟨k0, hk0⟩ := hnotE
        -- Remember `td ∈ F_out`, so EVERY vertex has `|im| ≤ 6.19 n < 6.2 n`!
        have hall_le62 : ∀ k : Fin 3, (T.pos (T.triVerts td k)).im ≤ 6.2 * n := fun k => by
          linarith [(abs_le.mp (hFout_box td htd_out k).2).2]
        by_cases hre0 : |(T.pos (T.triVerts td k0)).re| ≤ 1.05 * m
        · -- Then `(T.pos (T.triVerts td k0)).im < 1.8 * n`!
          have him0 : (T.pos (T.triVerts td k0)).im < 1.8 * n := by
            by_contra hge; push Not at hge
            exact lt_irrefl _ (lt_of_le_of_lt (hall_le62 k0) (hk0 hre0 hge))
          -- Check if `|re| ≤ 1.8 m` for ALL vertices of `td`: since `dmax ≤ 0.01 n ≤ 0.01 m`, YES!
          have hall_re : ∀ k : Fin 3, |(T.pos (T.triVerts td k)).re| ≤ 1.06 * m := by
            intro k
            by_cases hkeq : k = k0
            · subst hkeq; linarith
            · have hed := T.edge_norm_le_dMax (T.tri_adj td k0 k (Ne.symm hkeq))
              have hre := le_trans (Complex.abs_re_le_norm _) hed
              have hsr : (T.pos (T.triVerts td k)).re =
                  (T.pos (T.triVerts td k) - T.pos (T.triVerts td k0)).re + (T.pos (T.triVerts td k0)).re := by simp
              rw [hsr]; exact le_trans (abs_add_le _ _) (by linarith)
          -- Now `T_sph.verts d.1 kW ∈ W_out`, so `T.triVerts td kW ∉ T.vertsOfFaces F_in`, hence `td ∉ F_in`!
          have htd_not_in : td ∉ F_in := fun htin =>
            hWout_outside_in _ hkW _ (htd_v kW) ((T.mem_vertsOfFaces_iff F_in _).mpr ⟨td, htin, kW, rfl⟩)
          -- Therefore `|(T.barycenter td).im| > 1.85 * n` (else `td ∈ F_in` by `hwind_in_box`!)!
          have hzb_re : |(T.barycenter td).re| ≤ 1.85 * m := by
            have h0 := abs_le.mp (hall_re 0); have h1 := abs_le.mp (hall_re 1); have h2 := abs_le.mp (hall_re 2)
            have hEq : (T.barycenter td).re = ((T.pos (T.triVerts td 0)).re + (T.pos (T.triVerts td 1)).re +
                (T.pos (T.triVerts td 2)).re) / 3 := by
              unfold PeriodicTriangulation.barycenter triBarycenter PeriodicTriangulation.triPos
              rw [Complex.div_ofNat_re]; simp
            rw [hEq]; exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hzb_im_gt : 1.85 * n < |(T.barycenter td).im| := by
            by_contra hle; push Not at hle
            exact htd_not_in ((T.mem_interiorFaces_iff hγin td).mpr (hwind_in_box _ hzb_re hle))
          -- Since `(T.pos (T.triVerts td k0)).im < 1.8 * n` and all vertices are within `dMax ≤ 0.01 n` of `k0`,
          -- `(T.barycenter td).im < 1.81 * n`, forcing `(T.barycenter td).im < -1.85 * n`, hence ALL vertices have `im ≤ 1.5 n`!
          have hdist_all : ∀ k : Fin 3, |(T.pos (T.triVerts td k)).im - (T.pos (T.triVerts td k0)).im| ≤ T.dMax := fun k => by
            by_cases hkeq : k = k0
            · subst hkeq; simp [le_of_lt hd_pos]
            · simpa [Complex.sub_im] using le_trans (Complex.abs_im_le_norm _) (T.edge_norm_le_dMax (T.tri_adj td k0 k (Ne.symm hkeq)))
          have hzb_im_lt : (T.barycenter td).im < 1.82 * n := by
            have hEq : (T.barycenter td).im = ((T.pos (T.triVerts td 0)).im + (T.pos (T.triVerts td 1)).im +
                (T.pos (T.triVerts td 2)).im) / 3 := by
              unfold PeriodicTriangulation.barycenter triBarycenter PeriodicTriangulation.triPos
              rw [Complex.div_ofNat_im]; simp
            have h0 := (abs_le.mp (hdist_all 0)).2; have h1 := (abs_le.mp (hdist_all 1)).2; have h2 := (abs_le.mp (hdist_all 2)).2
            rw [hEq]; linarith
          have hzb_im_neg : (T.barycenter td).im < -1.85 * n := by
            by_cases hnn : 0 ≤ (T.barycenter td).im
            · rw [abs_of_nonneg hnn] at hzb_im_gt; linarith
            · rw [abs_of_neg (not_le.mp hnn)] at hzb_im_gt; linarith
          right
          intro k
          have h0 := (abs_le.mp (hdist_all 0)).1; have h1 := (abs_le.mp (hdist_all 1)).1; have h2 := (abs_le.mp (hdist_all 2)).1
          have hk' := (abs_le.mp (hdist_all k)).2
          have hEq : (T.barycenter td).im = ((T.pos (T.triVerts td 0)).im + (T.pos (T.triVerts td 1)).im +
              (T.pos (T.triVerts td 2)).im) / 3 := by
            unfold PeriodicTriangulation.barycenter triBarycenter PeriodicTriangulation.triPos
            rw [Complex.div_ofNat_im]; simp
          linarith
        · -- `1.05 * m < |(T.pos (T.triVerts td k0)).re|`: since `dMax ≤ 0.01 m`, ALL 3 vertices have `|re| > m` (with same sign)!
          left
          intro k
          have hgt0 : 1.05 * m < |(T.pos (T.triVerts td k0)).re| := not_le.mp hre0
          by_cases hkeq : k = k0
          · subst hkeq; linarith
          · have hed := T.edge_norm_le_dMax (T.tri_adj td k0 k (Ne.symm hkeq))
            have hre := le_trans (Complex.abs_re_le_norm _) hed
            have hsub := abs_sub_abs_le_abs_sub (T.pos (T.triVerts td k0)).re (T.pos (T.triVerts td k)).re
            rw [abs_sub_comm] at hsub; simp only [Complex.sub_re] at hre
            linarith
      -- In either case, `g = 0` at the barycenter AND identically on the entire segment `[v(j+2), v(j+1)]`!
      have hg_zero_conv : ∀ (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
          g ((((a : ℂ) * T.pos (T.triVerts td 0) + (b : ℂ) * T.pos (T.triVerts td 1) +
               (c : ℂ) * T.pos (T.triVerts td 2))).re,
             (((a : ℂ) * T.pos (T.triVerts td 0) + (b : ℂ) * T.pos (T.triVerts td 1) +
               (c : ℂ) * T.pos (T.triVerts td 2))).im) = 0 := by
        intro a b c ha hb hc hsum
        simp only [g, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
        rcases hre_or_im with hre | him
        · -- All 3 `.re` have `|re| > m` and are within `dMax ≤ 0.01 m` of each other, so ALL 3 have the SAME sign!
          have hsgn : (∀ k : Fin 3, m < (T.pos (T.triVerts td k)).re) ∨
              (∀ k : Fin 3, (T.pos (T.triVerts td k)).re < -m) := by
            by_cases h0 : 0 ≤ (T.pos (T.triVerts td 0)).re
            · left; intro k
              have h0gt : m < (T.pos (T.triVerts td 0)).re := by rw [← abs_of_nonneg h0]; exact hre 0
              by_cases hk0 : k = 0
              · subst hk0; exact h0gt
              · have hed := le_trans (Complex.abs_re_le_norm _) (T.edge_norm_le_dMax (T.tri_adj td 0 k (Ne.symm hk0)))
                have h1 := (abs_le.mp hed).1; simp only [Complex.sub_re] at h1
                have hk_pos : 0 ≤ (T.pos (T.triVerts td k)).re := by linarith
                rw [← abs_of_nonneg hk_pos]; exact hre k
            · right; intro k
              have h0lt : (T.pos (T.triVerts td 0)).re < -m := by
                have := hre 0; rw [abs_of_neg (not_le.mp h0)] at this; linarith
              by_cases hk0 : k = 0
              · subst hk0; exact h0lt
              · have hed := le_trans (Complex.abs_re_le_norm _) (T.edge_norm_le_dMax (T.tri_adj td 0 k (Ne.symm hk0)))
                have h1 := (abs_le.mp hed).2; simp only [Complex.sub_re] at h1
                have hk_neg : (T.pos (T.triVerts td k)).re < 0 := by linarith
                have := hre k; rw [abs_of_neg hk_neg] at this; linarith
          have hgt : 1 < |(a * (T.pos (T.triVerts td 0)).re + b * (T.pos (T.triVerts td 1)).re +
              c * (T.pos (T.triVerts td 2)).re) / m| := by
            rw [abs_div, abs_of_pos hm_pos, one_lt_div hm_pos]
            rcases hsgn with hp | hn'
            · have hpos : m < a * (T.pos (T.triVerts td 0)).re + b * (T.pos (T.triVerts td 1)).re +
                  c * (T.pos (T.triVerts td 2)).re := by
                have hm0 := mul_le_mul_of_nonneg_left (le_of_lt (hp 0)) ha
                have hm1 := mul_le_mul_of_nonneg_left (le_of_lt (hp 1)) hb
                have hm2 := mul_le_mul_of_nonneg_left (le_of_lt (hp 2)) hc
                have hsm : a * m + b * m + c * m = m := by linear_combination m * hsum
                have hex : 0 < a ∨ 0 < b ∨ 0 < c := by
                  by_contra hno; push Not at hno; linarith
                rcases hex with ha' | hb' | hc'
                · have hlt := mul_lt_mul_of_pos_left (hp 0) ha'; linarith
                · have hlt := mul_lt_mul_of_pos_left (hp 1) hb'; linarith
                · have hlt := mul_lt_mul_of_pos_left (hp 2) hc'; linarith
              rw [abs_of_pos (by linarith)]; exact hpos
            · have hneg : a * (T.pos (T.triVerts td 0)).re + b * (T.pos (T.triVerts td 1)).re +
                  c * (T.pos (T.triVerts td 2)).re < -m := by
                have hm0 := mul_le_mul_of_nonneg_left (le_of_lt (hn' 0)) ha
                have hm1 := mul_le_mul_of_nonneg_left (le_of_lt (hn' 1)) hb
                have hm2 := mul_le_mul_of_nonneg_left (le_of_lt (hn' 2)) hc
                have hsm : a * (-m) + b * (-m) + c * (-m) = -m := by linear_combination (-m) * hsum
                have hex : 0 < a ∨ 0 < b ∨ 0 < c := by
                  by_contra hno; push Not at hno; linarith
                rcases hex with ha' | hb' | hc'
                · have hlt := mul_lt_mul_of_pos_left (hn' 0) ha'; linarith
                · have hlt := mul_lt_mul_of_pos_left (hn' 1) hb'; linarith
                · have hlt := mul_lt_mul_of_pos_left (hn' 2) hc'; linarith
              rw [abs_of_neg (by linarith)]; linarith
          simp [phiBump, not_le.mpr hgt]
        · have hle : a * (T.pos (T.triVerts td 0)).im + b * (T.pos (T.triVerts td 1)).im +
              c * (T.pos (T.triVerts td 2)).im ≤ 1.5 * n := by
            have hm0 := mul_le_mul_of_nonneg_left (him 0) ha
            have hm1 := mul_le_mul_of_nonneg_left (him 1) hb
            have hm2 := mul_le_mul_of_nonneg_left (him 2) hc
            have hsn : a * (1.5 * n) + b * (1.5 * n) + c * (1.5 * n) = 1.5 * n := by
              linear_combination (1.5 * n) * hsum
            linarith
          have hpsi : psiBump ((a * (T.pos (T.triVerts td 0)).im + b * (T.pos (T.triVerts td 1)).im +
              c * (T.pos (T.triVerts td 2)).im) / n) = 0 :=
            psiBump_eq_zero_of_le _ ((div_le_iff₀ hn_pos).mpr hle)
          simp [hpsi]
      constructor
      · simp only [f, hpos_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hb0 : g ((triBarycenter (T.triPos td)).re, (triBarycenter (T.triPos td)).im) = 0 := by
          have hEq : triBarycenter (T.triPos td) =
              ((1 / 3 : ℝ) : ℂ) * T.pos (T.triVerts td 0) + ((1 / 3 : ℝ) : ℂ) * T.pos (T.triVerts td 1) +
              ((1 / 3 : ℝ) : ℂ) * T.pos (T.triVerts td 2) := by
            unfold triBarycenter PeriodicTriangulation.triPos; push_cast; ring
          rw [hEq]; exact hg_zero_conv (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        rw [hb0, zero_mul]
      · unfold edgeLineInt
        have hint0 : ∫ u in (0 : ℝ)..1,
            g ((((1 - u : ℝ) : ℂ) * P.embed (T_sph.verts d.1 (d.2 + 2)) +
                (u : ℂ) * P.embed (T_sph.verts d.1 (d.2 + 1))).re,
               (((1 - u : ℝ) : ℂ) * P.embed (T_sph.verts d.1 (d.2 + 2)) +
                (u : ℂ) * P.embed (T_sph.verts d.1 (d.2 + 1))).im) = 0 := by
          have hcongr : ∫ u in (0 : ℝ)..1,
              g ((((1 - u : ℝ) : ℂ) * P.embed (T_sph.verts d.1 (d.2 + 2)) +
                  (u : ℂ) * P.embed (T_sph.verts d.1 (d.2 + 1))).re,
                 (((1 - u : ℝ) : ℂ) * P.embed (T_sph.verts d.1 (d.2 + 2)) +
                  (u : ℂ) * P.embed (T_sph.verts d.1 (d.2 + 1))).im) =
              ∫ _u in (0 : ℝ)..1, (0 : ℝ) := by
            refine intervalIntegral.integral_congr fun u hu => ?_
            rw [Set.uIcc_of_le zero_le_one] at hu
            have hu0 : 0 ≤ u := hu.1
            have hu1 : u ≤ 1 := hu.2
            have hv1 : P.embed (T_sph.verts d.1 (d.2 + 1)) = T.pos (T.triVerts td (d.2 + 1)) := by
              simpa [PeriodicTriangulation.triPos] using congrFun hpos_eq (d.2 + 1)
            have hv2 : P.embed (T_sph.verts d.1 (d.2 + 2)) = T.pos (T.triVerts td (d.2 + 2)) := by
              simpa [PeriodicTriangulation.triPos] using congrFun hpos_eq (d.2 + 2)
            rw [hv1, hv2]
            rcases fin3_cases d.2 with hdj | hdj | hdj <;> rw [hdj]
            · have hEq : ((1 - u : ℝ) : ℂ) * T.pos (T.triVerts td (0 + 2)) + (u : ℂ) * T.pos (T.triVerts td (0 + 1)) =
                  ((0 : ℝ) : ℂ) * T.pos (T.triVerts td 0) + (u : ℂ) * T.pos (T.triVerts td 1) +
                  ((1 - u : ℝ) : ℂ) * T.pos (T.triVerts td 2) := by simp [Fin.reduceAdd]; ring
              rw [hEq]; exact hg_zero_conv 0 u (1 - u) (le_refl _) hu0 (by linarith) (by ring)
            · have hEq : ((1 - u : ℝ) : ℂ) * T.pos (T.triVerts td (1 + 2)) + (u : ℂ) * T.pos (T.triVerts td (1 + 1)) =
                  ((1 - u : ℝ) : ℂ) * T.pos (T.triVerts td 0) + ((0 : ℝ) : ℂ) * T.pos (T.triVerts td 1) +
                  (u : ℂ) * T.pos (T.triVerts td 2) := by simp [Fin.reduceAdd]
              rw [hEq]; exact hg_zero_conv (1 - u) 0 u (by linarith) (le_refl _) hu0 (by ring)
            · have hEq : ((1 - u : ℝ) : ℂ) * T.pos (T.triVerts td (2 + 2)) + (u : ℂ) * T.pos (T.triVerts td (2 + 1)) =
                  (u : ℂ) * T.pos (T.triVerts td 0) + ((1 - u : ℝ) : ℂ) * T.pos (T.triVerts td 1) +
                  ((0 : ℝ) : ℂ) * T.pos (T.triVerts td 2) := by simp [Fin.reduceAdd]; ring
              rw [hEq]; exact hg_zero_conv u (1 - u) 0 hu0 (by linarith) (le_refl _) (by ring)
          rw [hcongr, intervalIntegral.integral_zero]
        rw [hint0, mul_zero]
    -- Cardinality bound on `E_P`: distinct spokes in `E_P` have DISTINCT faces `d.1` (since `L` is 2-regular on `V(L)`!)!
    have hEP_card : (E_P.card : ℝ) * T.aMin ≤ 14 * m * n := by
      have hfst_inj : ∀ d₁ ∈ E_P, ∀ d₂ ∈ E_P, d₁.1 = d₂.1 → d₁ = d₂ := by
        intro d₁ hd₁ d₂ hd₂ hface
        have hd₁_b := (Finset.mem_filter.mp hd₁).1
        have hd₂_b := (Finset.mem_filter.mp hd₂).1
        have hnotL1 : T_sph.dualEdgeOfSpoke d₁ ∉ L := by
          have hopp := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₁_b).2.2).2.1
          intro h; apply hopp; refine ⟨(T_sph.oppSpoke d₁).2, ?_⟩
          rwa [dualEdgeOfSpoke_opp]
        have hnotL2 : T_sph.dualEdgeOfSpoke d₂ ∉ L := by
          have hopp := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₂_b).2.2).2.1
          intro h; apply hopp; refine ⟨(T_sph.oppSpoke d₂).2, ?_⟩
          rwa [dualEdgeOfSpoke_opp]
        -- At most one spoke of `d₁.1` lies outside `L`.
        have honL : T_sph.vertexOnDualSet L d₁.1 := by
          obtain ⟨_, _, _, _, ⟨kW, hkW⟩⟩ := hbdry_Fpl d₁ hd₁_b
          have h1Bf : T_sph.verts d₁.1 (d₁.2 + 1) ∈ B_filled := by
            rw [← T_sph.oppSpoke_verts_2]; exact (hCfaces_in_Fout _ (Finset.mem_filter.mp hd₁_b).2.2).1 _
          have hne_k : kW ≠ d₁.2 + 1 := fun h => (Finset.mem_sdiff.mp h1Bf).2 (h ▸ hkW)
          have hex_js : ∃ js : Fin 3, (js + 1 = kW ∧ js + 2 = d₁.2 + 1) ∨ (js + 2 = kW ∧ js + 1 = d₁.2 + 1) := by
            generalize d₁.2 + 1 = r at hne_k ⊢
            rcases fin3_cases kW with rfl | rfl | rfl <;> rcases fin3_cases r with rfl | rfl | rfl <;>
              first | exact absurd rfl hne_k | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
          obtain ⟨js, hjs⟩ := hex_js
          refine ⟨js, Finset.mem_filter.mpr ⟨?_, (d₁.1, js), rfl, ?_⟩⟩
          · rw [SimpleGraph.mem_edgeFinset, FiniteSphericalTriangulation.dualEdgeOfSpoke, SimpleGraph.mem_edgeSet]
            exact ⟨js, rfl⟩
          · have hkW_nF : T_sph.verts d₁.1 kW ∉ B_filled := fun h => (Finset.mem_sdiff.mp h).2 hkW
            rcases hjs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]; simp [χ_fill, hkW_nF, h1Bf]
            · rw [h1, h2]; simp [χ_fill, hkW_nF, h1Bf]
        have hdeg2 : (Finset.univ.filter fun j : Fin 3 => T_sph.dualEdgeOfSpoke (d₁.1, j) ∈ L).card = 2 := by
          rcases hL_circ.2.2.1 d₁.1 with h0 | h2
          · rcases honL with ⟨jl, hjl⟩
            have hpos : 0 < (Finset.univ.filter fun j : Fin 3 => T_sph.dualEdgeOfSpoke (d₁.1, j) ∈ L).card :=
              Finset.card_pos.mpr ⟨jl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl⟩⟩
            omega
          · exact h2
        have h2_eq : d₁.2 = d₂.2 := by
          by_contra hne
          have hsub : (Finset.univ.filter fun j : Fin 3 => T_sph.dualEdgeOfSpoke (d₁.1, j) ∈ L) ⊆
              (Finset.univ : Finset (Fin 3)) \ {d₁.2, d₂.2} := by
            intro j hj
            rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨Finset.mem_univ _, ?_⟩
            rintro (rfl | rfl)
            · exact hnotL1 (Finset.mem_filter.mp hj).2
            · exact hnotL2 (by
                have h2eq : d₂ = (d₁.1, d₂.2) := Prod.ext hface.symm rfl
                rw [h2eq]; exact (Finset.mem_filter.mp hj).2)
          have hle := Finset.card_le_card hsub
          have hrhs : ((Finset.univ : Finset (Fin 3)) \ {d₁.2, d₂.2}).card = 1 := by
            rcases fin3_cases d₁.2 with h1 | h1 | h1 <;> rcases fin3_cases d₂.2 with h2 | h2 | h2 <;>
              rw [h1, h2] at hne ⊢ <;> first | exact absurd rfl hne | decide
          omega
        exact Prod.ext hface h2_eq
      let toF : T_sph.F × Fin 3 → T.F := fun d =>
        if h : d.1 ∈ P.Fpl then (hfaces_out d.1 h).choose else T.fundFaces_nonempty.choose
      have htoF_inj : Set.InjOn toF E_P := by
        intro d₁ hd₁ d₂ hd₂ heq
        have h1P := (hbdry_Fpl d₁ (Finset.mem_filter.mp hd₁).1).1
        have h2P := (hbdry_Fpl d₂ (Finset.mem_filter.mp hd₂).1).1
        simp only [toF, h1P, h2P, ↓reduceDIte] at heq
        have hv1 := (hfaces_out d₁.1 h1P).choose_spec.2
        have hv2 := (hfaces_out d₂.1 h2P).choose_spec.2
        have hveq : ∀ j : Fin 3, T_sph.verts d₁.1 j = T_sph.verts d₂.1 j := fun j =>
          hinj _ _ _ (hv1 j) (by rw [heq]; exact hv2 j)
        exact hfst_inj d₁ hd₁ d₂ hd₂ (T_sph.oriented_edge_unique (j₁ := 0) (j₂ := 0) (hveq 1) (hveq 2)).1
      let K : Finset T.F := E_P.image toF
      have hK_card : K.card = E_P.card := Finset.card_image_of_injOn htoF_inj
      rw [← hK_card]
      refine le_trans (T.card_faces_mul_aMin_le_box K (A := 1.05 * m) (B₁ := 1.8 * n) (B₂ := 6.2 * n)
        (by positivity) (by linarith) ?_) (by nlinarith)
      intro t ht j
      obtain ⟨d, hdE, rfl⟩ := Finset.mem_image.mp ht
      have hP' := (hbdry_Fpl d (Finset.mem_filter.mp hdE).1).1
      have hbox := (Finset.mem_filter.mp hdE).2 j
      dsimp only at hbox
      simp only [toF, hP', ↓reduceDIte]
      have hpos_eq : P.embed (T_sph.verts d.1 j) = T.pos (T.triVerts (hfaces_out d.1 hP').choose j) :=
        hembed _ _ ((hfaces_out d.1 hP').choose_spec.2 j)
      rwa [hpos_eq] at hbox
    -- Combine Green identity + `bounded_aspect_ratio_discretization`!
    have hV_re : (T_sph.Vfield P f ω_sph (L, C)).re =
        ∑ d ∈ E_P, (f d.1 * clockwiseSide (fun j => P.embed (T_sph.verts d.1 j)) d.2).re := by
      rw [hV_sum, Complex.re_sum]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro d hd hnot
      exact (hoff_zero d hd hnot).1
    have hG_re : ∑ d ∈ E_P, edgeLineInt g (P.embed (T_sph.verts d.1 (d.2 + 2))) (P.embed (T_sph.verts d.1 (d.2 + 1))) = -m := by
      have hsub : ∑ d ∈ E_P, edgeLineInt g (P.embed (T_sph.verts d.1 (d.2 + 2))) (P.embed (T_sph.verts d.1 (d.2 + 1))) =
          ∑ d ∈ bdrySpokes, edgeLineInt g (P.embed (T_sph.verts d.1 (d.2 + 2))) (P.embed (T_sph.verts d.1 (d.2 + 1))) := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro d hd hnot
        exact (hoff_zero d hd hnot).2
      rw [hsub, hgreen, harea_m]
    have hdisc_err : ‖(∑ d ∈ E_P, ((f d.1 * clockwiseSide (fun j => P.embed (T_sph.verts d.1 j)) d.2).re : ℂ)) -
        (∑ d ∈ E_P, ((edgeLineInt g (P.embed (T_sph.verts d.1 (d.2 + 2))) (P.embed (T_sph.verts d.1 (d.2 + 1))) : ℝ) : ℂ))‖ ≤
        (14 * 4 * T.dMax ^ 2 / T.aMin) * n := by
      refine bounded_aspect_ratio_discretization E_P
        (fun d => ((f d.1 * clockwiseSide (fun j => P.embed (T_sph.verts d.1 j)) d.2).re : ℂ))
        (fun d => ((edgeLineInt g (P.embed (T_sph.verts d.1 (d.2 + 2))) (P.embed (T_sph.verts d.1 (d.2 + 1))) : ℝ) : ℂ))
        hm_pos ha_pos (by norm_num) hEP_card ?_
      intro d hdE
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hre_f : (f d.1 * clockwiseSide (fun j => P.embed (T_sph.verts d.1 j)) d.2).re =
          g ((triBarycenter (fun j => P.embed (T_sph.verts d.1 j))).re,
             (triBarycenter (fun j => P.embed (T_sph.verts d.1 j))).im) *
            (clockwiseSide (fun j => P.embed (T_sph.verts d.1 j)) d.2).re := by
        simp [f, Complex.mul_re]
      rw [hre_f]
      have hy := fun k => (Finset.mem_filter.mp hdE).2 k |>.2
      have herr := edge_discretization_error_bound (fun j => P.embed (T_sph.verts d.1 j)) d.2 hm_pos hn_pos hy
      have hdiam := hdiam_bound d.1 (hbdry_Fpl d (Finset.mem_filter.mp hdE).1).1
      have hdiam_nn : 0 ≤ triDiam (fun j => P.embed (T_sph.verts d.1 j)) := by
        unfold triDiam; exact le_trans (norm_nonneg _) (le_max_left _ _)
      have hsq : triDiam (fun j => P.embed (T_sph.verts d.1 j)) ^ 2 ≤ T.dMax ^ 2 :=
        pow_le_pow_left₀ hdiam_nn hdiam 2
      exact le_trans herr (mul_le_mul_of_nonneg_left hsq (by positivity))
    have hdiff_abs : |(T_sph.Vfield P f ω_sph (L, C)).re + m| ≤ (56 * T.dMax ^ 2 / T.aMin) * n := by
      have hEq : (∑ d ∈ E_P, ((f d.1 * clockwiseSide (fun j => P.embed (T_sph.verts d.1 j)) d.2).re : ℂ)) -
          (∑ d ∈ E_P, ((edgeLineInt g (P.embed (T_sph.verts d.1 (d.2 + 2))) (P.embed (T_sph.verts d.1 (d.2 + 1))) : ℝ) : ℂ)) =
          (((T_sph.Vfield P f ω_sph (L, C)).re + m : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sub, hV_re, hG_re, sub_neg_eq_add]
      rw [hEq, Complex.norm_real, Real.norm_eq_abs] at hdisc_err
      linarith
    have hnorm_ge : |(T_sph.Vfield P f ω_sph (L, C)).re| ≤ ‖T_sph.Vfield P f ω_sph (L, C)‖ :=
      Complex.abs_re_le_norm _
    have habs_sub := (abs_le.mp hdiff_abs).2
    have hneg_le : -(T_sph.Vfield P f ω_sph (L, C)).re ≤ |(T_sph.Vfield P f ω_sph (L, C)).re| := neg_le_abs _
    linarith
  -- === STEP 4: Conclude via `bounded_aspect_ratio_conclusion`! ===
  -- Restrict `S₁ ∪ S₂` to `S_act = (S₁ ∪ S₂) ∩ V_sph_in` so `critMeasure_eq_uniform_sphere` applies!
  let S_act : Finset T.V := (S₁ ∪ S₂) ∩ V_sph_in
  have hE12_dep_act : DependsOnFinset (E₁ ∩ E₂) S_act := by
    -- Every vertex of any `B i` or `W i` crossing has a `T.G`-neighbor (since `2 ≤ l.length`),
    -- hence belongs to a triangle `t` with `‖pos v‖ ≤ 20 m`, hence `t ∈ F_sph_in`, hence `v ∈ V_sph_in`!
    have hdep_cross : ∀ (c : Bool) (x : ℂ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
        (S : Finset T.V) (hS_sub : rectFinset x a b ⊆ S) (hS_rad : ∀ v ∈ S, ‖T.pos v‖ ≤ 40 * m),
        DependsOnFinset {ω | HasColorCrossing T c (rotatedRect 0 x a b)
          (rectLeftSide 0 x a b) (rectRightSide 0 x a b) ω} (S ∩ V_sph_in) ∧
        DependsOnFinset {ω | HasColorCrossing T c (rotatedRect 0 x a b)
          (rectBottomSide 0 x a b) (rectTopSide 0 x a b) ω} (S ∩ V_sph_in) := by
      intro c x a b ha hb S hS_sub hS_rad
      have hwalk_V : ∀ (l : List T.V), 2 ≤ l.length → IsVertexWalk T.G l →
          (∀ v ∈ l, v ∈ S) → ∀ v ∈ l, v ∈ S ∩ V_sph_in := by
        intro l hl hw hsub v hv
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
        have hex_adj : ∃ w : T.V, T.G.Adj l[k] w := by
          by_cases hlast : k + 1 < l.length
          · exact ⟨l[k + 1], hw k hlast⟩
          · have hk1 : k - 1 + 1 < l.length := by omega
            have hstep := hw (k - 1) hk1
            have heq : l[k - 1 + 1]'hk1 = l[k]'hk := by congr 1; omega
            exact ⟨l[k - 1], (heq ▸ hstep).symm⟩
        obtain ⟨w, hadj⟩ := hex_adj
        set p := (T.edge_two_faces hadj).choose
        have hp := (T.edge_two_faces hadj).choose_spec.1
        have ht_in : p.1 ∈ F_sph_in := hface_40_in p.1 ⟨p.2 + 1, by rw [hp.1]; exact hS_rad _ (hsub _ (List.getElem_mem _))⟩
        exact Finset.mem_inter.mpr ⟨hsub _ (List.getElem_mem _),
          (T.mem_vertsOfFaces_iff F_sph_in _).mpr ⟨p.1, ht_in, p.2 + 1, hp.1⟩⟩
      have hsubL : rectLeftSide 0 x a b ⊆ rotatedRect 0 x a b := fun _ hz =>
        ⟨by rw [hz.1, abs_neg, abs_of_nonneg (by linarith)], hz.2⟩
      have hsubR : rectRightSide 0 x a b ⊆ rotatedRect 0 x a b := fun _ hz =>
        ⟨by rw [hz.1, abs_of_nonneg (by linarith)], hz.2⟩
      have hsubB : rectBottomSide 0 x a b ⊆ rotatedRect 0 x a b := fun _ hz =>
        ⟨hz.1, by rw [hz.2, abs_neg, abs_of_nonneg (by linarith)]⟩
      have hsubT : rectTopSide 0 x a b ⊆ rotatedRect 0 x a b := fun _ hz =>
        ⟨hz.1, by rw [hz.2, abs_of_nonneg (by linarith)]⟩
      have hnear_rect : ∀ {S₁' S₂' : Set ℂ} {l : List T.V} (hl : 2 ≤ l.length) (hw : IsVertexWalk T.G l),
          S₁' ⊆ rotatedRect 0 x a b → S₂' ⊆ rotatedRect 0 x a b →
          (∀ (i : ℕ) (_ : 0 < i) (hi : i + 1 < l.length), T.pos (l[i]'(by omega)) ∈ rotatedRect 0 x a b) →
          (∃ z ∈ closedSeg (T.pos (l[0]'(by omega))) (T.pos (l[1]'(by omega))), z ∈ S₁') →
          (∃ z ∈ closedSeg (T.pos (l[l.length - 2]'(by omega))) (T.pos (l[l.length - 1]'(by omega))), z ∈ S₂') →
          ∀ v ∈ l, v ∈ S := by
        intro S₁' S₂' l hl hw h1 h2 hi hs1 hs2 v hv
        have hn' := crossing_verts_near_rect0 T h1 h2 hl hw hi hs1 hs2 v hv
        obtain ⟨w, hadj⟩ := walk_vert_has_adj hl hw hv
        apply hS_sub
        refine Finset.mem_filter.mpr ⟨T.mem_ballVertsFinset_of_adj x _ hadj ?_, hn'⟩
        exact le_trans (Complex.norm_le_abs_re_add_abs_im _) (by linarith [hn'.1, hn'.2])
      constructor
      · intro ω₁ ω₂ hEq
        constructor <;> rintro ⟨l, hl, hw, hc, hi, hs1, hs2⟩
        · exact ⟨l, hl, hw, fun v hv => by rw [← hEq v (hwalk_V l hl hw (hnear_rect hl hw hsubL hsubR hi hs1 hs2) v hv)]; exact hc v hv, hi, hs1, hs2⟩
        · exact ⟨l, hl, hw, fun v hv => by rw [hEq v (hwalk_V l hl hw (hnear_rect hl hw hsubL hsubR hi hs1 hs2) v hv)]; exact hc v hv, hi, hs1, hs2⟩
      · intro ω₁ ω₂ hEq
        constructor <;> rintro ⟨l, hl, hw, hc, hi, hs1, hs2⟩
        · exact ⟨l, hl, hw, fun v hv => by rw [← hEq v (hwalk_V l hl hw (hnear_rect hl hw hsubB hsubT hi hs1 hs2) v hv)]; exact hc v hv, hi, hs1, hs2⟩
        · exact ⟨l, hl, hw, fun v hv => by rw [hEq v (hwalk_V l hl hw (hnear_rect hl hw hsubB hsubT hi hs1 hs2) v hv)]; exact hc v hv, hi, hs1, hs2⟩
    have hS12_rad : ∀ v ∈ S₁ ∪ S₂, ‖T.pos v‖ ≤ 40 * m := fun v hv => by
      rcases Finset.mem_union.mp hv with h1 | h2
      · have hb := hS₁_box v h1; exact le_trans (Complex.norm_le_abs_re_add_abs_im _) (by linarith)
      · have hb := hS₂_box v h2; exact le_trans (Complex.norm_le_abs_re_add_abs_im _) (by linarith)
    intro ω₁ ω₂ hEq
    refine and_congr ?_ ?_
    · simp only [E₁, Set.mem_iInter]
      refine forall_congr' fun i => ?_
      fin_cases i <;> simp only [B]
      · exact (hdep_cross true pB1 (6.2 * m) n (by positivity) (by positivity) (S₁ ∪ S₂)
          (Finset.Subset.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)) Finset.subset_union_left) hS12_rad).1 ω₁ ω₂ hEq
      · exact (hdep_cross true pT1 (6.2 * m) n (by positivity) (by positivity) (S₁ ∪ S₂)
          (Finset.Subset.trans (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)) Finset.subset_union_left) hS12_rad).1 ω₁ ω₂ hEq
      · exact (hdep_cross true pL1 m (6.2 * n) (by positivity) (by positivity) (S₁ ∪ S₂)
          (Finset.Subset.trans (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_left) hS12_rad).2 ω₁ ω₂ hEq
      · exact (hdep_cross true pR1 m (6.2 * n) (by positivity) (by positivity) (S₁ ∪ S₂)
          (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) hS12_rad).2 ω₁ ω₂ hEq
    · simp only [E₂, Set.mem_iInter]
      refine forall_congr' fun i => ?_
      fin_cases i <;> simp only [W]
      · exact (hdep_cross false pB2 (12.2 * m) n (by positivity) (by positivity) (S₁ ∪ S₂)
          (Finset.Subset.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)) Finset.subset_union_right) hS12_rad).1 ω₁ ω₂ hEq
      · exact (hdep_cross false pT2 (12.2 * m) n (by positivity) (by positivity) (S₁ ∪ S₂)
          (Finset.Subset.trans (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)) Finset.subset_union_right) hS12_rad).1 ω₁ ω₂ hEq
      · exact (hdep_cross false pL2 m (12.2 * n) (by positivity) (by positivity) (S₁ ∪ S₂)
          (Finset.Subset.trans (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right) hS12_rad).2 ω₁ ω₂ hEq
      · exact (hdep_cross false pR2 m (12.2 * n) (by positivity) (by positivity) (S₁ ∪ S₂)
          (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right) hS12_rad).2 ω₁ ω₂ hEq
  have hprob_sph := critMeasure_eq_uniform_sphere T T_sph ιV S_act (E₁ ∩ E₂) hE12_dep_act hinj
    (fun u hu => (hV_in_iff u).mp (Finset.mem_inter.mp hu).2)
  refine bounded_aspect_ratio_conclusion hc0 hn_pos hnm (by positivity) (by positivity)
    hprob_E ?_ hbessel
  intro hbig
  rw [hprob_sph]
  have hsum_lower :
      ((Finset.univ.filter fun ω : T_sph.V → Bool =>
          (fun u : T.V => if h : ∃ v : T_sph.V, ιV v = some u then ω h.choose else false) ∈ E₁ ∩ E₂).card : ℝ) * (m / 2) ^ 2 ≤
      ∑ ω : T_sph.V → Bool, ∑ lam ∈ T_sph.labelsOf ω, ‖T_sph.Vfield P f ω lam‖ ^ 2 := by
    calc ((Finset.univ.filter fun ω : T_sph.V → Bool =>
            (fun u : T.V => if h : ∃ v : T_sph.V, ιV v = some u then ω h.choose else false) ∈ E₁ ∩ E₂).card : ℝ) * (m / 2) ^ 2
        = ∑ _ω ∈ Finset.univ.filter (fun ω : T_sph.V → Bool =>
            (fun u : T.V => if h : ∃ v : T_sph.V, ιV v = some u then ω h.choose else false) ∈ E₁ ∩ E₂), (m / 2) ^ 2 := by simp
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : T_sph.V → Bool =>
            (fun u : T.V => if h : ∃ v : T_sph.V, ιV v = some u then ω h.choose else false) ∈ E₁ ∩ E₂),
            ∑ lam ∈ T_sph.labelsOf ω, ‖T_sph.Vfield P f ω lam‖ ^ 2 := by
          refine Finset.sum_le_sum fun ω hω => ?_
          obtain ⟨lam, hlam, hge⟩ := hpointwise ω (Finset.mem_filter.mp hω).2
          have hge2 : m / 2 ≤ ‖T_sph.Vfield P f ω lam‖ := by linarith
          have hsq : (m / 2) ^ 2 ≤ ‖T_sph.Vfield P f ω lam‖ ^ 2 :=
            pow_le_pow_left₀ (by linarith) hge2 2
          exact le_trans hsq (Finset.single_le_sum (f := fun l => ‖T_sph.Vfield P f ω l‖ ^ 2)
            (fun _ _ => sq_nonneg _) hlam)
      _ ≤ ∑ ω : T_sph.V → Bool, ∑ lam ∈ T_sph.labelsOf ω, ‖T_sph.Vfield P f ω lam‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hsum_lower (show (0 : ℝ) ≤ 1 / (2 ^ Fintype.card T_sph.V : ℝ) by positivity)
  have hcard_eq : ∀ (d₁ d₂ : DecidablePred fun ω : T_sph.V → Bool =>
      (fun u : T.V => if h : ∃ v : T_sph.V, ιV v = some u then ω h.choose else false) ∈ E₁ ∩ E₂),
      (@Finset.filter _ _ d₁ Finset.univ).card = (@Finset.filter _ _ d₂ Finset.univ).card := by
    intro d₁ d₂; congr 1; ext ω; simp
  rw [mul_assoc]
  refine le_trans ?_ hmul
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast le_of_eq (hcard_eq _ _)

/-! ### 4. Full Lemma 2.12 and Theorem 2.13 (`AllScalesRSWStatement`) from `BollobasRiordanLR` -/

/-- **Lemma 2.12 (`lem:bounded-aspect-ratio`)**:
From `BollobasRiordanLR T`, for every sufficiently large area `A ≥ A₀`, there exist `m, n, θ` with
`100 (dMax + dLambda) ≤ n ≤ m`, `m / n ≤ C₀`, `m * n = A`, `0 ≤ θ < π`, and both `20 m × n`
horizontal and `m × 20 n` vertical crossing probabilities `≥ c`. -/
theorem bounded_aspect_ratio_of_br (T : PeriodicTriangulation) (hBR : BollobasRiordanLR T) :
    ∃ (c C₀ A₀ : ℝ), 0 < c ∧ c ≤ 1 ∧ 1 ≤ C₀ ∧ 0 < A₀ ∧
      ∀ A : ℝ, A₀ ≤ A →
        ∃ m n θ : ℝ,
          100 * (T.dMax + T.dLambda) ≤ n ∧ n ≤ m ∧ m / n ≤ C₀ ∧ m * n = A ∧
          0 ≤ θ ∧ θ < Real.pi ∧
          c ≤ hProb T PeriodicTriangulation.halfParam θ (20 * m) n ∧
          c ≤ vProb T PeriodicTriangulation.halfParam θ m (20 * n) := by
  obtain ⟨c_raw, hc_raw, hLR⟩ := br_large_rectangles T hBR
  let c : ℝ := min c_raw 1
  have hc0 : 0 < c := lt_min hc_raw zero_lt_one
  have hc1 : c ≤ 1 := min_le_right _ _
  have hc_le : c ≤ c_raw := min_le_left _ _
  obtain ⟨A₀, hA₀, hA⟩ := hLR (100 * (T.dMax + T.dLambda)) (le_refl _)
  let C₀ : ℝ := max (2 * (56 * T.dMax ^ 2 / T.aMin))
                    (max (4 * (84 * T.dMax ^ 2 / T.aMin) / c ^ 8) 1)
  have hC₀ : 1 ≤ C₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨c, C₀, A₀, hc0, hc1, hC₀, hA₀, ?_⟩
  intro A hAA₀
  obtain ⟨m, n, θ, hmL, hnL, hprod, hθ0, hθpi, hH, hV⟩ := hA A hAA₀
  have hH' : c ≤ hProb T PeriodicTriangulation.halfParam θ (20 * m) n := le_trans hc_le hH
  have hV' : c ≤ vProb T PeriodicTriangulation.halfParam θ m (20 * n) := le_trans hc_le hV
  by_cases hnm : n ≤ m
  · let T' := T.rotate (-θ)
    have haspect := bounded_aspect_ratio_axis_aligned T' hc0 hc1
      (by rw [T.rotate_dMax, T.rotate_dLambda]; exact hnL) hnm
      (by rw [T.rotate_hProb]; exact hH')
      (by rw [T.rotate_vProb]; exact hV')
    rw [T.rotate_dMax, T.rotate_aMin] at haspect
    exact ⟨m, n, θ, hnL, hnm, haspect, hprod, hθ0, hθpi, hH', hV'⟩
  · -- `m < n`: swap `(m', n') = (n, m)` and shift `θ` by `± π / 2` to stay in `[0, π)`!
    have hmn : m ≤ n := le_of_lt (not_le.mp hnm)
    let θ' : ℝ := if θ < Real.pi / 2 then θ + Real.pi / 2 else θ - Real.pi / 2
    have hθ'0 : 0 ≤ θ' := by
      simp only [θ']; split_ifs with h <;> linarith [Real.pi_pos]
    have hθ'pi : θ' < Real.pi := by
      simp only [θ']; split_ifs with h <;> linarith [Real.pi_pos]
    have hH_swap : c ≤ hProb T PeriodicTriangulation.halfParam θ' (20 * n) m := by
      unfold hProb
      have heq : horizBlackCross T θ' 0 (20 * n) m = vertBlackCross T θ 0 m (20 * n) := by
        rw [vertBlackCross_eq_horizBlackCross_rot]
        simp only [θ']
        split_ifs with h
        · rfl
        · have hpi : θ + Real.pi / 2 = (θ - Real.pi / 2) + Real.pi := by ring
          rw [hpi, horizBlackCross_add_pi]
      rw [heq]; exact hV'
    have hV_swap : c ≤ vProb T PeriodicTriangulation.halfParam θ' n (20 * m) := by
      unfold vProb
      have heq : vertBlackCross T θ' 0 n (20 * m) = horizBlackCross T θ 0 (20 * m) n := by
        rw [vertBlackCross_eq_horizBlackCross_rot]
        simp only [θ']
        split_ifs with h
        · have hpi : θ + Real.pi / 2 + Real.pi / 2 = θ + Real.pi := by ring
          rw [hpi, horizBlackCross_add_pi]
        · have h0 : θ - Real.pi / 2 + Real.pi / 2 = θ := by ring
          rw [h0]
      rw [heq]; exact hH'
    let T' := T.rotate (-θ')
    have haspect := bounded_aspect_ratio_axis_aligned T' hc0 hc1
      (by rw [T.rotate_dMax, T.rotate_dLambda]; exact hmL) hmn
      (by rw [T.rotate_hProb]; exact hH_swap)
      (by rw [T.rotate_vProb]; exact hV_swap)
    rw [T.rotate_dMax, T.rotate_aMin] at haspect
    exact ⟨n, m, θ', hmL, hmn, haspect, by linarith, hθ'0, hθ'pi, hH_swap, hV_swap⟩

/-- **Theorem 2.13 / Theorem 1.1(1) (`thm:all-scales-rsw`)**:
Every periodic planar triangulation `T` satisfying `BollobasRiordanLR T` satisfies
`AllScalesRSWStatement T` (all-scales Euclidean RSW box-crossing bounds in every orientation and
aspect ratio, plus uniform annulus-circuit lower bounds). -/
theorem all_scales_rsw_of_br (T : PeriodicTriangulation) (hBR : BollobasRiordanLR T) :
    ∃ (cRSW r₀ : ℝ → ℝ) (c_circ : ℝ),
      (∀ ρ : ℝ, 0 < ρ → 0 < cRSW ρ ∧ cRSW ρ ≤ 1 / 2) ∧
      (∀ ρ : ℝ, 0 < ρ → 10 * (T.dMax + T.dLambda) ≤ r₀ ρ) ∧
      (∀ (ρ θ r : ℝ) (x : ℂ), 0 < ρ → r₀ ρ ≤ r →
        cRSW ρ ≤ (T.critMeasure).real (horizBlackCross T θ x (ρ * r) r) ∧
        (T.critMeasure).real (horizBlackCross T θ x (ρ * r) r) ≤ 1 - cRSW (1 / ρ) ∧
        cRSW ρ ≤ (T.critMeasure).real (horizWhiteCross T θ x (ρ * r) r) ∧
        (T.critMeasure).real (horizWhiteCross T θ x (ρ * r) r) ≤ 1 - cRSW (1 / ρ) ∧
        cRSW ρ ≤ (T.critMeasure).real (vertBlackCross T θ x r (ρ * r)) ∧
        (T.critMeasure).real (vertBlackCross T θ x r (ρ * r)) ≤ 1 - cRSW (1 / ρ) ∧
        cRSW ρ ≤ (T.critMeasure).real (vertWhiteCross T θ x r (ρ * r)) ∧
        (T.critMeasure).real (vertWhiteCross T θ x r (ρ * r)) ≤ 1 - cRSW (1 / ρ)) ∧
      0 < c_circ ∧ c_circ < 1 ∧
      ∀ (b : Bool) (x : ℂ) (r : ℝ), 3 * r₀ 7 ≤ r →
        c_circ ≤ (T.critMeasure).real (AnnulusCircuitEvent T b x r (2 * r)) :=
  all_scales_rsw_of_bounded_aspect_ratio T (bounded_aspect_ratio_of_br T hBR)

/-! ### 5. Proposition 2.14(1): Polynomial One-Arm Decay (`OneArmDecayStatement`) -/

/-- **Proposition 2.14(1) (`prop:inf-vol-bessel`, one-arm polynomial decay)**:
From `AllScalesRSWStatement T`, there exist `c₁, C > 0` such that
`α₁(r, R) ≤ C (r / R)^{c₁}` for both black and white arms and all `1 ≤ r ≤ R`. -/
theorem one_arm_decay_of_rsw (T : PeriodicTriangulation)
    (hRSW : ∃ (cRSW r₀ : ℝ → ℝ) (c_circ : ℝ),
      (∀ ρ : ℝ, 0 < ρ → 0 < cRSW ρ ∧ cRSW ρ ≤ 1 / 2) ∧
      (∀ ρ : ℝ, 0 < ρ → 10 * (T.dMax + T.dLambda) ≤ r₀ ρ) ∧
      (∀ (ρ θ r : ℝ) (x : ℂ), 0 < ρ → r₀ ρ ≤ r →
        cRSW ρ ≤ (T.critMeasure).real (horizBlackCross T θ x (ρ * r) r) ∧
        (T.critMeasure).real (horizBlackCross T θ x (ρ * r) r) ≤ 1 - cRSW (1 / ρ) ∧
        cRSW ρ ≤ (T.critMeasure).real (horizWhiteCross T θ x (ρ * r) r) ∧
        (T.critMeasure).real (horizWhiteCross T θ x (ρ * r) r) ≤ 1 - cRSW (1 / ρ) ∧
        cRSW ρ ≤ (T.critMeasure).real (vertBlackCross T θ x r (ρ * r)) ∧
        (T.critMeasure).real (vertBlackCross T θ x r (ρ * r)) ≤ 1 - cRSW (1 / ρ) ∧
        cRSW ρ ≤ (T.critMeasure).real (vertWhiteCross T θ x r (ρ * r)) ∧
        (T.critMeasure).real (vertWhiteCross T θ x r (ρ * r)) ≤ 1 - cRSW (1 / ρ)) ∧
      0 < c_circ ∧ c_circ < 1 ∧
      ∀ (b : Bool) (x : ℂ) (r : ℝ), 3 * r₀ 7 ≤ r →
        c_circ ≤ (T.critMeasure).real (AnnulusCircuitEvent T b x r (2 * r))) :
    ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧
      ∀ (c : Bool) {r R : ℝ}, 1 ≤ r → r ≤ R →
        alphaArm T PeriodicTriangulation.halfParam (fun _ : Fin 1 => c) r R ≤
          C * (r / R) ^ c₁ := by
  rcases hRSW with ⟨_, r₀, c_circ, _, _, _, hc0, hc1, hcirc⟩
  exact one_arm_decay_from_annulus_circuits T hc0 hc1 (le_max_left 1 (3 * r₀ 7))
    (fun b x r hr => hcirc b x r (le_trans (le_max_right 1 (3 * r₀ 7)) hr))

/-- **Proposition 2.14(1) (`OneArmDecayStatement`) directly from `BollobasRiordanLR T`**. -/
theorem one_arm_decay_of_br (T : PeriodicTriangulation) (hBR : BollobasRiordanLR T) :
    ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧
      ∀ (c : Bool) {r R : ℝ}, 1 ≤ r → r ≤ R →
        alphaArm T PeriodicTriangulation.halfParam (fun _ : Fin 1 => c) r R ≤
          C * (r / R) ^ c₁ :=
  one_arm_decay_of_rsw T (all_scales_rsw_of_br T hBR)

end PercolationRSW
