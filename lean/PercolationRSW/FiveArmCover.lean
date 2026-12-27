-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ArmCorridors
public import PercolationRSW.ArmLanding
public import PercolationRSW.ArmsAndPlugs
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# The covering argument for the bulk lower bound in Proposition 2.17

The switching site is random. Cover its possible locations by deterministic
disks, then use bulk extendability at each fixed center. The path arguments
below distinguish the order of the original endpoints from the order of
vertices obtained by cutting paths on a different circle.
-/

namespace PercolationRSW.FiveArmCover

open MeasureTheory

variable {T : PeriodicTriangulation} {p : unitInterval} {r R : ℝ}

/-! ## A square grid covering all possible switching sites -/

/-- Cover the disk of radius `3R/4` by disks of radius `r/2`. The mesh is
`r/2` in each coordinate. Even corners of grid cells are strictly covered. -/
theorem exists_disk_cover (hr : 0 < r) (hrR : r ≤ R) :
    ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ 16 * (R / r) ^ 2 ∧
      ∃ y : Fin M → ℂ, openDisk 0 (3 * R / 4) ⊆ ⋃ i, openDisk (y i) (r / 2) := by
  have hR := hr.trans_le hrR
  let m := ⌊3 * R / r⌋₊
  have hm : (m : ℝ) ≤ 3 * R / r := Nat.floor_le (by positivity)
  have hm' : (m : ℝ) + 1 ≤ 4 * (R / r) := by
    linarith [show 1 ≤ R / r from (le_div_iff₀ hr).mpr (by linarith),
      show 3 * R / r = 3 * (R / r) by ring]
  let coord (i : Fin (m + 1)) : ℝ := i.val * (r / 2) - 3 * R / 4 + r / 4
  have approx (a : ℝ) (ha : |a| < 3 * R / 4) :
      ∃ i : Fin (m + 1), |a - coord i| ≤ r / 4 := by
    let t := (a + 3 * R / 4) / (r / 2)
    have ht : 0 ≤ t := div_nonneg (by linarith [(abs_lt.mp ha).1]) (by positivity)
    have ht' : t ≤ 3 * R / r := by
      dsimp [t]
      field_simp
      linarith [(abs_lt.mp ha).2]
    have hlo : (⌊t⌋₊ : ℝ) * (r / 2) ≤ a + 3 * R / 4 :=
      (le_div_iff₀ (half_pos hr)).mp (Nat.floor_le ht)
    have hhi := (div_lt_iff₀ (half_pos hr)).mp (Nat.lt_floor_add_one t)
    refine ⟨⟨⌊t⌋₊, Nat.lt_succ_of_le (Nat.floor_mono ht')⟩, ?_⟩
    dsimp [coord]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let e : Fin ((m + 1) * (m + 1)) ≃ Fin (m + 1) × Fin (m + 1) := finProdFinEquiv.symm
  let y (i) : ℂ := ⟨coord (e i).1, coord (e i).2⟩
  refine ⟨(m + 1) * (m + 1), by positivity, ?_, y, ?_⟩
  · push_cast
    calc
      _ ≤ (4 * (R / r)) * (4 * (R / r)) := by gcongr
      _ = _ := by ring
  · intro z hz
    change ‖z - 0‖ < 3 * R / 4 at hz
    rw [sub_zero] at hz
    obtain ⟨i, hi⟩ := approx z.re ((Complex.abs_re_le_norm z).trans_lt hz)
    obtain ⟨j, hj⟩ := approx z.im ((Complex.abs_im_le_norm z).trans_lt hz)
    refine Set.mem_iUnion.mpr ⟨e.symm (i, j), ?_⟩
    change ‖z - y (e.symm (i, j))‖ < r / 2
    have hs : ‖z - y (e.symm (i, j))‖ ^ 2 < (r / 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [y, e.apply_symm_apply, Complex.sub_re, Complex.sub_im]
      nlinarith [sq_le_sq.mpr (hi.trans (le_abs_self _)),
        sq_le_sq.mpr (hj.trans (le_abs_self _))]
    nlinarith

/-! ## From the local events to the supremum over centers -/

variable {r₀ L₀ c c₀ : ℝ}

/-- Only the lower inequality in bulk extendability, Proposition 2.16(2),
is used. We keep the scale thresholds of that proposition. -/
def Extends (T : PeriodicTriangulation) (p : unitInterval) (r₀ L₀ c : ℝ) : Prop :=
  ∀ (x : ℂ) (s S : ℝ), 2 * r₀ ≤ s → 2 * s ≤ S → 2 * S ≤ L₀ →
    c * (T.percMeasure p).real (armEvent T word5Poly x s S) ≤
      (T.percMeasure p).real (armEvent T word5Poly x (s / 2) (2 * S))

/-- Three doublings suffice. After each doubling increase the inner
radius back to `r`, preserving the actual outer vertices. -/
theorem extend_to_alpha (hext : Extends T p r₀ L₀ c) (hc : 0 < c)
    (hr : 0 < r) (hr₀ : 2 * r₀ ≤ r) (hscale : 40 * r ≤ R) (hL : R ≤ L₀) (x : ℂ) :
    (T.percMeasure p).real (armEvent T word5Poly x r (R / 8)) ≤
      (c ^ 3)⁻¹ * alphaArm T p word5Poly r R := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure
    infer_instance
  let P (s : ℝ) := (T.percMeasure p).real (armEvent T word5Poly x r s)
  have step (s : ℝ) (hs : 2 * r ≤ s) (hs' : 2 * s ≤ L₀) : c * P s ≤ P (2 * s) :=
    (hext x r s hr₀ hs hs').trans
      (measureReal_mono (armEvent_mono_inner (by linarith : r / 2 ≤ r)))
  have h₁ := step (R / 8) (by linarith) (by linarith)
  have h₂ := step (R / 4) (by linarith) (by linarith)
  have h₃ := step (R / 2) (by linarith) (by linarith)
  rw [show 2 * (R / 8) = R / 4 by ring] at h₁
  rw [show 2 * (R / 4) = R / 2 by ring] at h₂
  rw [show 2 * (R / 2) = R by ring] at h₃
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < c ^ 3)]
  calc
    _ = c * (c * (c * P (R / 8))) := by dsimp [P]; ring
    _ ≤ c * (c * P (R / 4)) := by gcongr
    _ ≤ c * P (R / 2) := by gcongr
    _ ≤ P R := h₃
    _ ≤ alphaArm T p word5Poly r R := by
      rw [alphaArm, ite_eq_right (by linarith : ¬ R ≤ r)]
      have hb : BddAbove (Set.range fun y : ℂ =>
          (T.percMeasure p).real (armEvent T word5Poly y r R)) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨y, rfl⟩
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      exact le_ciSup hb x

/-- The probabilistic step, for any event whose witnesses work at every
center within `r/2` of a single random point. No independence is required. -/
theorem lower_of_localization (hext : Extends T p r₀ L₀ c) (hc : 0 < c)
    (hr : 0 < r) (hr₀ : 2 * r₀ ≤ r) (hscale : 40 * r ≤ R) (hL : R ≤ L₀)
    {E : Set (T.V → Bool)} (hc₀ : 0 < c₀) (hE : c₀ ≤ (T.percMeasure p).real E)
    (hloc : ∀ ω ∈ E, ∃ z ∈ openDisk 0 (3 * R / 4),
      ∀ y : ℂ, ‖z - y‖ < r / 2 → ω ∈ armEvent T word5Poly y r (R / 8)) :
    c₀ * c ^ 3 / 16 * (r / R) ^ 2 ≤ alphaArm T p word5Poly r R := by
  have hR : 0 < R := by linarith
  obtain ⟨M, hM, hsize, y, hcover⟩ := exists_disk_cover hr (by linarith : r ≤ R)
  let B (i : Fin M) := armEvent T word5Poly (y i) r (R / 8)
  have hsub : E ⊆ ⋃ i, B i := by
    intro ω hω
    obtain ⟨z, hz, ha⟩ := hloc ω hω
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hz)
    exact Set.mem_iUnion.mpr ⟨i, ha (y i) hi⟩
  have hm : 0 < (M : ℝ) := by positivity
  refine le_trans ?_ (arm_lower_of_union_cover T p hM
    (by positivity : 0 < (c ^ 3)⁻¹) B hE hsub
    (fun i => extend_to_alpha hext hc hr hr₀ hscale hL (y i)))
  calc
    _ = c₀ / ((c ^ 3)⁻¹ * (16 * (R / r) ^ 2)) := by field_simp
    _ ≤ _ := by gcongr

/-! ## Angular order under perturbations

The rays are compared relative to one of the five moving rays. Their relative
angles stay continuous as long as two rays cannot coincide. This allows an
endpoint to cross angle zero, in which case we rotate the labels.
-/

open Real (pi)

private theorem angle_bounds (z : ℂ) : 0 ≤ posAngle z ∧ posAngle z < 2 * pi := by
  unfold posAngle
  split <;> constructor <;> linarith [z.arg_le_pi, z.neg_pi_lt_arg, Real.pi_pos]

private theorem coe_angle (z : ℂ) : (posAngle z : Real.Angle) = z.arg := by
  unfold posAngle
  split <;> simp [Real.Angle.coe_add, Real.Angle.coe_two_pi]

private theorem angle_unique {x y : ℝ} (hx : 0 ≤ x ∧ x < 2 * pi) (hy : 0 ≤ y ∧ y < 2 * pi)
    (he : (x : Real.Angle) = y) : x = y := by
  have h : ((pi - x : ℝ) : Real.Angle) = ((pi - y : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub, Real.Angle.coe_sub, he]
  have h' := congrArg Real.Angle.toReal h
  rw [Real.Angle.toReal_coe_eq_self_iff.mpr (by constructor <;> linarith [hx.1, hx.2]),
    Real.Angle.toReal_coe_eq_self_iff.mpr (by constructor <;> linarith [hy.1, hy.2])] at h'
  linarith

private theorem angle_div {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    posAngle (z / w) = posAngle z - posAngle w +
      if posAngle z < posAngle w then 2 * pi else 0 := by
  refine angle_unique (angle_bounds _) ?_ ?_
  · obtain ⟨hz₁, hz₂⟩ := angle_bounds z
    obtain ⟨hw₁, hw₂⟩ := angle_bounds w
    split <;> constructor <;> linarith
  · rw [coe_angle, Complex.arg_div_coe_angle hz hw, Real.Angle.coe_add, Real.Angle.coe_sub,
      coe_angle, coe_angle]
    split <;> simp [Real.Angle.coe_two_pi]

private theorem arg_eq_of_angle_eq {z w : ℂ} (he : posAngle z = posAngle w) :
    z.arg = w.arg := by
  have h := congrArg (fun x : ℝ => (x : Real.Angle)) he
  change (posAngle z : Real.Angle) = posAngle w at h
  rw [coe_angle, coe_angle] at h
  have h' := congrArg Real.Angle.toReal h
  rwa [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr z.arg_mem_Ioc,
    Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr w.arg_mem_Ioc] at h'

private theorem continuousOn_angle {X : Type*} [TopologicalSpace X] {s : Set X} {f : X → ℂ}
    (hf : ContinuousOn f s) (h : ∀ x ∈ s, posAngle (f x) ≠ 0) :
    ContinuousOn (fun x => posAngle (f x)) s := by
  have hslit (x) (hx : x ∈ s) : -(f x) ∈ Complex.slitPlane := by
    by_cases hi : (f x).im = 0
    · left
      rw [Complex.neg_re, neg_pos]
      by_contra! hre
      apply h x hx
      simp [posAngle, Complex.arg_eq_zero_iff.mpr ⟨hre, hi⟩]
    · right
      simpa using hi
  have harg := Complex.continuousOn_arg.comp hf.neg (show Set.MapsTo (fun x => -f x) s
    Complex.slitPlane from fun _ hx => hslit _ hx)
  refine (harg.add (continuousOn_const (c := pi))).congr ?_
  intro x hx
  change posAngle (f x) = Complex.arg (-(f x)) + pi
  unfold posAngle
  split
  · rename_i hx'
    have hi := Complex.arg_nonneg_iff.mp hx'
    have he : Complex.arg (-(f x)) = (f x).arg - pi := by
      apply Complex.arg_neg_eq_arg_sub_pi_iff.mpr
      rcases hi.eq_or_lt with hi | hi
      · refine Or.inr ⟨hi.symm, ?_⟩
        by_contra! hre
        apply h x hx
        simp [posAngle, Complex.arg_eq_zero_iff.mpr ⟨hre, hi.symm⟩]
      · exact Or.inl hi
    linarith
  · rename_i hx'
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (Complex.arg_neg_iff.mp (lt_of_not_ge hx'))]
    ring

/-- No two rays can coincide while both points move by less than `d`.
The radial difference term allows endpoints on slightly different circles. -/
theorem angle_ne_of_separation {a b z w : ℂ} {d : ℝ}
    (hgap : 4 * d + |‖a‖ - ‖b‖| ≤ ‖a - b‖)
    (hz : ‖z - a‖ < d) (hw : ‖w - b‖ < d) :
    posAngle z ≠ posAngle w := by
  intro he
  have he' := arg_eq_of_angle_eq he
  have heq : ‖z - w‖ = |‖z‖ - ‖w‖| := by
    have hs := Complex.norm_sub_sq_eq_norm_sub_norm_sq_add z w
    rw [he', sub_self, zero_div, Real.sin_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero] at hs
    nlinarith [sq_abs (‖z‖ - ‖w‖), norm_nonneg (z - w), abs_nonneg (‖z‖ - ‖w‖)]
  have hza := abs_lt.mp ((abs_norm_sub_norm_le z a).trans_lt hz)
  have hwb := abs_lt.mp ((abs_norm_sub_norm_le w b).trans_lt hw)
  have hzw : ‖z - w‖ < 2 * d + |‖a‖ - ‖b‖| := by
    rw [heq]
    exact abs_lt.mpr ⟨by linarith [neg_le_abs (‖a‖ - ‖b‖)],
      by linarith [le_abs_self (‖a‖ - ‖b‖)]⟩
  have h₁ := dist_triangle a z b
  have h₂ := dist_triangle z w b
  rw [norm_sub_rev] at hz
  simp only [dist_eq_norm] at h₁ h₂
  linarith

private theorem order_from_ray {a : Fin 5 → ℂ} (hn : ∀ i, a i ≠ 0)
    (ho : StrictMono fun i => posAngle (a i)) (k : Fin 5) :
    StrictMono fun i : Fin 5 => posAngle (a (i + k) / a k) := by
  intro i j hij
  dsimp only
  rw [angle_div (hn _) (hn _), angle_div (hn _) (hn _)]
  have h₁ : posAngle (a (i + k)) < posAngle (a k) ↔ i + k < k := ho.lt_iff_lt
  have h₂ : posAngle (a (j + k)) < posAngle (a k) ↔ j + k < k := ho.lt_iff_lt
  simp only [h₁, h₂]
  have hval : (i + k).val = (i.val + k.val) % 5 := Fin.val_add _ _
  have hval' : (j + k).val = (j.val + k.val) % 5 := Fin.val_add _ _
  split <;> split
  · linarith [show posAngle (a (i + k)) < posAngle (a (j + k)) from ho (by omega)]
  · omega
  · linarith [(angle_bounds (a (i + k))).2, (angle_bounds (a (j + k))).1]
  · linarith [show posAngle (a (i + k)) < posAngle (a (j + k)) from ho (by omega)]

/-- A deformation with distinct rays preserves cyclic order. The conclusion
uses a shift, so none of the rays need to avoid the positive real axis. -/
theorem cyclic_of_preconnected {U : Set (Fin 5 → ℂ)} (hU : IsPreconnected U)
    (hn : ∀ z ∈ U, ∀ i, z i ≠ 0)
    (hi : ∀ z ∈ U, Function.Injective fun i => posAngle (z i))
    {a b : Fin 5 → ℂ} (ha : a ∈ U) (hb : b ∈ U)
    (ho : StrictMono fun i => posAngle (a i)) :
    ∃ k : Fin 5, StrictMono fun i : Fin 5 => posAngle (b (i + k)) := by
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (fun i => posAngle (b i))
    Finset.univ_nonempty
  let f (i : Fin 5) (z : Fin 5 → ℂ) := posAngle (z i / z k)
  have hinj (z) (hz : z ∈ U) {i j} (he : f i z = f j z) : i = j := by
    have h : (posAngle (z i / z k) : Real.Angle) = posAngle (z j / z k) :=
      congrArg (fun t : ℝ => (t : Real.Angle)) he
    rw [coe_angle, coe_angle, Complex.arg_div_coe_angle (hn z hz i) (hn z hz k),
      Complex.arg_div_coe_angle (hn z hz j) (hn z hz k)] at h
    apply hi z hz
    refine angle_unique (angle_bounds _) (angle_bounds _) ?_
    rw [coe_angle, coe_angle]
    exact sub_left_inj.mp h
  have hzero (z) (hz : z ∈ U) : f k z = 0 := by
    simp [f, div_self (hn z hz k), posAngle]
  have hcont (i : Fin 5) : ContinuousOn (f i) U := by
    by_cases hik : i = k
    · subst i
      exact (continuousOn_const (c := (0 : ℝ))).congr (fun z hz => hzero z hz)
    refine continuousOn_angle ((continuous_apply i).continuousOn.div
      (continuous_apply k).continuousOn (fun z hz => hn z hz k)) ?_
    exact fun z hz he => hik (hinj z hz (he.trans (hzero z hz).symm))
  have hb' (i : Fin 5) : f i b = posAngle (b i) - posAngle (b k) := by
    dsimp [f]
    rw [angle_div (hn b hb i) (hn b hb k), ite_eq_right (not_lt_of_ge (hk i (Finset.mem_univ i))),
      add_zero]
  refine ⟨k, ?_⟩
  intro i j hij
  have hlt : f (i + k) a < f (j + k) a := order_from_ray (hn a ha) ho k hij
  have hlt' : f (i + k) b < f (j + k) b := by
    by_contra! hge
    obtain ⟨z, hz, he⟩ := hU.intermediate_value₂ ha hb (hcont _) (hcont _) hlt.le hge
    exact hij.ne (add_right_cancel (hinj z hz he))
  rw [hb', hb'] at hlt'
  exact (sub_lt_sub_iff_right _).mp hlt'

/-- A family of five sets of reference points. The sets can be singletons
or traces of terminal walks. Their open `d`-neighborhoods must be connected
and the Euclidean margins preclude collisions of rays. -/
structure Gates (A : Fin 5 → Set ℂ) (d : ℝ) : Prop where
  pos : 0 < d
  connected : ∀ i, IsPreconnected (⋃ z ∈ A i, Metric.ball z d)
  ordered : ∃ a : Fin 5 → ℂ, (∀ i, a i ∈ A i) ∧ StrictMono fun i => posAngle (a i)
  radial : ∀ i, ∀ z ∈ A i, d ≤ ‖z‖
  gap : ∀ i j, i ≠ j → ∀ z ∈ A i, ∀ w ∈ A j, 4 * d + |‖z‖ - ‖w‖| ≤ ‖z - w‖

/-- A single ordered sample suffices for every choice from the five
neighborhoods. -/
theorem Gates.cyclic {A : Fin 5 → Set ℂ} {d : ℝ} (g : Gates A d) {b : Fin 5 → ℂ}
    (hnear : ∀ i, ∃ u ∈ A i, ‖b i - u‖ < d) :
    ∃ k : Fin 5, StrictMono fun i : Fin 5 => posAngle (b (i + k)) := by
  let U : Set (Fin 5 → ℂ) := Set.univ.pi fun i => ⋃ z ∈ A i, Metric.ball z d
  have hU : IsPreconnected U := isPreconnected_univ_pi g.connected
  have hmem (z : Fin 5 → ℂ) : z ∈ U ↔ ∀ i, ∃ u ∈ A i, ‖z i - u‖ < d := by
    simp [U, Set.mem_pi, Metric.mem_ball, dist_eq_norm]
  obtain ⟨a, ha, ho⟩ := g.ordered
  have ha' : a ∈ U := (hmem a).mpr fun i => ⟨a i, ha i, by simpa using g.pos⟩
  refine cyclic_of_preconnected hU ?_ ?_ ha' ((hmem b).mpr hnear) ho
  · intro z hz i he
    obtain ⟨u, hu, h⟩ := (hmem z).mp hz i
    rw [he, zero_sub, norm_neg] at h
    exact h.not_ge (g.radial i u hu)
  · intro z hz i j he
    by_contra hij
    obtain ⟨u, hu, hu'⟩ := (hmem z).mp hz i
    obtain ⟨w, hw, hw'⟩ := (hmem z).mp hz j
    exact angle_ne_of_separation (g.gap i j hij u hu w hw) hu' hw' he

theorem Gates.singletons {a : Fin 5 → ℂ} {d : ℝ} (hd : 0 < d)
    (ho : StrictMono fun i => posAngle (a i)) (hn : ∀ i, d ≤ ‖a i‖)
    (hgap : ∀ i j, i ≠ j → 4 * d + |‖a i‖ - ‖a j‖| ≤ ‖a i - a j‖) :
    Gates (fun i => {a i}) d := by
  refine ⟨hd, ?_, ⟨a, fun _ => rfl, ho⟩, ?_, ?_⟩
  · intro i
    simpa using (convex_ball (a i) d).isPreconnected
  · simpa using hn
  · simpa using hgap

/-! ## Localizing the five walks

`x` is the center of a common outer disk and `s` bounds its displacement
from a prospective covering center. The switching site need not equal `x`.
-/

variable {ω : T.V → Bool} {v : T.V} {P : Fin 5 → Set T.V} {shift : Fin 5}
  {x y : ℂ} {S s : ℝ}

/-- Five walks from neighbors of the switching site to the exterior of the
common disk. They may repeat vertices within a walk. -/
structure Paths (T : PeriodicTriangulation) (ω : T.V → Bool) (v : T.V)
    (P : Fin 5 → Set T.V) (shift : Fin 5) (x : ℂ) (S s : ℝ) : Prop where
  disjoint : Pairwise fun i j => Disjoint (P i) (P j)
  walk : ∀ i, ∃ u w : T.V, T.G.Adj v u ∧ S + s ≤ ‖T.pos w - x‖ ∧
    ∃ l : T.G.Walk u w, ∀ b ∈ l.support, b ∈ P i ∧ ω b = word5Poly (i + shift)

/-- Geometry in the original coordinates. Each path in the indicated shell
stays within `d - s` of its reference set relative to `x`. -/
def Landings (T : PeriodicTriangulation) (P : Fin 5 → Set T.V) (x : ℂ) (S s : ℝ) : Prop :=
  ∃ (A : Fin 5 → Set ℂ) (d : ℝ), Gates A d ∧
    ∀ i, ∀ u ∈ P i, S - s - T.dMax ≤ ‖T.pos u - x‖ →
      ‖T.pos u - x‖ ≤ S + s + 2 * T.dMax → ∃ a ∈ A i, ‖T.pos u - x - a‖ ≤ d - s

/-- The special case of one small disk per path. -/
theorem Landings.of_points {a : Fin 5 → ℂ} {d : ℝ} (hd : 0 < d)
    (ho : StrictMono fun i => posAngle (a i)) (hn : ∀ i, d ≤ ‖a i‖)
    (hgap : ∀ i j, i ≠ j → 4 * d + |‖a i‖ - ‖a j‖| ≤ ‖a i - a j‖)
    (hgeom : ∀ i, ∀ u ∈ P i, S - s - T.dMax ≤ ‖T.pos u - x‖ →
      ‖T.pos u - x‖ ≤ S + s + 2 * T.dMax → ‖T.pos u - x - a i‖ ≤ d - s) :
    Landings T P x S s :=
  ⟨_, d, Gates.singletons hd ho hn hgap, fun i u hu hlo hhi =>
    ⟨a i, rfl, hgeom i u hu hlo hhi⟩⟩

private theorem connected_near_walk {u w : T.V} (l : T.G.Walk u w)
    (x : ℂ) (hs : T.dMax < s) :
    IsPreconnected (⋃ z ∈ l.support, Metric.ball (T.pos z - x) s) := by
  have hs' := T.dMax_pos.trans hs
  induction l with
  | nil =>
    simpa using (convex_ball (T.pos _ - x) s).isPreconnected
  | @cons u v w huv l ih =>
    rw [SimpleGraph.Walk.support_cons]
    have he : (⋃ z ∈ u :: l.support, Metric.ball (T.pos z - x) s) =
        Metric.ball (T.pos u - x) s ∪ (⋃ z ∈ l.support, Metric.ball (T.pos z - x) s) := by
      ext z
      simp
    rw [he]
    refine IsPreconnected.union (T.pos v - x) ?_ ?_ (convex_ball _ _).isPreconnected ih
    · rw [Metric.mem_ball, dist_eq_norm, sub_sub_sub_cancel_right]
      exact (T.edge_dist_le_dMax huv.symm).trans_lt hs
    · exact Set.mem_iUnion₂.mpr ⟨v, l.start_mem_support, Metric.mem_ball_self hs'⟩

/-- A second sufficient condition. For each arm, a terminal walk contains
all its sites in the shell. Only the original final vertices `w i` have
an order hypothesis. The walks may wander in the shell subject to the
Euclidean separation between different walks. -/
theorem Landings.of_tails {u w : Fin 5 → T.V} (l : ∀ i, T.G.Walk (u i) (w i))
    (hs : T.dMax < s) (ho : StrictMono fun i => posAngle (T.pos (w i) - x))
    (hn : ∀ i, ∀ z ∈ (l i).support, s ≤ ‖T.pos z - x‖)
    (hgap : ∀ i j, i ≠ j → ∀ z ∈ (l i).support, ∀ b ∈ (l j).support,
      4 * s + |‖T.pos z - x‖ - ‖T.pos b - x‖| ≤ ‖T.pos z - T.pos b‖)
    (htrace : ∀ i, ∀ z ∈ P i, S - s - T.dMax ≤ ‖T.pos z - x‖ →
      ‖T.pos z - x‖ ≤ S + s + 2 * T.dMax → z ∈ (l i).support) :
    Landings T P x S s := by
  let A (i : Fin 5) := (fun z => T.pos z - x) '' {z | z ∈ (l i).support}
  refine ⟨A, s, ⟨T.dMax_pos.trans hs, ?_, ⟨fun i => T.pos (w i) - x, ?_, ho⟩,
    ?_, ?_⟩, ?_⟩
  · intro i
    simpa [A, Set.biUnion_image] using connected_near_walk (l i) x hs
  · exact fun i => ⟨w i, (l i).end_mem_support, rfl⟩
  · rintro i _ ⟨z, hz, rfl⟩
    exact hn i z hz
  · rintro i j hij _ ⟨z, hz, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [sub_sub_sub_cancel_right]
    exact hgap i j hij z hz b hb
  · intro i z hz hlo hhi
    exact ⟨_, ⟨z, htrace i z hz hlo hhi, rfl⟩, by simp⟩

private theorem triangle (a b c : ℂ) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  simpa only [dist_eq_norm] using dist_triangle a b c

/-- Extract disjoint arms at the new center. This step uses no order. -/
theorem Paths.cut (h : Paths T ω v P shift x S s) (hd : 2 * T.dMax ≤ r) (hrS : r < S)
    (hv : ‖T.pos v - y‖ < r / 2) (hxy : ‖x - y‖ < s) :
    ∃ l : Fin 5 → List T.V,
      (∀ i, IsArmIn T Set.univ (word5Poly (i + shift)) y r S ω (l i)) ∧
      (∀ i, ∀ u ∈ l i, u ∈ P i) ∧
      (∀ i j, i ≠ j → ∀ u ∈ l i, u ∉ l j) := by
  have one (i : Fin 5) :
      ∃ m, IsArmIn T Set.univ (word5Poly (i + shift)) y r S ω m ∧ ∀ u ∈ m, u ∈ P i := by
    obtain ⟨u, w, hu, hw, l, hl⟩ := h.walk i
    have hu' : ‖T.pos u - y‖ < r := by
      linarith [triangle (T.pos u) (T.pos v) y, T.edge_dist_le_dMax hu.symm]
    have hw' : S ≤ ‖T.pos w - y‖ := by
      rw [norm_sub_rev] at hxy
      linarith [triangle (T.pos w) y x]
    obtain ⟨m, hm⟩ := exists_arm_of_monochromatic_walk T (T.pos '' P i)
      (word5Poly (i + shift)) y hrS ω l
      (fun b hb => ⟨(hl b hb).2, Set.mem_image_of_mem _ (hl b hb).1⟩) hu' hw'
    obtain ⟨hlen, hn, hw, hc, hi, ha, hb⟩ := hm
    refine ⟨m, ⟨hlen, hn, hw, fun b h' => ⟨(hc b h').1, trivial⟩, hi, ha, hb⟩, ?_⟩
    intro b hb
    obtain ⟨b', hb', he⟩ := (hc b hb).2
    exact T.pos_injective he ▸ hb'
  choose l ha hm using one
  exact ⟨l, ha, hm, fun i j hij u hu hu' =>
    Set.disjoint_left.mp (h.disjoint hij) (hm i u hu) (hm j u hu')⟩

/-- Transfer the order of the reference points to the actual outer vertices.
The edge errors here come from the two neighbor tests in `IsArmIn`. -/
theorem Landings.order (g : Landings T P x S s) (hrS : r ≤ S) (hxy : ‖x - y‖ < s)
    {l : Fin 5 → List T.V}
    (ha : ∀ i, IsArmIn T Set.univ (word5Poly (i + shift)) y r S ω (l i))
    (hm : ∀ i, ∀ u ∈ l i, u ∈ P i) :
    ∃ k : Fin 5, ∀ i j : Fin 5, i.val < j.val →
      ∀ u ∈ (l (i + k)).getLast?, ∀ w ∈ (l (j + k)).getLast?,
        posAngle (T.pos u - y) < posAngle (T.pos w - y) := by
  obtain ⟨A, d, gates, hgeom⟩ := g
  have hne (i : Fin 5) : l i ≠ [] := by
    obtain ⟨hlen, _⟩ := ha i
    exact List.ne_nil_of_length_pos (by omega)
  let endPt (i : Fin 5) := (l i).getLast (hne i)
  let b (i : Fin 5) := T.pos (endPt i) - y
  have hnear (i : Fin 5) : ∃ a ∈ A i, ‖b i - a‖ < d := by
    have hlast : endPt i ∈ (l i).getLast? := by
      simp [List.getLast?_eq_getLast_of_ne_nil (hne i), endPt]
    obtain ⟨_, hlo, hhi⟩ := (ha i).outer_bounds hrS hlast
    obtain ⟨a, ha, hu⟩ := hgeom i (endPt i) (hm i _ (List.getLast_mem (hne i)))
      (by linarith [triangle (T.pos (endPt i)) x y])
      (by linarith [triangle (T.pos (endPt i)) y x, norm_sub_rev y x])
    refine ⟨a, ha, ?_⟩
    have he : b i - a = (T.pos (endPt i) - x - a) + (x - y) := by
      dsimp [b]
      abel
    rw [he]
    exact (norm_add_le _ _).trans_lt (by linarith)
  obtain ⟨k, hk⟩ := gates.cyclic hnear
  refine ⟨k, ?_⟩
  intro i j hij u hu w hw
  obtain ⟨_, rfl⟩ := List.mem_getLast?_eq_getLast hu
  obtain ⟨_, rfl⟩ := List.mem_getLast?_eq_getLast hw
  exact hk (show i < j from hij)

/-- A single geometric witness works for every covering center close enough
to the site. Both cuts and the cyclic shift are derived here. -/
theorem Paths.mem_armEvent (h : Paths T ω v P shift x S s) (g : Landings T P x S s)
    (hd : 2 * T.dMax ≤ r) (hrS : r < S) (hv : ‖T.pos v - y‖ < r / 2)
    (hxy : ‖x - y‖ < s) : ω ∈ armEvent T word5Poly y r S := by
  obtain ⟨l, ha, hm, hdis⟩ := h.cut hd hrS hv hxy
  obtain ⟨k, hk⟩ := g.order hrS.le hxy ha hm
  refine ⟨fun i => l (i + k), k + shift, ?_, ?_, hk⟩
  · intro i
    rw [← add_assoc]
    exact ha _
  · exact fun i j hij => hdis _ _ (fun he => hij (add_right_cancel he))

/-- A macroscopic event, independent of the inner radius. One can take
`x = T.pos v` and `s = R/80`, or use a fixed disk around a whole group of sites.
For the first choice, the required reach is less than `R/4`. In either
case the shell geometry is an additional input to the construction. -/
def globalWitness (T : PeriodicTriangulation) (R : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ v : T.V, T.pos v ∈ openDisk 0 (3 * R / 4) ∧
    ∃ (x : ℂ) (s : ℝ) (P : Fin 5 → Set T.V) (shift : Fin 5),
      ‖x - T.pos v‖ + R / 80 ≤ s ∧ Paths T ω v P shift x (R / 8) s ∧
      Landings T P x (R / 8) s}

/-- Direct input from the switching construction. The walks go from the
neighbors to ordered original endpoints at distance at least `R/4`. The
auxiliary walks `q` can be the terminal portions of `l`. They only need to
contain the relevant shell sites and certify separation. There is no order
condition on contacts with the smaller circle or any translated circle. -/
theorem mem_globalWitness_of_walks {u b w : Fin 5 → T.V}
    (l : ∀ i, T.G.Walk (u i) (w i)) (q : ∀ i, T.G.Walk (b i) (w i))
    (hd : T.dMax < R / 80) (hv : T.pos v ∈ openDisk 0 (3 * R / 4))
    (hadj : ∀ i, T.G.Adj v (u i)) (hfar : ∀ i, R / 4 ≤ ‖T.pos (w i) - T.pos v‖)
    (hdis : ∀ i j, i ≠ j → ∀ z ∈ (l i).support, z ∉ (l j).support)
    (hcol : ∀ i, ∀ z ∈ (l i).support, ω z = word5Poly (i + shift))
    (ho : StrictMono fun i => posAngle (T.pos (w i) - T.pos v))
    (hn : ∀ i, ∀ z ∈ (q i).support, R / 80 ≤ ‖T.pos z - T.pos v‖)
    (hgap : ∀ i j, i ≠ j → ∀ z ∈ (q i).support, ∀ a ∈ (q j).support,
      4 * (R / 80) + |‖T.pos z - T.pos v‖ - ‖T.pos a - T.pos v‖| ≤ ‖T.pos z - T.pos a‖)
    (htrace : ∀ i, ∀ z ∈ (l i).support, R / 8 - R / 80 - T.dMax ≤ ‖T.pos z - T.pos v‖ →
      ‖T.pos z - T.pos v‖ ≤ R / 8 + R / 80 + 2 * T.dMax → z ∈ (q i).support) :
    ω ∈ globalWitness T R := by
  let P (i : Fin 5) := {z | z ∈ (l i).support}
  refine ⟨v, hv, T.pos v, R / 80, P, shift, by simp, ⟨?_, ?_⟩,
    Landings.of_tails q hd ho hn hgap htrace⟩
  · exact fun i j hij => Set.disjoint_left.mpr fun {z} hz => hdis i j hij z hz
  · exact fun i => ⟨u i, w i, hadj i, by linarith [hfar i, T.dMax_pos],
      l i, fun z hz => ⟨hz, hcol i z hz⟩⟩

/-- Each successful configuration has a certificate using only finitely
many spins, even though the geometric parameters need not be countable. -/
theorem finite_certificate (hω : ω ∈ globalWitness T R) :
    ∃ F : Finset T.V, ∀ η : T.V → Bool, (∀ z ∈ F, η z = ω z) → η ∈ globalWitness T R := by
  obtain ⟨v, hv, x, s, P, shift, hs, hp, hg⟩ := hω
  choose u w hu hw hwalk using hp.walk
  choose l hl using hwalk
  refine ⟨Finset.univ.biUnion (fun i => (l i).support.toFinset), ?_⟩
  intro η hη
  refine ⟨v, hv, x, s, P, shift, hs, ⟨hp.disjoint, ?_⟩, hg⟩
  intro i
  refine ⟨u i, w i, hu i, hw i, l i, ?_⟩
  intro z hz
  have he := hη z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr hz⟩)
  exact ⟨(hl i z hz).1, he.trans (hl i z hz).2⟩

theorem measurableSet_globalWitness (T : PeriodicTriangulation) (R : ℝ) :
    MeasurableSet (globalWitness T R) := by
  let B (F : Finset T.V) := {f : F → Bool | ∀ η, F.restrict η = f → η ∈ globalWitness T R}
  have he : globalWitness T R = ⋃ F : Finset T.V, F.restrict ⁻¹' B F := by
    ext ω
    constructor
    · intro hω
      obtain ⟨F, hf⟩ := finite_certificate hω
      refine Set.mem_iUnion.mpr ⟨F, ?_⟩
      intro η hη
      exact hf η fun z hz => congrFun hη ⟨z, hz⟩
    · intro hω
      obtain ⟨F, hf⟩ := Set.mem_iUnion.mp hω
      exact hf ω rfl
  rw [he]
  exact MeasurableSet.iUnion fun F => (Finset.measurable_restrict F) MeasurableSet.of_discrete

/-- Every witness yields the ordered arm event at every nearby center. -/
theorem localize_globalWitness (hd : 2 * T.dMax ≤ r) (hscale : 40 * r ≤ R)
    (hω : ω ∈ globalWitness T R) :
    ∃ z ∈ openDisk 0 (3 * R / 4), ∀ y : ℂ, ‖z - y‖ < r / 2 →
      ω ∈ armEvent T word5Poly y r (R / 8) := by
  obtain ⟨v, hv, x, s, P, shift, hs, h, g⟩ := hω
  refine ⟨T.pos v, hv, ?_⟩
  intro y hy
  exact h.mem_armEvent g hd (by linarith [T.dMax_pos]) hy (by linarith [triangle x (T.pos v) y])

/-- Large-scale lower bound in Proposition 2.17(1), conditional on bulk
extendability and positive probability for the macroscopic walk construction. -/
theorem lower_of_globalWitness (hext : Extends T p r₀ L₀ c) (hc : 0 < c)
    (hd : 2 * T.dMax ≤ r) (hr₀ : 2 * r₀ ≤ r) (hscale : 40 * r ≤ R) (hL : R ≤ L₀)
    (hc₀ : 0 < c₀) (hE : c₀ ≤ (T.percMeasure p).real (globalWitness T R)) :
    c₀ * c ^ 3 / 16 * (r / R) ^ 2 ≤ alphaArm T p word5Poly r R := by
  have hr : 0 < r := by linarith [T.dMax_pos]
  exact lower_of_localization hext hc hr hr₀ hscale hL hc₀ hE
    (fun _ hω => localize_globalWitness hd hscale hω)

/-! ## Combining with the comparable-scale corridor bound -/

/-- At fixed RSW data only the widely separated case needs a witness
probability. The equality `r = R` is covered by the corridor theorem. -/
theorem lower_all_scales {rStar : ℝ} {cRSW : ℝ → ℝ}
    (hRSW : HasUniformEuclideanRSW T p rStar L₀ cRSW)
    (hext : Extends T p r₀ L₀ c) (hc : 0 < c) (hc₀ : 0 < c₀)
    (hr : 960 * rStar ≤ r) (hr₀ : 2 * r₀ ≤ r) (hrR : r ≤ R) (hL : R ≤ L₀)
    (hE : 40 * r ≤ R → c₀ ≤ (T.percMeasure p).real (globalWitness T R)) :
    min (cRSW 960 ^ 5) (c₀ * c ^ 3 / 16) * (r / R) ^ 2 ≤ alphaArm T p word5Poly r R := by
  rcases le_total R (40 * r) with h | h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (five_arm_lower_comparable_of_uniform_rsw T p hRSW hr hrR h hL word5Poly)
  · have hΛ : 0 ≤ T.dLambda := by unfold PeriodicTriangulation.dLambda; positivity
    have hd : 2 * T.dMax ≤ r := by linarith [hRSW.1, T.dMax_pos]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (lower_of_globalWitness hext hc hd hr₀ h hL hc₀ (hE h))

/-- The quantifier order for the lower bound in Proposition 2.17(1).
Both probability constants must be uniform in `rStar`. Each threshold may
depend on `rStar`, and the witness threshold concerns the outer radius. -/
theorem uniform_lower_of_globalWitness (T : PeriodicTriangulation) (cRSW : ℝ → ℝ)
    (hcRSW : ∀ ρ, 0 < ρ → 0 < cRSW ρ ∧ cRSW ρ ≤ 1 / 2)
    (hc : 0 < c) (hc₀ : 0 < c₀)
    (hext : ∀ rStar, 10 * (T.dMax + T.dLambda) ≤ rStar →
      ∃ r₀, ∀ p L₀, HasUniformEuclideanRSW T p rStar L₀ cRSW → Extends T p r₀ L₀ c)
    (hprob : ∀ rStar, 10 * (T.dMax + T.dLambda) ≤ rStar →
      ∃ R₀, ∀ p L₀, HasUniformEuclideanRSW T p rStar L₀ cRSW →
        ∀ R, R₀ ≤ R → R ≤ L₀ → c₀ ≤ (T.percMeasure p).real (globalWitness T R)) :
    ∃ c₅ : ℝ, 0 < c₅ ∧
      ∀ rStar, 10 * (T.dMax + T.dLambda) ≤ rStar →
        ∃ r₅, max 1 rStar ≤ r₅ ∧
          ∀ p L₀, HasUniformEuclideanRSW T p rStar L₀ cRSW →
            ∀ {r R}, r₅ ≤ r → r ≤ R → R ≤ L₀ →
              c₅ * (r / R) ^ 2 ≤ alphaArm T p word5Poly r R := by
  have hpos := (hcRSW 960 (by norm_num)).1
  refine ⟨min (cRSW 960 ^ 5) (c₀ * c ^ 3 / 16), by positivity, ?_⟩
  intro rStar hstar
  obtain ⟨r₀, h₁⟩ := hext rStar hstar
  obtain ⟨R₀, h₂⟩ := hprob rStar hstar
  refine ⟨max (max 1 rStar) (max (960 * rStar) (max (2 * r₀) (R₀ / 40))),
    le_max_left _ _, ?_⟩
  intro p L₀ hRSW r R hr hrR hL
  simp only [max_le_iff] at hr
  exact lower_all_scales hRSW (h₁ p L₀ hRSW) hc hc₀ hr.2.1 hr.2.2.1 hrR hL
    fun h => h₂ p L₀ hRSW R (by linarith [hr.2.2.2]) hL

end PercolationRSW.FiveArmCover
