-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PortSpec
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# A one-dimensional grid for separated four-arm landings

Round each outer angle down within its own arc. The mesh error at radius
`R / 8` and the last edge of the arm together cost less than `η * R`.
Distinct arcs stay far enough apart that an opposite arm visiting a port
must end far away from it.
-/

namespace PercolationRSW.Garban.Grid.Ports

open PeriodicTriangulation Real

theorem valid_arcs : IsSeparatedArcs (1/2048) arcs := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro i
    change 1 / 2048 ≤ angle i + 1 / 1024 - angle i
    linarith
  · intro i j hij
    have he : (j.val : ℝ) = i.val + 1 := by exact_mod_cast hij.symm
    change angle i + 1 / 1024 + 1 / 2048 ≤ angle j
    unfold angle
    rw [he]
    linarith [pi_gt_three]
  · intro h
    norm_num [arcs, angle]
    linarith [pi_gt_three]

/-- One mesh for all four arcs. The right endpoint may itself be a grid point. -/
private theorem angular_grid {η : ℝ} (hp : 0 < η) (hη : η ≤ 1/8192) :
    ∃ (n : ℕ) (a : Fin 4 → Fin n → ℝ), 0 < n ∧ (n : ℝ) * η ≤ 2 ∧
      (∀ i k, near i (a i k)) ∧ ∀ i b, near i b → ∃ k, |b - a i k| < η := by
  let m := ⌊(1 / 1024 : ℝ) / η⌋₊
  have hm : (m : ℝ) * η ≤ 1 / 1024 :=
    (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  refine ⟨m + 1, fun i k => angle i + (k.val : ℝ) * η, Nat.succ_pos _, ?_, ?_, ?_⟩
  · push_cast
    linarith
  · intro i k
    have hk : (k.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    exact ⟨le_add_of_nonneg_right (by positivity),
      add_le_add_right ((mul_le_mul_of_nonneg_right hk hp.le).trans hm) _⟩
  · intro i b hb
    let d := (b - angle i) / η
    have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hb.1) hp.le
    have hk : ⌊d⌋₊ ≤ m :=
      Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [hb.2]) hp.le)
    have hlo : (⌊d⌋₊ : ℝ) * η ≤ b - angle i := (le_div_iff₀ hp).mp (Nat.floor_le hd)
    have hhi : b - angle i < ((⌊d⌋₊ : ℝ) + 1) * η :=
      (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one d)
    refine ⟨⟨⌊d⌋₊, Nat.lt_succ_of_le hk⟩, ?_⟩
    dsimp only
    rw [abs_lt]
    constructor <;> linarith

private theorem chord (x : ℂ) {R : ℝ} (hR : 0 ≤ R) (a b : ℝ) :
    ‖point x R a - point x R b‖ =
      ‖Complex.exp (Complex.I * (↑(a - b) : ℂ)) - 1‖ * (R / 8) := by
  have he : Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I) =
      (Complex.exp (Complex.I * (↑(a - b) : ℂ)) - 1) * Complex.exp (b * Complex.I) := by
    rw [sub_mul, one_mul, ← Complex.exp_add, Complex.ofReal_sub]
    ring_nf
  unfold point
  rw [add_sub_add_left_eq_sub, ← sub_mul, he, norm_mul, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ R / 8)]

theorem point_lipschitz (x : ℂ) {R : ℝ} (hR : 0 ≤ R) (a b : ℝ) :
    ‖point x R a - point x R b‖ ≤ |a - b| * (R / 8) := by
  rw [chord x hR, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right Real.norm_exp_I_mul_ofReal_sub_one_le (by positivity)

private theorem sin_bound {t : ℝ} (hl : π / 6 ≤ t) (hu : t ≤ 5 * π / 6) :
    1 / 2 ≤ sin t := by
  rw [← sin_pi_div_six]
  by_cases ht : t ≤ π / 2
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) ht hl
  rw [← sin_pi_sub t]
  apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith [pi_pos]

private theorem point_separation_of_lt (x : ℂ) {R a b : ℝ} (hR : 0 ≤ R)
    {i j : Fin 4} (hij : j < i) (ha : near i a) (hb : near j b) :
    R / 8 ≤ ‖point x R a - point x R b‖ := by
  have h₁ : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val + 1 ≤ i.val from hij)
  have h₂ : (i.val : ℝ) ≤ j.val + 3 := by exact_mod_cast (show i.val ≤ j.val + 3 by omega)
  have hπ : 0 ≤ π / 2 := by positivity
  have hs : 1 / 2 ≤ sin ((a - b) / 2) := by
    unfold near angle at ha hb
    apply sin_bound
    · linarith [pi_gt_three, mul_le_mul_of_nonneg_right h₁ hπ]
    · linarith [pi_gt_three, mul_le_mul_of_nonneg_right h₂ hπ]
  rw [chord x hR, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  exact le_mul_of_one_le_left (by positivity) (le_trans (by linarith) (le_abs_self _))

/-- Points on distinct angular windows have chord length at least the radius. -/
theorem point_separation (x : ℂ) {R a b : ℝ} (hR : 0 ≤ R)
    {i j : Fin 4} (hij : i ≠ j) (ha : near i a) (hb : near j b) :
    R / 8 ≤ ‖point x R a - point x R b‖ := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [norm_sub_rev]
    exact point_separation_of_lt x hR h hb ha
  exact point_separation_of_lt x hR h ha hb

private theorem triangle (x y z : ℂ) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

/-- The discrepancy from the point on the same ray is exactly the radial error. -/
theorem radial_error (x z : ℂ) (R : ℝ) :
    ‖z - point x R (posAngle (z - x))‖ = |‖z - x‖ - R / 8| := by
  have hangle : Complex.exp (posAngle (z - x) * Complex.I) =
      Complex.exp ((z - x).arg * Complex.I) := by
    unfold posAngle
    split
    · rfl
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have he : z - point x R (posAngle (z - x)) =
      (↑(‖z - x‖ - R / 8) : ℂ) * Complex.exp ((z - x).arg * Complex.I) := by
    rw [point, hangle, Complex.ofReal_sub, sub_mul, Complex.norm_mul_exp_arg_mul_I]
    ring
  rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- The first vertex is within one edge of the inner circle. -/
theorem head_shell {T : PeriodicTriangulation} {U : Set ℂ} {c : Bool} {x : ℂ}
    {r R : ℝ} {ω : T.V → Bool} {l : List T.V} (h : IsArmIn T U c x r R ω l)
    (hw : r + T.dMax ≤ R) {v : T.V} (hv : v ∈ l.head?) :
    |‖T.pos v - x‖ - r| ≤ T.dMax := by
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by
    obtain ⟨hlen, _⟩ := h
    omega)
  rw [List.head?_eq_some_head hne] at hv
  obtain rfl : l.head hne = v := Option.some.inj hv
  have hm := ArmLanding.mem_annulus_of_arm (isArmInWithDefects_empty_iff.mpr h)
    hw (List.head_mem hne)
  have hlo := (Finset.mem_filter.mp hm).2.1
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  obtain ⟨hlen, _, _, _, _, ⟨u, ha, hu⟩, _⟩ := h
  rw [List.head_eq_getElem]
  rcases ha with rfl | ha
  · linarith [T.dMax_nonneg]
  linarith [triangle (T.pos (l[0]'(by omega))) (T.pos u) x, T.edge_dist_le_dMax ha.symm]

/-- The actual endpoint is within one edge of the outer circle even when
the outer test in `IsArmIn` is witnessed by a neighbor. -/
theorem endpoint_shell {T : PeriodicTriangulation} {U : Set ℂ} {c : Bool} {x : ℂ}
    {r R : ℝ} {ω : T.V → Bool} {l : List T.V} (h : IsArmIn T U c x r R ω l)
    (hw : r + T.dMax ≤ R) {v : T.V} (hv : v ∈ l.getLast?) :
    |‖T.pos v - x‖ - R| ≤ T.dMax := by
  obtain ⟨hne, rfl⟩ := List.mem_getLast?_eq_getLast hv
  have hm := ArmLanding.mem_annulus_of_arm (isArmInWithDefects_empty_iff.mpr h)
    hw (List.getLast_mem hne)
  have hup := (Finset.mem_filter.mp hm).2.2
  rw [abs_le]
  refine ⟨?_, by linarith⟩
  obtain ⟨hlen, _, _, _, _, _, w, ha, hw'⟩ := h
  rw [List.getLast_eq_getElem]
  rcases ha with rfl | ha
  · linarith [T.dMax_nonneg]
  linarith [triangle (T.pos w) (T.pos (l[l.length - 1]'(by omega))) x,
    T.edge_dist_le_dMax ha]

/-- The one-edge radial error and the angular mesh error fit in the port. -/
private theorem endpoint_near_port {T : PeriodicTriangulation} {c : Bool} {x : ℂ}
    {r R η a : ℝ} {ω : T.V → Bool} {l : List T.V}
    (h : IsArmIn T Set.univ c x (r/8) (R/8) ω l)
    (hw : r/8 + T.dMax ≤ R/8) (hR : 0 < R) (hs : 100 * T.dMax ≤ η * R)
    {v : T.V} (hv : v ∈ l.getLast?) (ha : |posAngle (T.pos v - x) - a| < η) :
    ‖T.pos v - point x R a‖ < η * R := by
  let b := posAngle (T.pos v - x)
  have hr : ‖T.pos v - point x R b‖ ≤ T.dMax := by
    unfold b
    rw [radial_error]
    exact endpoint_shell h hw hv
  have hθ : ‖point x R b - point x R a‖ < η * (R / 8) :=
    (point_lipschitz x hR.le b a).trans_lt (mul_lt_mul_of_pos_right ha (by positivity))
  linarith [triangle (T.pos v) (point x R b) (point x R a), T.dMax_nonneg]

/-- An endpoint in one port is far from every port of another arc. -/
theorem gate_separation {x z : ℂ} {R s a b : ℝ} (hR : 0 ≤ R) (hs : s ≤ R / 8192)
    {i j : Fin 4} (hij : i ≠ j) (ha : near i a) (hb : near j b)
    (hz : ‖z - point x R a‖ < s) :
    R / 16 ≤ ‖z - point x R b‖ := by
  have ht := triangle (point x R a) z (point x R b)
  rw [norm_sub_rev (point x R a) z] at ht
  linarith [point_separation x hR hij ha hb]

/-- A separated landing is covered either by one isolated four-port choice or
by a single conflict indexed by just one arc and one mesh point. -/
theorem grids {η : ℝ} (hp : 0 < η) (hη : η ≤ 1/8192) :
    ∃ (n : ℕ) (a : Fin 4 → Fin n → ℝ), 0 < n ∧ (n : ℝ) * η ≤ 2 ∧
      (∀ i k, near i (a i k)) ∧ ∀ (T : PeriodicTriangulation) (x : ℂ) (r R : ℝ),
      20 * T.dMax ≤ r → 256 * r ≤ R → 100 * (T.dMax + T.dLambda) ≤ η * R →
      armEventSeparated T word4Alt arcs arcs x (r/8) (R/8) ⊆
        (⋃ f : Fin 4 → Fin n, isolated T x r R (η*R) (fun i => a i (f i))) ∪
        (⋃ (i : Fin 4) (k : Fin n), conflict T x r R (η*R) (a i k) (word4Alt i)) := by
  obtain ⟨n, a, hn, hcount, hnear, hmesh⟩ := angular_grid hp hη
  refine ⟨n, a, hn, hcount, hnear, ?_⟩
  rintro T x r R hr hrR hs ω ⟨l, harm, hdisj, _, hout⟩
  have hR : 0 < R := by linarith [T.dMax_pos]
  have hw : r/8 + T.dMax ≤ R/8 := by linarith [T.dMax_nonneg]
  have hd : 0 ≤ T.dLambda := by unfold dLambda; positivity
  have hd' : 100 * T.dMax ≤ η * R := by linarith
  have hs' : η * R ≤ R / 8192 := by linarith [mul_le_mul_of_nonneg_right hη hR.le]
  have land (i : Fin 4) : ∃ k, ∀ v ∈ (l i).getLast?,
      ‖T.pos v - point x R (a i k)‖ < η * R := by
    have hne : l i ≠ [] := List.ne_nil_of_length_pos (by
      obtain ⟨hlen, _⟩ := harm i
      omega)
    have hv := List.getLast?_eq_some_getLast hne
    obtain ⟨k, hk⟩ := hmesh i _ (hout i _ hv)
    refine ⟨k, ?_⟩
    intro v hv'
    obtain ⟨_, rfl⟩ := List.mem_getLast?_eq_getLast hv'
    exact endpoint_near_port (harm i) hw hR hd' hv hk
  choose f hf using land
  refine or_iff_not_imp_right.mpr fun hconf =>
    Set.mem_iUnion.mpr ⟨f, l, harm, hdisj, hf, ?_⟩
  intro i j hc v hv
  by_contra! hclose
  have hij : i ≠ j := fun he => hc (congrArg word4Alt he)
  have flip : ∀ b c : Bool, b ≠ c → b = !c := by decide
  apply hconf
  refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨f j, l j, l i, harm j,
    ?_, hdisj j i hij.symm, hf j, ?_, v, hv, hclose⟩⟩
  · rw [← flip _ _ hc]
    exact harm i
  · intro w hw'
    exact gate_separation hR.le hs' hij (hnear i (f i)) (hnear j (f j)) (hf i w hw')

end PercolationRSW.Garban.Grid.Ports
