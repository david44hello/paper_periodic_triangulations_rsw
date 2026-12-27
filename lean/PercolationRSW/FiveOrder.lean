-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FiveQuad

@[expose] public section

/-! # Angular order of the five exterior rays

After recentering, each distant endpoint lies in the open sector of
half-angle π/4 about its axis. The two east strips stay on opposite
sides of the positive real ray, fixing the cyclic shift.
-/

namespace PercolationRSW.FiveQuad

open Garban.Grid.QuadDisk

private lemma polar (z : ℂ) :
    ‖z‖ * Real.cos (posAngle z) = z.re ∧ ‖z‖ * Real.sin (posAngle z) = z.im := by
  unfold posAngle
  split <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Positive signed area orders two rays provided they cannot pass from
the lower to the upper half-plane across the branch cut. -/
private lemma angle_lt {z w : ℂ} (hside : 0 ≤ z.im ∨ w.im < 0)
    (hdet : z.im * w.re < z.re * w.im) : posAngle z < posAngle w := by
  have hπ : -Real.pi ≤ posAngle w - posAngle z := by
    unfold posAngle
    rcases hside with hz | hw
    · rw [ite_eq_left (Complex.arg_nonneg_iff.mpr hz)]
      split <;> linarith [z.arg_le_pi, w.neg_pi_lt_arg, Real.pi_pos]
    · rw [ite_eq_right (not_le.mpr (Complex.arg_neg_iff.mpr hw))]
      split <;> linarith [z.arg_le_pi, w.neg_pi_lt_arg, Real.pi_pos]
  by_contra! hle
  have hsin := Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr hle) hπ
  apply (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (norm_nonneg z) (norm_nonneg w)) hsin))
  rw [Real.sin_sub]
  rw [← (polar z).1, ← (polar z).2, ← (polar w).1, ← (polar w).2] at hdet
  linarith only [hdet]

/-- The transverse error is small compared to the distance from the new center. -/
private lemma dominant {R s a b c d : ℝ} (hR : 0 < R) (hs : s = 1 ∨ s = -1)
    (ha : 2*R < s*a) (hb : |b| ≤ 3*R) (hc : |c| ≤ R/4) (hd : |d| ≤ R/4)
    (h : 32*R ≤ |a-c| + |b-d|) : |b-d| < s*(a-c) := by
  have he : |a-c| = s*(a-c) := by
    rw [abs_le] at hc
    rcases hs with rfl | rfl
    · rw [one_mul, abs_of_pos (show 0 < a-c by linarith)]
    · rw [neg_one_mul, abs_of_neg (show a-c < 0 by linarith)]
  have ht : |b-d| ≤ 4*R := by
    rw [abs_le] at hb hd ⊢
    constructor <;> linarith
  linarith

private lemma product_bound {a b c d : ℝ} (ha : |a| < c) (hb : |b| < d) :
    |a*b| < c*d := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right ha.le (abs_nonneg b)).trans_lt
    (mul_lt_mul_of_pos_left hb ((abs_nonneg a).trans_lt ha))

/-- In increasing positive angle the exits are upper east, north, west,
south and lower east. -/
theorem ordered {T : PeriodicTriangulation} {R : ℝ} {y : ℂ}
    (hR : 100*T.dMax ≤ R) (hy : ‖y‖ ≤ R/4) {v : Fin 5 → T.V}
    (hz : ∀ i, zone T R i (v i)) (hd : ∀ i, 32*R ≤ ‖T.pos (v i) - y‖) :
    StrictMono (fun i : Fin 5 => posAngle (T.pos (v (i+1)) - y)) := by
  let z (i : Fin 5) := T.pos (v i) - y
  have hpos : 0 < R := by linarith [T.dMax_pos]
  have hre := (Complex.abs_re_le_norm y).trans hy
  have him := (Complex.abs_im_le_norm y).trans hy
  have hor {i : Fin 5} {s : ℝ} (hs : s = 1 ∨ s = -1) (h : lateral T (2*R) s (v i)) :
      |(z i).im| < s*(z i).re := by
    exact dominant hpos hs h.1 (by linarith [h.2]) hre him
      ((hd i).trans (Complex.norm_le_abs_re_add_abs_im (z i)))
  have vert {i : Fin 5} {s : ℝ} (hs : s = 1 ∨ s = -1) (h : axial T (2*R) s (v i)) :
      |(z i).re| < s*(z i).im := by
    obtain ⟨ha, hb⟩ := axial_far h
    exact dominant hpos hs ha (by linarith) him hre
      ((hd i).trans ((Complex.norm_le_abs_re_add_abs_im (z i)).trans_eq (add_comm _ _)))
  have h₀ : lateral T (2*R) 1 (v 0) ∧ |(T.pos (v 0)).im + R| ≤ R/4 := hz 0
  have h₁ : lateral T (2*R) 1 (v 1) ∧ R/4 ≤ (T.pos (v 1)).im := hz 1
  have lo := hor (Or.inl rfl) h₀.1
  have hi := hor (Or.inl rfl) h₁.1
  have north := vert (i := 2) (s := 1) (Or.inl rfl) (hz 2)
  have west := hor (i := 3) (s := -1) (Or.inr rfl) (hz 3)
  have south := vert (i := 4) (s := -1) (Or.inr rfl) (hz 4)
  simp only [one_mul, neg_one_mul] at lo hi north west south
  have hlo : (z 0).im < 0 := by
    simp only [z, Complex.sub_im]
    linarith [(abs_le.mp h₀.2).2, (abs_le.mp him).1]
  have hhi : 0 ≤ (z 1).im := by
    simp only [z, Complex.sub_im]
    linarith [h₁.2, (abs_le.mp him).2]
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact angle_lt (Or.inl hhi) (abs_lt.mp (product_bound hi north)).2
  · refine angle_lt (z := z 2) (w := z 3) (Or.inl ((abs_nonneg _).trans north.le)) ?_
    linarith only [(abs_lt.mp (product_bound north west)).1]
  · have hs : (z 4).im < 0 := neg_pos.mp ((abs_nonneg _).trans_lt south)
    refine angle_lt (z := z 3) (w := z 4) (Or.inr hs) ?_
    linarith only [(abs_lt.mp (product_bound west south)).2]
  · refine angle_lt (z := z 4) (w := z 0) (Or.inr hlo) ?_
    linarith only [(abs_lt.mp (product_bound south lo)).1]

end PercolationRSW.FiveQuad
