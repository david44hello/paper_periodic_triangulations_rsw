-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.LooseCover

@[expose] public section

/-!
# Two independent small scales for the flat-side errors

The support of the local three-arm test is unchanged when we drop the
angular order of its exits. The radius separating the corner regime
from the side regime is t times the box side, with t fixed before δ.
-/

namespace PercolationRSW.Garban.Grid

open MeasureTheory PeriodicTriangulation SimpleGraph
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {x : ℂ} {c : Bool} {a b r R t δ : ℝ}
  {ω : T.V → Bool} {D U K L B : Finset T.V}

theorem Blocked.near_corner {z : ℂ} {v : T.V}
    (h : Blocked T D U K L (view (T := T) c ω) v) (hr : 0 < r) (hR : 100 * r ≤ R)
    (ht : 0 < t) (hsmall : t ≤ 1/9)
    (hfar : ∀ u ∈ L, R / 4 ≤ ‖T.pos u - x‖) (hz : ‖z - x‖ ≤ r)
    (hv : ‖T.pos v - z‖ ≤ t * r) :
    ω ∈ armEvent T (fun _ : Fin 1 => c) z (2 * t * r) (r / 4) := by
  obtain ⟨u, hu, w, hw⟩ := h.2.1
  have hcolor (y : T.V) (hy : y ∈ w.support) : ω y = c := by
    have hc := (hw y hy).2
    cases c <;> simpa [view, flipConfig] using hc
  have hu' : r / 4 ≤ ‖T.pos u - z‖ := by
    have ht := norm_add_le (T.pos u - z) (z - x)
    rw [sub_add_sub_cancel] at ht
    linarith [hfar u hu]
  have hw' : 2 * t * r < r / 4 := by
    linarith [mul_le_mul_of_nonneg_right hsmall hr.le]
  have hstart : ‖T.pos v - z‖ < 2 * t * r := by
    linarith [show 0 < t * r by positivity]
  obtain ⟨l, hl⟩ := exists_arm_of_monochromatic_walk T Set.univ c z hw' ω w
    (fun y hy => ⟨hcolor y hy, Set.mem_univ _⟩) hstart hu'
  exact ⟨fun _ => l, 0, fun _ => hl, fun _ _ h => (h (Subsingleton.elim _ _)).elim,
    fun _ _ h => by omega⟩

theorem FlatCoverLoose.localCover {N : ℝ} {E : Set (T.V → Bool)}
    (h : FlatCoverLoose T D U K L B x c r δ N t E) (hr : 0 < r) (hR : 100 * r ≤ R)
    (ht : 0 < t) (hsmall : t ≤ 1/9)
    (hl : Disjoint L U) (hb : Disjoint B U)
    (hfar : ∀ A, A = L ∨ A = B → ∀ u ∈ A, R / 4 ≤ ‖T.pos u - x‖)
    (hbad : ∀ η ∈ E, view (T := T) c η ∈ pivotal U (Cluster.crossing T.G D L B) ∧
      view (T := T) c η ∉ both T D L B K) :
    LocalCoverLoose T x c r δ N t E := by
  obtain ⟨z, m, s, hz, hm, hs, hside⟩ := h
  refine ⟨z, m, s, hz, hm, hs, ?_⟩
  intro η hη
  obtain ⟨hf, he⟩ := hbad η hη
  obtain ⟨A, hA, v, hv⟩ := blocked_of_error hl hb hf he
  by_cases hcorner : ∃ k, ‖T.pos v - z k‖ ≤ t * r
  · obtain ⟨k, hk⟩ := hcorner
    exact Or.inl (Set.mem_iUnion.mpr ⟨k, hv.near_corner hr hR ht hsmall (hfar A hA) (hz k) hk⟩)
  · exact Or.inr (hside η hη A hA v hv fun k => lt_of_not_ge fun hk => hcorner ⟨k, hk⟩)

theorem Side.loose_depends (s : Side) (hw : a + T.dMax ≤ b) :
    DependsOnFinset (s.loose T c a b)
      ((T.annulusVertsFinset s.base (a - T.dMax) (b + T.dMax)).image (T.shiftV s.shift)) := by
  intro η ξ he
  exact ArmLanding.depends_unordered hw (shiftConfig T s.shift η) (shiftConfig T s.shift ξ)
    fun v hv => he _ (Finset.mem_image_of_mem _ hv)

theorem Side.loose_factor (s : Side) (hw : 2 * r + 2 * T.dMax + T.dMax ≤ R / 4)
    (hs : ‖s.anchor T - x‖ ≤ r) (hab : a + T.dMax ≤ b) (hb : b ≤ r) :
    T.critMeasure.real (s.loose T c a b ∩ outer T x r R) =
      T.critMeasure.real (s.loose T c a b) * T.critMeasure.real (outer T x r R) := by
  refine factor_outer hw (s.loose_depends hab) ?_
  intro z hz
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
  have he : T.pos (T.shiftV s.shift v) - s.anchor T = T.pos v - s.base := by
    rw [T.shiftV_pos, anchor]
    abel
  have h₁ := (Finset.mem_filter.mp hv).2.2
  have h₂ := norm_add_le (T.pos (T.shiftV s.shift v) - s.anchor T) (s.anchor T - x)
  rw [sub_add_sub_cancel, he] at h₂
  linarith

theorem loose_widths (hr : 0 < r) (hδ : 0 < δ) (ht : t ≤ 1/9) (hsep : 48 * δ ≤ t)
    (hm : 20 * T.dMax ≤ δ * r) :
    2 * t * r + T.dMax ≤ r / 4 ∧ 3 * δ * r + T.dMax ≤ t * r / 2 ∧
      8 * (3 * δ * r) ≤ t * r / 2 ∧ t * r / 2 ≤ r := by
  have hu := mul_le_mul_of_nonneg_right ht hr.le
  have hl := mul_le_mul_of_nonneg_right hsep hr.le
  have hp := mul_pos hδ hr
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem LocalCoverLoose.estimate {u v : ℝ} {E : Set (T.V → Bool)}
    (h : LocalCoverLoose T x c r δ 4 t E) (hout : E ⊆ outer T x r R)
    (hr : 0 < r) (hR : 100 * r ≤ R) (hδ : 0 < δ) (ht : t ≤ 1/9)
    (hsep : 48 * δ ≤ t) (hm : 20 * T.dMax ≤ δ * r) (hv : 0 ≤ v)
    (hone : alphaArm T halfParam (fun _ : Fin 1 => c) (2 * t * r) (r / 4) ≤ u)
    (hthree : ∀ s : Side, T.critMeasure.real (s.loose T c (3*δ*r) (t*r/2)) ≤ v) :
    T.critMeasure.real E ≤ (4*u + 4*v/δ) * T.critMeasure.real (outer T x r R) := by
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  obtain ⟨z, m, s, hz, hmδ, hs, hcov⟩ := h
  obtain ⟨hw₁, hw₃, _, hb⟩ := loose_widths hr hδ ht hsep hm
  have hw : 2 * r + 2 * T.dMax + T.dMax ≤ R / 4 := by
    have hd : δ ≤ 1 := by linarith
    linarith [mul_le_mul_of_nonneg_right hd hr.le]
  let O := outer T x r R
  let A (k : Fin 4) := armEvent T (fun _ : Fin 1 => c) (z k) (2 * t * r) (r / 4)
  let B (k : Fin m) := (s k).loose T c (3 * δ * r) (t * r / 2)
  have hA : T.critMeasure.real ((⋃ k, A k) ∩ O) ≤ (4*u) * T.critMeasure.real O := by
    have hi (k : Fin 4) : T.critMeasure.real (A k ∩ O) ≤ u * T.critMeasure.real O := by
      unfold A O
      rw [factor_corner hw (hz k) hw₁ (by linarith)]
      have hw' : 2 * t * r < r / 4 := by linarith [T.dMax_pos]
      exact mul_le_mul_of_nonneg_right ((arm_le_alpha _ (z k) hw').trans hone) measureReal_nonneg
    simpa using union_inter_bound hi
  have hB : T.critMeasure.real ((⋃ k, B k) ∩ O) ≤ (4*v/δ) * T.critMeasure.real O := by
    have hi (k : Fin m) : T.critMeasure.real (B k ∩ O) ≤ v * T.critMeasure.real O := by
      unfold B O
      rw [(s k).loose_factor hw (hs k) hw₃ hb]
      exact mul_le_mul_of_nonneg_right (hthree _) measureReal_nonneg
    refine (union_inter_bound hi).trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
    rw [le_div_iff₀ hδ]
    linarith only [mul_le_mul_of_nonneg_right hmδ hv]
  have he : E ⊆ ((⋃ k, A k) ∩ O) ∪ ((⋃ k, B k) ∩ O) := by
    rw [← Set.union_inter_distrib_right]
    exact Set.subset_inter hcov hout
  rw [add_mul]
  exact (measureReal_mono he).trans (le_trans (measureReal_union_le _ _) (add_le_add hA hB))

end
end PercolationRSW.Garban.Grid
