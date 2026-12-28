-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RouteTubeBar

@[expose] public section

/-!
# Normalized disks for a continuous route

All clearance and sampling choices are made before dilation. In particular
the number of centers is independent of the eventual scale and lattice.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Grid.RouteTube

open GuardAnnuli

variable {out : Bool} {R B η b : ℝ} {m : ℕ} {u : Index m η} {i : Fin m} {U V : Set ℂ}

/-- Sample a continuous curve with both endpoints exact. -/
theorem sample {p : unitInterval → ℂ} (hp : Continuous p) (hb : 0 < b) :
    ∃ (N : ℕ) (t : ℕ → unitInterval), t 0 = 0 ∧ t N = 1 ∧
      ∀ j < N, ‖p (t (j+1)) - p (t j)‖ ≤ b := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hp) b hb
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  have hd : 0 < (n : ℝ)+1 := by positivity
  let t (j : ℕ) : unitInterval := if hj : j ≤ n+1 then
    ⟨(j : ℝ)/(n+1), by positivity, (div_le_one hd).mpr (by exact_mod_cast hj)⟩ else 1
  refine ⟨n+1,t,?_,?_,?_⟩
  · apply Subtype.ext
    simp [t]
  · apply Subtype.ext
    simp [t,hd.ne']
  · intro j hj
    rw [← dist_eq_norm]
    apply le_of_lt
    apply h
    change dist (t (j+1) : ℝ) (t j : ℝ) < δ
    simp only [t,dite_eq_left (show j+1 ≤ n+1 by omega),dite_eq_left (show j ≤ n+1 by omega),
      Real.dist_eq,Nat.cast_add,Nat.cast_one,← sub_div,add_sub_cancel_left,
      abs_of_pos (one_div_pos.mpr hd)]
    exact hn

private theorem disks {K A : Set ℂ} (hk : IsCompact K) (ha : IsOpen A) (h : K ⊆ A) :
    ∃ d > 0, ∀ y ∈ K, ∀ z : ℂ, ‖z-y‖ < d → z ∈ A := by
  obtain ⟨d,hd,h'⟩ := lebesgue_number_lemma_of_metric (c := fun _ : Unit => A) hk
    (fun _ => ha) (fun _ hz => Set.mem_iUnion.mpr ⟨(),h hz⟩)
  refine ⟨d,hd,fun y hy z hz => ?_⟩
  obtain ⟨_,he⟩ := h' y hy
  exact he (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))

structure Clearance (D : Data out u i U V) (B b : ℝ) : Prop where
  pos : 0 < b
  small : b ≤ 1
  tube_p : ∀ t z, ‖z-D.p t‖ ≤ 5*b → z ∈ U ∧ ‖z‖ ≤ B ∧
    |((faces u i).view out 1 z).im - (rounded 1 u i).im| ≤ rad η 8 (3/4)
  tube_q : ∀ t z, ‖z-D.q t‖ ≤ 5*b → z ∈ U ∧ ‖z‖ ≤ B
  left : ∀ z, ‖z-D.p 0‖ ≤ 5*b → ((faces u i).view out 1 z).re < 8 + η*8/4
  right : ∀ z, ‖z-D.p 1‖ ≤ 5*b → 8 + 3*(η*8)/4 < ((faces u i).view out 1 z).re
  finish : ∀ z, ‖z-D.q 1‖ ≤ 5*b → z ∈ V

theorem Data.clearance (D : Data out u i U V) :
    ∃ B > 0, ∃ b, Clearance D B b := by
  have hp := isCompact_range D.continuous_p
  have hq := isCompact_range D.continuous_q
  obtain ⟨C,hC⟩ := (hp.union hq).isBounded.exists_norm_le
  let A := U ∩ {z : ℂ | ‖z‖ < |C|+1}
  have ha : IsOpen A := D.openU.inter (isOpen_lt continuous_norm continuous_const)
  have hbound (z) (hz : z ∈ Set.range D.p ∪ Set.range D.q) : ‖z‖ < |C|+1 := by
    linarith [hC z hz,le_abs_self C]
  let F := (faces u i).view out 1
  have hf : Continuous F := by unfold F Face.view Annular.frame; fun_prop
  let W := {z : ℂ | |(F z).im - (rounded 1 u i).im| < rad η 8 (3/4)}
  have hw : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨e,he,he'⟩ := disks hp (ha.inter hw) (by
    rintro _ ⟨t,rfl⟩
    exact ⟨⟨D.inside_p t,hbound _ (Or.inl ⟨t,rfl⟩)⟩,D.strip t⟩)
  obtain ⟨d,hd,hd'⟩ := disks hq ha (by
    rintro _ ⟨t,rfl⟩
    exact ⟨D.inside_q t,hbound _ (Or.inr ⟨t,rfl⟩)⟩)
  have hl : IsOpen {z : ℂ | (F z).re < 8 + η*8/4} := isOpen_lt (by fun_prop) continuous_const
  have hr : IsOpen {z : ℂ | 8 + 3*(η*8)/4 < (F z).re} := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨a,ha₀,ha'⟩ := Metric.isOpen_iff.mp hl _ D.left
  obtain ⟨r,hr₀,hr'⟩ := Metric.isOpen_iff.mp hr _ D.right
  obtain ⟨w,hw₀,hw'⟩ := Metric.isOpen_iff.mp D.openV _ D.finish
  let b := min 1 (min e (min d (min a (min r w)))) / 10
  have hb : 0 < b := by unfold b; positivity
  have hb' : 5*b < min 1 (min e (min d (min a (min r w)))) := by
    unfold b at hb ⊢
    linarith
  simp only [lt_min_iff] at hb'
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hb'
  refine ⟨|C|+1,by positivity,b,hb,by linarith,?_,?_,?_,?_,?_⟩
  · intro t z hz
    obtain ⟨⟨hu,hz'⟩,hs⟩ := he' _ ⟨t,rfl⟩ z (hz.trans_lt h2)
    exact ⟨hu,le_of_lt hz',le_of_lt hs⟩
  · intro t z hz
    obtain ⟨hu,hz'⟩ := hd' _ ⟨t,rfl⟩ z (hz.trans_lt h3)
    exact ⟨hu,le_of_lt hz'⟩
  · intro z hz
    exact ha' (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hz.trans_lt h4))
  · intro z hz
    exact hr' (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hz.trans_lt h5))
  · intro z hz
    exact hw' (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hz.trans_lt h6))

theorem view_scale (f : Face) (out : Bool) (R : ℝ) (z : ℂ) :
    f.view out R ((R : ℂ)*z) = (R : ℂ)*f.view out 1 z := by
  have h : f.origin out R = (R : ℂ)*f.origin out 1 := by
    unfold Face.origin
    cases f.direction out <;> cases out <;> apply Complex.ext <;>
      simp [Axis.back,sign] <;> ring
  unfold Face.view Annular.frame
  rw [h]
  ring

theorem tangent_scale (R : ℝ) (u : Index m η) (i : Fin m) :
    (rounded R u i).im = R*(rounded 1 u i).im := by
  simp only [rounded]
  ring

theorem rad_scale (R η : ℝ) : rad η (8*R) (3/4) = R*rad η 8 (3/4) := by
  unfold rad
  ring

theorem norm_scale (hR : 0 < R) (z w : ℂ) :
    ‖(R : ℂ)*z - (R : ℂ)*w‖ = R*‖z-w‖ := by
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]

theorem normalize {x y : ℂ} (hR : 0 < R) (h : ‖x - (R : ℂ)*y‖ ≤ 5*(R*b)) :
    ∃ z : ℂ, x = (R : ℂ)*z ∧ ‖z-y‖ ≤ 5*b := by
  have he : x = (R : ℂ)*(x/(R : ℂ)) := by
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')]
  refine ⟨_,he,?_⟩
  rw [he,norm_scale hR,show 5*(R*b) = R*(5*b) by ring] at h
  exact le_of_mul_le_mul_left h hR

theorem sites_of_scale {T : PeriodicTriangulation} {v w : T.V} {z : ℂ} (hR : 0 < R)
    (he : T.G.Adj v w) (hv : T.pos v = (R : ℂ)*z) (hz : z ∈ U) (hn : ‖z‖ ≤ B) :
    v ∈ sites T R B U := by
  classical
  refine Finset.mem_filter.mpr ⟨T.mem_ballVertsFinset_of_adj _ _ he ?_,z,hz,hv.symm⟩
  rw [hv,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  exact mul_le_mul_of_nonneg_left hn hR.le

end PercolationRSW.ArmSweep.Flat.Grid.RouteTube
