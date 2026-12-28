-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ColouringPath
public import PercolationRSW.ColouringMeasurable
public import PercolationRSW.RouteTubeBar
public import PercolationRSW.RigidMotion

@[expose] public section

/-!
# Transfer of the large-rectangles bound to site crossings

The auxiliary path may have its endpoints in fixed faces. The walk
starts and ends within twice the common cell bound, and each of its
vertices is within one bound of the path. Increase the transverse dimension
by three percent and allow enough excess at the two ends to trim.
-/

namespace PercolationRSW

open MeasureTheory Annular
open scoped Classical

variable {T : PeriodicTriangulation} {C : (T.V → Bool) → Set ℂ}

/-- A sufficiently long continuous crossing in the auxiliary colouring
forces a black vertex crossing in the narrower, taller rectangle. -/
theorem ColouringCells.cross (M : ColouringCells T C) (θ : ℝ) {a b A B : ℝ}
    (ha : 0 ≤ a) (hA : a + 4*M.d < A) (hB : B + 2*M.d ≤ b) :
    colourCross T C θ A B ⊆ horizBlackCross T θ 0 a b := by
  rintro ω ⟨γ,hγ,hS,hl,hr⟩
  have h₀ : (frame θ 0 (γ 0)).re = -(A/2) := hl.1
  have h₁ : (frame θ 0 (γ 1)).re = A/2 := hr.1
  have far : M.d < ‖γ 0 - γ 1‖ := by
    have h := Complex.abs_re_le_norm (frame θ 0 (γ 0) - frame θ 0 (γ 1))
    rw [Complex.sub_re,h₀,h₁,norm_frame_sub_frame] at h
    linarith [(abs_le.mp h).1,M.pos]
  obtain ⟨u,v,p,hu,hv,hp⟩ := M.black_walk (isCompact_range hγ) (isPreconnected_range hγ)
    (ω := ω) (by rintro z ⟨t,rfl⟩; exact (hS t).1) (Set.mem_range_self 0)
    (Set.mem_range_self 1) far
  have left : ((T.reframe θ 0).pos u).re < (0 : ℂ).re - a/2 := by
    have h := Complex.re_le_norm ((T.reframe θ 0).pos u - frame θ 0 (γ 0))
    rw [Complex.sub_re,T.reframe_norm_sub_frame,h₀] at h
    rw [Complex.zero_re]
    linarith
  have right : (0 : ℂ).re + a/2 < ((T.reframe θ 0).pos v).re := by
    have h := Complex.abs_re_le_norm ((T.reframe θ 0).pos v - frame θ 0 (γ 1))
    rw [Complex.sub_re,T.reframe_norm_sub_frame,h₁] at h
    rw [Complex.zero_re]
    linarith [(abs_le.mp h).1]
  have strip (w) (hw : w ∈ p.support) :
      |((T.reframe θ 0).pos w).im - (0 : ℂ).im| ≤ b/2 := by
    obtain ⟨_,z,⟨t,rfl⟩,ht⟩ := hp w hw
    have h := Complex.abs_im_le_norm ((T.reframe θ 0).pos w - frame θ 0 (γ t))
    rw [Complex.sub_im,T.reframe_norm_sub_frame] at h
    have h' : |(frame θ 0 (γ t)).im| ≤ B/2 := (hS t).2.2
    rw [Complex.zero_im,sub_zero]
    rw [abs_le] at h h' ⊢
    constructor <;> linarith
  let K : Set T.V := {w | ω w = true}
  have hc := ArmSweep.Flat.Grid.RouteTube.strip_crossing (T := T.reframe θ 0)
    (x := 0) (S := K) ha p (fun w hw => (hp w hw).1) left right strip
  have H : ω ∈ horizBlackCross (T.reframe θ 0) 0 0 a b := by
    change HasColorCrossing (T.reframe θ 0) true (rotatedRect 0 0 a b)
      (rectLeftSide 0 0 a b) (rectRightSide 0 0 a b) ω
    convert hc using 1
    apply Iff.of_eq
    congr 1
    funext w
    apply Bool.eq_iff_iff.mpr
    exact (@decide_eq_true_iff (w ∈ K) (Classical.propDecidable _)).symm
  rwa [T.reframe_horizBlackCross,add_zero,unframe_zero] at H

private theorem scaled_cross (M : ColouringCells T C) (θ : ℝ) {ρ m n : ℝ}
    (hρ : 1 < ρ) (hm : 100*M.d ≤ m) (hn : 100*M.d ≤ n) :
    T.critMeasure.real (colourCross T C θ ((1.03*ρ + 0.4)*m) n) ≤
      T.critMeasure.real (horizBlackCross T θ 0 (ρ*(1.03*m)) (1.03*n)) := by
  have : IsProbabilityMeasure T.critMeasure := by
    unfold PeriodicTriangulation.critMeasure PeriodicTriangulation.percMeasure
    infer_instance
  have mp : 0 < m := by linarith [M.pos]
  have rp : 0 < ρ := by linarith
  exact measureReal_mono (M.cross θ (by positivity) (by linarith [M.pos]) (by linarith [M.pos]))

/-- Proposition 2.11 for every stretch factor greater than one. At
factor twenty the auxiliary stretch is twenty-one. The minimum side
length is raised to accommodate any finite geometric bound on the map. -/
theorem vertexLR_of_colouring (lr : ColouringLR T C) (corr : ColouringCorrespondence T C) :
    BollobasRiordanLR T := by
  obtain ⟨M⟩ := corr
  intro ρ hρ
  obtain ⟨c,hc,H⟩ := lr (1.03*ρ + 0.4) (by linarith)
  refine ⟨c,hc,?_⟩
  intro L _
  obtain ⟨A₀,hA₀,hA⟩ := H (max L (100*M.d)) (lt_of_lt_of_le
    (by linarith [M.pos] : 0 < 100*M.d) (le_max_right _ _))
  refine ⟨A₀ * 1.03^2,by positivity,?_⟩
  intro A h
  obtain ⟨m,n,θ,hm,hn,hmn,hθ,hθ',hh,hv⟩ :=
    hA (A/1.03^2) ((le_div_iff₀ (by norm_num : (0 : ℝ) < 1.03^2)).mpr h)
  obtain ⟨hLm,hdm⟩ := max_le_iff.mp hm
  obtain ⟨hLn,hdn⟩ := max_le_iff.mp hn
  refine ⟨1.03*m,1.03*n,θ,by linarith [M.pos],by linarith [M.pos],?_,hθ,hθ',
    hh.trans (scaled_cross M θ hρ hdm hdn),?_⟩
  · calc
      _ = m*n*1.03^2 := by ring
      _ = A := (eq_div_iff (by norm_num : (1.03 : ℝ)^2 ≠ 0)).mp hmn
  · unfold vProb
    rw [vertBlackCross_eq_horizBlackCross_rot]
    exact hv.trans (scaled_cross M _ hρ hdn hdm)

end PercolationRSW
