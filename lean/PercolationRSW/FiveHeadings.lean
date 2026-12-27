-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.GuardedSeparation
public import PercolationRSW.FiveUnified

@[expose] public section

/-!
# Five angular windows aimed at the quadrilateral

The two eastern directions use the 8-15-17 triangle. Their intersections
with the east side stay within the marked exits even after moving the
center by one hundredth of the working scale. Counterclockwise indexing
starts at upper east, so the corresponding label in the quadrilateral is
i + 1 modulo five.
-/

namespace PercolationRSW.FiveQuad.Aim

open Real Garban.Grid.QuadDisk RadialArm
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {R : ℝ} {y z : ℂ} {i : Fin 5} {v w : T.V}

def alpha := (⟨15,8⟩ : ℂ).arg

theorem direction : cos alpha = 15/17 ∧ sin alpha = 8/17 := by
  let u : ℂ := ⟨15,8⟩
  have hn : ‖u‖ = 17 := by
    have h : ‖u‖^2 = 17^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; norm_num [u]
    nlinarith [norm_nonneg u]
  have hc := Complex.norm_mul_cos_arg u
  have hs := Complex.norm_mul_sin_arg u
  rw [hn] at hc hs
  change 17 * cos alpha = 15 at hc
  change 17 * sin alpha = 8 at hs
  constructor <;> linarith

theorem range_alpha : 1/4 ≤ alpha ∧ alpha ≤ π/2 - 1/4 := by
  have h₀ : 0 ≤ alpha := Complex.arg_nonneg_iff.mpr (by norm_num)
  have h₁ : alpha < π/2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by norm_num))
  have hs := abs_sin_sub_sin_le alpha 0
  have hc := abs_cos_sub_cos_le (π/2) alpha
  rw [sin_zero, sub_zero, sub_zero, abs_of_nonneg h₀, direction.2] at hs
  rw [cos_pi_div_two, zero_sub, abs_neg, direction.1, abs_of_pos (sub_pos.mpr h₁)] at hc
  constructor <;> linarith [(abs_le.mp hs).2, (abs_le.mp hc).2]

def bearing : Fin 5 → ℝ := ![alpha, π/2, π, π/2 + π, 2*π - alpha]

def dx : Fin 5 → ℝ := ![15/17, 0, -1, 0, 15/17]
def dy : Fin 5 → ℝ := ![8/17, 1, 0, -1, -8/17]

theorem coordinates (i : Fin 5) : cos (bearing i) = dx i ∧ sin (bearing i) = dy i := by
  fin_cases i <;> norm_num [bearing, dx, dy, Real.cos_add_pi, Real.sin_add_pi,
    Real.cos_two_pi_sub, Real.sin_two_pi_sub, direction.1, direction.2]

theorem range_bearing (i : Fin 5) : 0 ≤ bearing i ∧ bearing i + 1/1024 ≤ 2*π := by
  obtain ⟨h, h'⟩ := range_alpha
  fin_cases i <;> norm_num [bearing] <;> constructor <;> linarith [pi_gt_three]

def arcs (i : Fin 5) : AngleArc :=
  ⟨bearing i, bearing i + 1/1024, (range_bearing i).1, (range_bearing i).2, by linarith⟩

theorem separated : IsSeparatedArcs (1/1024) arcs := by
  obtain ⟨h, h'⟩ := range_alpha
  refine ⟨by norm_num, fun i => ?_, ?_, ?_⟩
  · simp [arcs]
  · intro i k hik
    fin_cases i <;> fin_cases k <;> first | contradiction | (norm_num [arcs, bearing]; linarith [pi_gt_three])
  · intro _
    change 2*π-alpha + 1/1024 + 1/1024 ≤ alpha + 2*π
    linarith

structure Cone (R d : ℝ) (i : Fin 5) (z : ℂ) : Prop where
  horiz : |z.re - d * dx i| ≤ R/64
  vert : |z.im - d * dy i| ≤ R/64

theorem in_cone (hy : ‖y‖ ≤ R/100) (hd : ‖z-y‖ ≤ 3*R) (hz : z ∈ sector y (arcs i)) :
    Cone R ‖z-y‖ i z := by
  have h : |posAngle (z-y) - bearing i| ≤ 1/1024 := by
    change bearing i < posAngle (z-y) ∧ posAngle (z-y) < bearing i + 1/1024 at hz
    exact abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have aux (u t a b : ℝ) (ht : |t| ≤ R/100) (he : ‖z-y‖ * a = u - t)
      (hat : |a-b| ≤ 1/1024) : |u - ‖z-y‖ * b| ≤ R/64 := by
    obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
    obtain ⟨ha, hb⟩ := abs_le.mp hat
    have hl := mul_le_mul_of_nonneg_left ha (norm_nonneg (z-y))
    have hu := mul_le_mul_of_nonneg_left hb (norm_nonneg (z-y))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨hc, hs⟩ := coordinates i
  constructor
  · rw [← hc]
    exact aux _ y.re _ _ ((Complex.abs_re_le_norm _).trans hy)
      (by unfold posAngle; split <;> simp [cos_add_two_pi])
      ((abs_cos_sub_cos_le _ _).trans h)
  · rw [← hs]
    exact aux _ y.im _ _ ((Complex.abs_im_le_norm _).trans hy)
      (by unfold posAngle; split <;> simp [sin_add_two_pi])
      ((abs_sin_sub_sin_le _ _).trans h)

theorem beyond (hR : 1000*T.dMax ≤ R) (hy : ‖y‖ ≤ R/100)
    (h : T.pos v ∈ sector y (arcs i)) (hd : 5*R/2 ≤ ‖T.pos v-y‖)
    (hu : ‖T.pos v-y‖ ≤ 3*R) : v ∉ disk T (2*R) := by
  intro hv
  have hp := T.dMax_pos
  obtain ⟨hx, hz⟩ := disk_bounds (by linarith) hv
  obtain ⟨ha, hb⟩ := in_cone hy hu h
  rw [abs_le] at ha hb hx hz
  fin_cases i <;> norm_num [dx,dy] at ha hb <;> linarith

theorem collar_at_exit (hR : 1000*T.dMax ≤ R) (hy : ‖y‖ ≤ R/100)
    (e : T.G.Adj v w) (hw : w ∉ disk T (2*R)) : 2*(5*R/2)/3 ≤ ‖T.pos w-y‖ := by
  by_contra! h
  have hp := T.dMax_pos
  have ht := norm_add_le (T.pos w-y) y
  rw [sub_add_cancel] at ht
  have hfar : ‖T.pos w‖ ≤ 2*R := by linarith
  exact hw (square_subset (by linarith) ⟨v, e.symm⟩ ((Complex.abs_re_le_norm _).trans hfar)
    ((Complex.abs_im_le_norm _).trans hfar))

private theorem escapes {s : ℝ} (h : Escape T (2*R) s w) : 2*R < s*(T.pos w).im := by
  obtain ⟨_, _, p, hp⟩ := h
  exact (hp _ p.start_mem_support).2

private theorem east_mem (hR : 1000*T.dMax ≤ R) (e : T.G.Adj v w)
    (hv : v ∈ disk T (2*R)) (hw : w ∉ disk T (2*R))
    (hx : 0 < (T.pos w).re) (hy : |(T.pos w).im| ≤ 2*R) :
    v ∈ side T (2*R) (east T (2*R)) ∧
    2*R < (T.pos w).re ∧ (T.pos w).re ≤ 2*R + T.dMax := by
  have hp := T.dMax_pos
  have ha : T.dMax ≤ 2*R := by linarith
  have ho : 2*R < (T.pos w).re := by
    by_contra! h
    exact hw (square_subset ha ⟨v, e.symm⟩ (by rwa [abs_of_pos hx]) hy)
  exact ⟨Finset.mem_filter.mpr ⟨hv, w, ho, e⟩, ho, by
    linarith [(edge_x (Or.inr e)).1, (abs_le.mp (disk_bounds ha hv).1).2]⟩

/-- The prescribed upper east approach stays well above the split used
in the switching argument. -/
def target (T : PeriodicTriangulation) (R : ℝ) (i : Fin 5) : Set T.V :=
  {v | v ∈ ends T R i ∧ (i = 1 → 7*R/8 ≤ (T.pos v).im)}

/-- First exit from the induced region hits its assigned side. Only the
outside vertex of the exit edge needs an angular restriction. -/
theorem exit (hR : 1000*T.dMax ≤ R) (hy : ‖y‖ ≤ R/100)
    (e : T.G.Adj v w) (hv : v ∈ disk T (2*R)) (hw : w ∉ disk T (2*R))
    (hu : ‖T.pos w-y‖ ≤ 3*R) (hc : T.pos w ∈ sector y (arcs i)) :
    v ∈ target T R (i+1) := by
  have hp := T.dMax_pos
  have ha : T.dMax ≤ 2*R := by linarith
  have hl := collar_at_exit hR hy e hw
  obtain ⟨h₁, h₂⟩ := in_cone hy hu hc
  rw [abs_le] at h₁ h₂
  have he := edge_y (Or.inr e)
  have vert (s : ℝ) (hs : s = -1 ∨ s = 1) (hx : |(T.pos w).re| ≤ 2*R)
      (hd : 0 < s*(T.pos w).im) : v ∈ side T (2*R) (Escape T (2*R) s) := by
    refine Finset.mem_filter.mpr ⟨hv, w, ?_, e⟩
    by_contra h
    apply hw
    apply (mem_disk ha).mpr
    refine ⟨⟨v, e.symm⟩, hx, ?_⟩
    rcases hs with rfl | rfl
    · exact ⟨h, fun h' => by linarith [escapes h']⟩
    · exact ⟨fun h' => by linarith [escapes h'], h⟩
  fin_cases i <;> norm_num [dx, dy] at h₁ h₂
  · obtain ⟨he', hx, hx'⟩ := east_mem hR e hv hw (by linarith)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
    exact ⟨⟨he', by change R/2 ≤ (T.pos v).im; linarith⟩, fun _ => by linarith⟩
  · exact ⟨vert 1 (Or.inr rfl) (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith),
      fun h => False.elim ((by decide : (1 : Fin 5)+1 ≠ 1) h)⟩
  · have hw' : (T.pos w).re < -(2*R) := by
      by_contra! hex
      exact hw (square_subset ha ⟨v, e.symm⟩ (abs_le.mpr ⟨hex, by linarith⟩)
        (abs_le.mpr ⟨by linarith, by linarith⟩))
    exact ⟨Finset.mem_filter.mpr ⟨hv, w, hw', e⟩, fun h => False.elim ((by decide : (2 : Fin 5)+1 ≠ 1) h)⟩
  · exact ⟨vert (-1) (Or.inl rfl) (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith),
      fun h => False.elim ((by decide : (3 : Fin 5)+1 ≠ 1) h)⟩
  · obtain ⟨he', hx, hx'⟩ := east_mem hR e hv hw (by linarith)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
    exact ⟨⟨he', abs_le.mpr ⟨by linarith, by linarith⟩⟩,
      fun h => False.elim ((by decide : (4 : Fin 5)+1 ≠ 1) h)⟩

end

end PercolationRSW.FiveQuad.Aim
