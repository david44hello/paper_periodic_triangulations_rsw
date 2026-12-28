-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairBarsGeometry

@[expose] public section

/-!
# Quantitative spacing in the original plane

Enlarge each cap to a disk of radius one quarter of the unrounded
spacing. The margin keeps the disk on its own half-side. On that
half-side the rounded spacing excludes every other enlarged disk.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Grid.Both

open GuardAnnuli MeasureTheory
open ArmSeparation (Event)
open scoped Classical

variable {T : PeriodicTriangulation} {half : Bool} {a b h η s L : ℝ} {m na nb : ℕ}
  {p : unitInterval} {profile : ℝ → ℝ} {u v : Index m η} {i k : Fin m}
  {ω σ : T.V → Bool} {word : Fin m → Bool} {x : T.V}

variable {R : ℝ} {out : Bool} {z w : ℂ} {y : T.V}

namespace Valid

variable (hr : Valid T R h η s L na) (hu : Admissible out R (thickness h R) u)

include hr hu

theorem disk_side
    (hz : ‖(faces u i).view out R z - rounded R u i‖ ≤ rad η (8*R) (1/2)/4) :
    Side R (thickness h R) (faces u i) z := by
  have hy := abs_le.mp ((Complex.abs_im_le_norm _).trans hz)
  rw [Complex.sub_im] at hy
  obtain ⟨hl,hu'⟩ := hu.margin i
  have hm := hr.sc.rad_mono (by norm_num : (1/8 : ℝ) ≤ 1/2)
  have hw := ((faces u i).wall_iff out R (12*thickness h R) z).mp
    ⟨by linarith,by linarith⟩
  have hx := abs_le.mp ((Complex.abs_re_le_norm _).trans hz)
  rw [Complex.sub_re,Face.view_eq,show (rounded R u i).re = 8*R from rfl] at hx
  have hd := hr.sc.rad_mono (by norm_num : (1/16 : ℝ) ≤ 1/2)
  refine ⟨?_,?_,hw⟩ <;> cases out <;> simp [sign] at hx <;>
    linarith only [hx,hd,hr.small,hr.size.tp]

theorem disk_unique
    (hz : ‖(faces u i).view out R z - rounded R u i‖ ≤ rad η (8*R) (1/2)/4)
    (hw : ‖(faces u k).view out R z - rounded R u k‖ ≤ rad η (8*R) (1/2)/4) : i = k := by
  have hf := (hr.disk_side hu hz).unique (hr.disk_side hu hw) hr.size.tp
  by_contra hik
  have hs := hu.spaced i k hik hf
  rw [hf] at hz
  have hi := abs_le.mp ((Complex.abs_im_le_norm _).trans hz)
  have hk := abs_le.mp ((Complex.abs_im_le_norm _).trans hw)
  rw [Complex.sub_im] at hi hk
  rcases lt_abs.mp hs with h | h <;> linarith

theorem separated (hik : i ≠ k)
    (hz : ‖(faces u i).view out R z - rounded R u i‖ ≤ 3*rad η (8*R) (3/4))
    (hw : ‖(faces u k).view out R w - rounded R u k‖ ≤ 3*rad η (8*R) (3/4)) :
    rad η (8*R) (1/2)/8 < ‖z - w‖ := by
  by_contra! hd
  have hg := gap hr.sc
  have hp := hr.sc.rad_pos (3/4)
  refine hik (hr.disk_unique hu (i := i) (k := k) (z := z) (by linarith) ?_)
  have h := norm_sub_le_norm_sub_add_norm_sub ((faces u k).view out R z)
    ((faces u k).view out R w) (rounded R u k)
  have he : ‖(faces u k).view out R z - (faces u k).view out R w‖ = ‖z-w‖ :=
    Annular.norm_frame_sub_frame _ _ _ _
  linarith

/-- A sufficient condition on the support of a further local event. -/
theorem disk_support {S : Fin m → Finset T.V}
    (hs : ∀ i, ∀ x ∈ S i, -T.dMax < level out R (T.pos x) ∧
      ‖(faces u i).view out R (T.pos x) - rounded R u i‖ ≤ rad η (8*R) (1/2)/4) :
    Outside T out R (thickness h R) u S ∧ Pairwise fun i k => Disjoint (S i) (S k) := by
  constructor
  · intro i x hx
    refine ⟨(hs i x hx).1,?_⟩
    intro k hik _
    by_contra! he
    exact hik (hr.disk_unique hu (hs i x hx).2 (k := k)
      (by linarith [gap hr.sc,hr.sc.rad_pos (3/4)]))
  · intro i k hik
    exact Finset.disjoint_left.mpr fun x hx hy =>
      hik (hr.disk_unique hu (hs i x hx).2 (hs k x hy).2)

end Valid

private theorem height {t : ℝ} {f : Face} (hs : Side R t f z)
    (hz : 0 < z.im) : 12*t < z.im := by
  rcases f with ⟨a,b⟩
  cases a <;> cases b <;> simp [Side,Face.depth,Face.along,Axis.coord,sign] at hs <;>
    linarith

namespace Joined

variable (e : Joined T half a b h word u v ω)

theorem inner_separated (ha : Valid T a h η s L na) (hb : Valid T b h η s L nb)
    (hab : 4*a ≤ b) (hik : i ≠ k) (hx : x ∈ e.arm i) (hy : y ∈ e.arm k)
    (hl : -T.dMax < level false a (T.pos x)) (hr : -T.dMax < level false a (T.pos y)) :
    rad η (8*a) (1/2)/8 < ‖T.pos x - T.pos y‖ :=
  ha.separated (e.inside.admissible ha.sc) hik
    (e.inner_cap ha hb hab hx hl).2 (e.inner_cap ha hb hab hy hr).2

theorem outer_separated (ha : Valid T a h η s L na) (hb : Valid T b h η s L nb)
    (hab : 4*a ≤ b) (hik : i ≠ k) (hx : x ∈ e.arm i) (hy : y ∈ e.arm k)
    (hl : -T.dMax < level true b (T.pos x)) (hr : -T.dMax < level true b (T.pos y)) :
    rad η (8*b) (1/2)/8 < ‖T.pos x - T.pos y‖ :=
  hb.separated (e.outer.onGrid.admissible hb.sc) hik
    (e.outer_cap ha hb hab hx hl).2 (e.outer_cap ha hb hab hy hr).2

include e in
theorem inner_height (ha : Valid T a h η s L na) (hh : half = true)
    (hz : ‖(faces u i).view false a z - rounded a u i‖ ≤ rad η (8*a) (1/2)/4) :
    12*thickness h a < z.im := by
  have hs := ha.disk_side (e.inside.admissible ha.sc) hz
  exact height hs (e.inner_side ha hs hh)

include e in
theorem outer_height (hb : Valid T b h η s L nb) (hh : half = true)
    (hz : ‖(faces v i).view true b z - rounded b v i‖ ≤ rad η (8*b) (1/2)/4) :
    12*thickness h b < z.im := by
  have hs := hb.disk_side (e.outer.onGrid.admissible hb.sc) hz
  exact height hs (e.outer_side hb hs hh)

end Joined

end PercolationRSW.ArmSweep.Flat.Grid.Both
