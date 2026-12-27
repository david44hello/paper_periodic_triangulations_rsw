-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.BulkLiftGrid

@[expose] public section

/-!
# The cyclic shift as a function of the two grids

The shift is independent of the radii, the configuration and the path
witnesses.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.BulkLift

open Grid
open Grid.Both (Valid)
open PairOrder (Ordered gridPoint gridAngle gridSort gridAngle_eq grid_mem window)

variable {m : ℕ} {η : ℝ} {u v : Grid.Index m η}

private theorem unique_sort {f : Fin m → ℝ} {σ τ : Equiv.Perm (Fin m)}
    (hs : StrictMono (f ∘ σ)) (ht : Monotone (f ∘ τ)) : σ = τ := by
  apply Equiv.ext
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_contra h
    obtain ⟨j,hj⟩ := σ.surjective (τ i)
    obtain ⟨k,hk⟩ := τ.surjective (σ i)
    have hij : i < j := by
      rcases lt_trichotomy i j with h'|rfl|h'
      · exact h'
      · exact (h hj).elim
      exact (h'.ne (τ.injective ((ih j h').symm.trans hj))).elim
    have hik : i ≤ k := le_of_not_gt fun h' => h'.ne (σ.injective ((ih k h').trans hk))
    have ha : f (σ i) < f (σ j) := hs hij
    have hb : f (τ i) ≤ f (τ k) := ht hik
    rw [hj] at ha
    rw [hk] at hb
    exact ha.not_ge hb

/-- The sort defined from the inner grid alone. -/
def innerSort (u : Grid.Index m η) := Tuple.sort (gridAngle false u)

variable [NeZero m]

/-- Position in the outer sort of the first inner ray. This depends only
on the two grid indices. -/
def shift (u v : Grid.Index m η) : Fin m := (gridSort v).symm (innerSort u 0)

theorem innerSort_eq_of_strict {j : Fin m}
    (hj : StrictMono fun i => gridAngle false u (gridSort v (i + j))) :
    rotate (gridSort v) j = innerSort u :=
  unique_sort (f := gridAngle false u) (σ := rotate (gridSort v) j) (τ := innerSort u)
    hj (Tuple.monotone_sort (gridAngle false u))

theorem shift_eq_of_strict {j : Fin m}
    (hj : StrictMono fun i => gridAngle false u (gridSort v (i + j))) : shift u v = j := by
  have e := innerSort_eq_of_strict hj
  simp [shift,← e]

theorem Compatible.innerSort_eq (H : Compatible u v) :
    innerSort u = rotate (gridSort v) (shift u v) := by
  obtain ⟨j,hj⟩ := H.inner
  rw [shift_eq_of_strict hj]
  exact (innerSort_eq_of_strict hj).symm

theorem Compatible.innerSort_apply (H : Compatible u v) (i : Fin m) :
    innerSort u i = gridSort v (i + shift u v) := by rw [H.innerSort_eq,rotate_apply]

theorem Compatible.strict (H : Compatible u v) :
    StrictMono (gridAngle false u ∘ innerSort u) := by
  obtain ⟨j,hj⟩ := H.inner
  rw [H.innerSort_eq,shift_eq_of_strict hj]
  exact hj

variable {T : PeriodicTriangulation} {n k : ℕ} {a b h s L : ℝ}
  {paths : Fin m → List T.V} {z y : Fin m → ℂ} {ω : T.V → Bool} {word : Fin m → Bool}

/-- The two independently computed permutations agree up to the explicit
shift, for every joined witness with these grid indices. -/
theorem joined_sort {half : Bool} (ha : Valid T a h η s L n) (hb : Valid T b h η s L k)
    (hab : a < b) (e : Both.Joined T half a b h word u v ω) (i : Fin m) :
    innerSort u i = gridSort v (i + shift u v) :=
  (compatible_of_joined ha hb hab e).innerSort_apply i

/-- Common order of the full windows with a shift fixed by the grid pair. -/
theorem grid_sorted_shift (ha : Valid T a h η s L n) (hb : Valid T b h η s L k) (hab : a < b)
    (hi : OnGrid T false a (thickness h a) η (rev (T := T) paths) z u)
    (ho : OnGrid T true b (thickness h b) η paths y v) :
    Ordered (fun i => window false a η (faces u i) (z i)) (rotate (gridSort v) (shift u v)) ∧
      Ordered (fun i => window true b η (faces v i) (y i)) (gridSort v) := by
  obtain ⟨j,p,q⟩ := grid_sorted ha hb hab hi ho
  have hj : StrictMono fun i => gridAngle false u (gridSort v (i + j)) := by
    simpa only [gridAngle_eq ha.size.rp,rotate_apply] using p.strict (grid_mem hi)
  rw [shift_eq_of_strict hj]
  exact ⟨p,q⟩

end PercolationRSW.ArmSweep.Flat.BulkLift
