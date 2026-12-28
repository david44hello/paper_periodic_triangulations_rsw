-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.BulkLiftFree
public import PercolationRSW.PairOrderGrid

@[expose] public section

/-!
# Cyclic compatibility of rounded bulk grids

The outer sort is exactly the physical sort on the unit square used by
`PairOrder`. The inner sort differs by one cyclic shift.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.BulkLift

open GuardAnnuli Grid
open Grid.Both (Valid)
open PairOrder (Ordered gridPoint gridAngle gridSort gridAngle_eq grid_mem window
  gridWindow gridWindow_sub drawing)

variable {T : PeriodicTriangulation} {m n k : ℕ} [NeZero m] {a b h η s L : ℝ}
  {u v : Grid.Index m η} {paths : Fin m → List T.V} {z y : Fin m → ℂ}
  {ω : T.V → Bool} {word : Fin m → Bool}

/-- The same shift sorts all points of the inner windows, with the
outer windows in the order given by the finite outer grid alone. -/
theorem grid_sorted (ha : Valid T a h η s L n) (hb : Valid T b h η s L k) (hab : a < b)
    (hi : OnGrid T false a (thickness h a) η (rev (T := T) paths) z u)
    (ho : OnGrid T true b (thickness h b) η paths y v) :
    ∃ j : Fin m, Ordered (fun i => window false a η (faces u i) (z i)) (rotate (gridSort v) j) ∧
      Ordered (fun i => window true b η (faces v i) (y i)) (gridSort v) := by
  have H := free_matching hab ha.sc hb.sc ha.size hb.size hi.toFree ho.toFree
  apply H.of_sorted (p := gridPoint true b v) (grid_mem ho)
  simp only [gridAngle_eq hb.size.rp]
  exact Tuple.monotone_sort (gridAngle true v)

/-- Compatibility is entirely a condition on the two finite grid tuples.
The shift acts on the sorted positions before applying the outer sort. -/
structure Compatible (u v : Grid.Index m η) : Prop where
  inner : ∃ j : Fin m, StrictMono (fun i => gridAngle false u (gridSort v (i + j)))
  outer : StrictMono (gridAngle true v ∘ gridSort v)

theorem compatible (ha : Valid T a h η s L n) (hb : Valid T b h η s L k) (hab : a < b)
    (hi : OnGrid T false a (thickness h a) η (rev (T := T) paths) z u)
    (ho : OnGrid T true b (thickness h b) η paths y v) : Compatible u v := by
  obtain ⟨j,p,q⟩ := grid_sorted ha hb hab hi ho
  refine ⟨⟨j,?_⟩,?_⟩
  · simpa only [gridAngle_eq ha.size.rp,rotate_apply] using p.strict (grid_mem hi)
  · simpa only [gridAngle_eq hb.size.rp,Function.comp_def] using q.strict (grid_mem ho)

theorem compatible_of_landed {half : Bool}
    (ha : Valid T a h η s L n) (hb : Valid T b h η s L k) (hab : a < b)
    (hw : ω ∈ Both.landed T half a b h word (u,v)) : Compatible u v := by
  obtain ⟨paths,y,ho,_,_,_,z,hi⟩ := hw
  exact compatible ha hb hab hi ho

/-- In particular this applies to the bulk event with `half = false`. -/
theorem compatible_of_joined {half : Bool}
    (ha : Valid T a h η s L n) (hb : Valid T b h η s L k) (hab : a < b)
    (e : Both.Joined T half a b h word u v ω) : Compatible u v :=
  compatible ha hb hab e.inside e.outer.onGrid

theorem ordered_gridWindows {half : Bool}
    (ha : Valid T a h η s L n) (hb : Valid T b h η s L k) (hab : a < b)
    (hw : ω ∈ Both.landed T half a b h word (u,v)) :
    ∃ j : Fin m, Ordered (gridWindow false a u) (rotate (gridSort v) j) ∧
      Ordered (gridWindow true b v) (gridSort v) := by
  obtain ⟨paths,y,ho,_,_,_,z,hi⟩ := hw
  obtain ⟨j,p,q⟩ := grid_sorted ha hb hab hi ho
  exact ⟨j,fun _ _ hij x hx w hw => p hij x (gridWindow_sub hi _ hx) w (gridWindow_sub hi _ hw),
    fun _ _ hij x hx w hw => q hij x (gridWindow_sub ho _ hx) w (gridWindow_sub ho _ hw)⟩

theorem ordered_contacts (ha : Valid T a h η s L n) (hb : Valid T b h η s L k) (hab : a < b)
    (hi : OnGrid T false a (thickness h a) η (rev (T := T) paths) z u)
    (ho : OnGrid T true b (thickness h b) η paths y v) :
    ∃ j : Fin m, Ordered (fun i => rim a (drawing T (paths i))) (rotate (gridSort v) j) ∧
      Ordered (fun i => rim b (drawing T (paths i))) (gridSort v) := by
  have H := free_matching hab ha.sc hb.sc ha.size hb.size hi.toFree ho.toFree
  obtain ⟨j,p,q⟩ := grid_sorted ha hb hab hi ho
  exact ⟨j,H.inner.contacts p,H.outer.contacts q⟩

/-- Restrict the finite cover to pairs of grids in cyclic correspondence. -/
theorem paired_cover (ha : Valid T a h η s L n) (hb : Valid T b h η s L k) (hab : a < b)
    (half : Bool) (word : Fin m → Bool) :
    paired T half a b h η word =
      ⋃ w : {w : Grid.Index m η × Grid.Index m η // Compatible w.1 w.2},
        Both.landed T half a b h word w.val := by
  rw [Both.cover ha hb]
  ext ω
  constructor
  · intro hw
    obtain ⟨⟨u,v⟩,hp⟩ := Set.mem_iUnion.mp hw
    exact Set.mem_iUnion.mpr ⟨⟨(u,v),compatible_of_landed ha hb hab hp⟩,hp⟩
  · intro hw
    obtain ⟨w,hp⟩ := Set.mem_iUnion.mp hw
    exact Set.mem_iUnion.mpr ⟨w.val,hp⟩

end PercolationRSW.ArmSweep.Flat.BulkLift
