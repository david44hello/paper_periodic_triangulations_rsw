-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairOrderSort
public import PercolationRSW.FlatGridPaired

@[expose] public section

/-!
# One permutation for a pair of rounded grids

The sorting key uses the physical ray of each outer bin on the unit
square. It depends only on the finite outer grid tuple. The same order
holds for continuous windows about the bins, for the exact marks and for
all contacts of the original paths.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.PairOrder

open GuardAnnuli Grid
open Grid.Both (Valid)

variable {T : PeriodicTriangulation} {m n k : ℕ} {a b h η s L R t : ℝ} {out : Bool}
  {u v : Grid.Index m η} {paths : Fin m → List T.V} {z y : Fin m → ℂ}
  {i : Fin m} {x : ℂ} {ω : T.V → Bool} {word : Fin m → Bool}

/-- Physical centers, in the common coordinates of the half-plane. -/
def gridPoint (out : Bool) (R : ℝ) (u : Grid.Index m η) := marks out R (faces u) (rounded R u)

def gridAngle (out : Bool) (u : Grid.Index m η) := posAngle ∘ gridPoint out 1 u

def gridSort (v : Grid.Index m η) := sort (gridPoint true 1 v)

private theorem scale_foot (f : Face) (out : Bool) (R y : ℝ) :
    foot out R f (R*y) = (R : ℂ) * foot out 1 f y := by
  have e : f.origin out R = (R : ℂ) * f.origin out 1 := by
    unfold Face.origin
    cases f.direction out <;> cases out <;> apply Complex.ext <;>
      simp [Axis.back,sign] <;> ring
  have z : (⟨8*R,R*y⟩ : ℂ) = (R : ℂ) * (⟨8*1,y⟩ : ℂ) := by
    apply Complex.ext <;> simp
    ring
  rw [foot,foot,Annular.unframe,Annular.unframe,e,z]
  ring

theorem gridPoint_eq (out : Bool) (R : ℝ) (u : Grid.Index m η) (i : Fin m) :
    gridPoint out R u i = (R : ℂ) * gridPoint out 1 u i := by
  have e : (rounded R u i).im = R * (rounded 1 u i).im := by
    simp only [rounded]
    ring
  unfold gridPoint marks
  rw [e,scale_foot]

theorem gridAngle_eq (hR : 0 < R) (out : Bool) (u : Grid.Index m η) (i : Fin m) :
    posAngle (gridPoint out R u i) = gridAngle out u i := by
  rw [gridPoint_eq,posAngle,Complex.arg_ofReal_mul hR]
  rfl

theorem grid_mem (h : OnGrid T out R t η paths z u) (i : Fin m) :
    gridPoint out R u i ∈ window out R η (faces u i) (z i) := by
  apply foot_mem
  rw [abs_sub_comm]
  linarith [h.near_im i,abs_nonneg ((z i).im - (rounded R u i).im)]

/-- A physical exit interval covering the projection of every site of
the transverse patch along the normal to its face. -/
def gridWindow (out : Bool) (R : ℝ) (u : Grid.Index m η) (i : Fin m) : Set ℂ :=
  {x | ((faces u i).view out R x).re = 8*R ∧
    |((faces u i).view out R x).im - (rounded R u i).im| ≤ 3*rad η (8*R) (3/4)}

theorem gridWindow_sub (h : OnGrid T out R t η paths z u) (i : Fin m) :
    gridWindow out R u i ⊆ window out R η (faces u i) (z i) := by
  rintro x ⟨hx,hd⟩
  have hn := abs_le.mp (h.near_im i)
  rw [abs_le] at hd
  rw [← foot_view hx]
  apply foot_mem
  rw [abs_le]
  constructor <;> linarith

theorem gridWindow_contact (h : OnGrid T out R t η paths z u) (sz : Size T R t)
    (hx : x ∈ drawing T (paths i)) (he : box x = R) : x ∈ gridWindow out R u i := by
  obtain ⟨hr,hd⟩ := contact (h.window i) sz hx he
  have hn := abs_le.mp (h.near_im i)
  rw [abs_lt] at hd
  refine ⟨hr,abs_le.mpr ?_⟩
  constructor <;> linarith

theorem patch_project {w : T.V} (hw : w ∈ patch T out R u i) :
    foot out R (faces u i) ((faces u i).view out R (T.pos w)).im ∈
      gridWindow out R u i := by
  have hd := (Complex.abs_im_le_norm _).trans (patch_near hw)
  unfold gridWindow
  rw [Set.mem_ofPred_eq,view_foot]
  exact ⟨rfl,hd⟩

/-- Entire rounded windows are sorted. The chosen permutation is independent
of both radii, the configuration, arm colors and the path witnesses. -/
theorem grid_sorted (ha : Valid T a h η s L n) (hb : Valid T b h η s L k) (hab : a < b)
    (hi : OnGrid T false a (thickness h a) η (rev (T := T) paths) z u)
    (ho : OnGrid T true b (thickness h b) η paths y v)
    (hh : ∀ i, ∀ w ∈ paths i, 0 < (T.pos w).im) :
    Ordered (fun i => window false a η (faces u i) (z i)) (gridSort v) ∧
    Ordered (fun i => window true b η (faces v i) (y i)) (gridSort v) := by
  have H := free_matching hab ha.sc hb.sc ha.size hb.size hi.toFree ho.toFree hh
  apply H.of_sorted (p := gridPoint true b v) (grid_mem ho)
  simp only [gridAngle_eq hb.size.rp]
  exact Tuple.monotone_sort (gridAngle true v)

/-- Conditions on the two finite grid tuples alone. -/
structure Compatible (u v : Grid.Index m η) : Prop where
  inner : StrictMono (gridAngle false u ∘ gridSort v)
  outer : StrictMono (gridAngle true v ∘ gridSort v)
  inner_upper : ∀ i, 0 < (gridPoint false 1 u i).im
  outer_upper : ∀ i, 0 < (gridPoint true 1 v i).im

theorem compatible (ha : Valid T a h η s L n) (hb : Valid T b h η s L k) (hab : a < b)
    (hi : OnGrid T false a (thickness h a) η (rev (T := T) paths) z u)
    (ho : OnGrid T true b (thickness h b) η paths y v)
    (hh : ∀ i, ∀ w ∈ paths i, 0 < (T.pos w).im) : Compatible u v := by
  have H := free_matching hab ha.sc hb.sc ha.size hb.size hi.toFree ho.toFree hh
  obtain ⟨p,q⟩ := grid_sorted ha hb hab hi ho hh
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [gridAngle_eq ha.size.rp,Function.comp_def] using p.strict (grid_mem hi)
  · simpa only [gridAngle_eq hb.size.rp,Function.comp_def] using q.strict (grid_mem ho)
  · intro i
    have hu := H.inner.upper i _ (grid_mem hi i)
    rw [gridPoint_eq,Complex.im_ofReal_mul] at hu
    exact pos_of_mul_pos_right hu ha.size.rp.le
  · intro i
    have hu := H.outer.upper i _ (grid_mem ho i)
    rw [gridPoint_eq,Complex.im_ofReal_mul] at hu
    exact pos_of_mul_pos_right hu hb.size.rp.le

/-- A landed half-plane event with incompatible grid indices is empty. -/
theorem compatible_of_landed (ha : Valid T a h η s L n) (hb : Valid T b h η s L k) (hab : a < b)
    (hw : ω ∈ Both.landed T true a b h word (u,v)) : Compatible u v := by
  obtain ⟨paths,y,ho,_,_,hh,z,hi⟩ := hw
  exact compatible ha hb hab hi ho (fun i w hw => hh i w hw rfl)

theorem compatible_of_joined (ha : Valid T a h η s L n) (hb : Valid T b h η s L k) (hab : a < b)
    (e : Both.Joined T true a b h word u v ω) : Compatible u v :=
  compatible ha hb hab e.inside e.outer.onGrid (fun i w hw => e.pair.domain i w hw rfl)

theorem ordered_gridWindows (ha : Valid T a h η s L n) (hb : Valid T b h η s L k) (hab : a < b)
    (hw : ω ∈ Both.landed T true a b h word (u,v)) :
    Ordered (gridWindow false a u) (gridSort v) ∧ Ordered (gridWindow true b v) (gridSort v) := by
  obtain ⟨paths,y,ho,_,_,hh,z,hi⟩ := hw
  obtain ⟨p,q⟩ := grid_sorted ha hb hab hi ho (fun i w hw => hh i w hw rfl)
  exact ⟨fun _ _ hij x hx y hy => p hij x (gridWindow_sub hi _ hx) y (gridWindow_sub hi _ hy),
    fun _ _ hij x hx y hy => q hij x (gridWindow_sub ho _ hx) y (gridWindow_sub ho _ hy)⟩

end PercolationRSW.ArmSweep.Flat.PairOrder
