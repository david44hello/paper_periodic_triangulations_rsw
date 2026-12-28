-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RouteAngles
public import PercolationRSW.BulkLiftSort

@[expose] public section

/-!
# Cyclic starts with fixed destination slots

When the least starting angle is in slot r, the slots before r occur
last in the angular order. Add one turn to their destination angles.
The two grids can require different lifts, but each original path is
assigned the same slot on both grids.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Road

open GuardAnnuli PairOrder
open Grid.Both (Valid)
open Real (pi)

variable {m n k : ℕ} {α ε a b R h η s L : ℝ} {A : Fin m → AngleArc}
  {X : Fin m → ℂ} {half out : Bool} {σ : Equiv.Perm (Fin m)} {r p q : Fin m}
  {T : PeriodicTriangulation} {u v : Grid.Index m η} {word : Fin m → Bool} {ω : T.V → Bool}

def liftMid (A : Fin m → AngleArc) (r i : Fin m) : ℝ :=
  if i < r then RadialArm.mid (A i) + 2*pi else RadialArm.mid (A i)

@[simp] theorem ray_liftMid (A : Fin m → AngleArc) (r i : Fin m) :
    ray (liftMid A r i) = ray (RadialArm.mid (A i)) := by
  unfold liftMid
  split
  · simp only [ray,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
      add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  · rfl

private theorem add_cases (i r : Fin m) :
    (i+r).val = i.val + r.val ∨ (i+r).val + m = i.val + r.val := by
  rw [Fin.val_add]
  by_cases h : i.val + r.val < m
  · exact Or.inl (Nat.mod_eq_of_lt h)
  right
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem liftMid_gap (g : Pattern A α ε) (r : Fin m) {i j : Fin m} (hij : i < j) :
    liftMid A r (i+r) < liftMid A r (j+r) ∧
    liftMid A r (j+r) < liftMid A r (i+r) + 2*pi := by
  have hi := add_cases i r
  have hj := add_cases j r
  have hm := j.isLt
  have hn := (j+r).isLt
  have hz := Nat.zero_le (i+r).val
  unfold liftMid
  split <;> split
  · have h := mid_gap g (show i+r < j+r by omega)
    constructor <;> linarith
  · omega
  · have h := mid_gap g (show j+r < i+r by omega)
    constructor <;> linarith
  · exact mid_gap g (by omega)

@[simp] theorem liftMid_zero [NeZero m] (A : Fin m → AngleArc) :
    liftMid A 0 = RadialArm.mid ∘ A := by
  funext i
  exact ite_eq_right (not_lt.mpr (Fin.zero_le i))

/-- Only the *test* for ordering enumerates slots starting at r. Both
the positions and the prescribed rays retain their original indices. -/
theorem layout_liftMid (g : Pattern A α ε) (hx : ∀ i, box (X i) = 1)
    (hb : ∀ i, 0 < posAngle (X i) ∧ posAngle (X i) < 2*pi)
    (hs : StrictMono fun i => posAngle (X (i+r))) :
    Layout false X (liftMid A r) := by
  let _ : NeZero m := ⟨((Nat.zero_le r.val).trans_lt r.isLt).ne'⟩
  exact ⟨hx,injective_of_gaps (σ := Equiv.addRight r) hb hs
    (fun _ _ hij => liftMid_gap g r hij),by simp⟩

theorem grid_layout_liftMid (g : Pattern A α ε) (hr : Valid T R h η s L n)
    (hg : Grid.Admissible out R (thickness h R) u)
    (hs : StrictMono fun i => gridAngle out u (σ (i+r))) :
    Layout false (gridPoint out 1 u ∘ σ) (liftMid A r) :=
  layout_liftMid g (fun i => gridPoint_box hr hg (σ i)) (fun i => gridPoint_angle hr hg (σ i)) hs

/-- The common permutation sends each slot to its input path label.
The two cyclic shifts merely locate the cuts in this common enumeration. -/
theorem paired_layouts (g : Pattern A α ε) (ha : Valid T a h η s L n)
    (hb : Valid T b h η s L k)
    (hi : Grid.Admissible false a (thickness h a) u)
    (ho : Grid.Admissible true b (thickness h b) v)
    (si : StrictMono fun i => gridAngle false u (σ (i+p)))
    (so : StrictMono fun i => gridAngle true v (σ (i+q))) :
    Layout false (gridPoint false 1 u ∘ σ) (liftMid A p) ∧
    Layout false (gridPoint true 1 v ∘ σ) (liftMid A q) ∧
    ∀ i, ray (liftMid A p i) = ray (RadialArm.mid (A i)) ∧
      ray (liftMid A q i) = ray (RadialArm.mid (A i)) :=
  ⟨grid_layout_liftMid g ha hi si,grid_layout_liftMid g hb ho so,
    fun i => ⟨ray_liftMid A p i,ray_liftMid A q i⟩⟩

variable [NeZero m]

/-- Starting the common slot enumeration at any offset r moves both
cuts back by r. The cut positions depend only on the two grids. -/
theorem bulk_orders (c : BulkLift.Compatible u v) (r : Fin m) :
    let σ := BulkLift.rotate (gridSort v) r
    (StrictMono fun i => gridAngle false u (σ (i + (BulkLift.shift u v - r)))) ∧
    (StrictMono fun i => gridAngle true v (σ (i + -r))) := by
  have hi := c.strict
  simp only [Function.comp_def,c.innerSort_apply] at hi
  dsimp only
  simp only [BulkLift.rotate_apply,add_assoc,sub_add_cancel,neg_add_cancel,add_zero]
  exact ⟨hi,c.outer⟩

/-- Every common rotation of the outer sort is available in the bulk. -/
theorem joined_layouts_bulk (g : Pattern A α ε) (ha : Valid T a h η s L n)
    (hb : Valid T b h η s L k) (hab : a < b) (e : Grid.Both.Joined T false a b h word u v ω)
    (r : Fin m) :
    let σ := BulkLift.rotate (gridSort v) r
    Layout false (gridPoint false 1 u ∘ σ) (liftMid A (BulkLift.shift u v - r)) ∧
    Layout false (gridPoint true 1 v ∘ σ) (liftMid A (-r)) := by
  obtain ⟨si,so⟩ := bulk_orders (BulkLift.compatible_of_joined ha hb hab e) r
  obtain ⟨li,lo,_⟩ := paired_layouts g ha hb (e.inside.admissible ha.sc)
    (e.outer.onGrid.admissible hb.sc) si so
  exact ⟨li,lo⟩

/-- Angles in the original grid labels. Only the inner bulk grid may
need a lift when the common enumeration is the outer sort. -/
def gridAngles (half out : Bool) (A : Fin m → AngleArc) (u v : Grid.Index m η) :=
  liftMid A (if half || out then 0 else BulkLift.shift u v) ∘ (gridSort v).symm

@[simp] theorem ray_gridAngles (half out : Bool) (A : Fin m → AngleArc)
    (u v : Grid.Index m η) (i : Fin m) :
    ray (gridAngles half out A u v (gridSort v i)) = ray (RadialArm.mid (A i)) := by
  simp only [gridAngles,Function.comp_apply,Equiv.symm_apply_apply,ray_liftMid]

/-- Both layouts for the original, unpermuted grids, in either domain.
The angles are fixed before choosing any path or configuration. -/
theorem joined_layouts (g : Pattern A α ε) (ha : Valid T a h η s L n)
    (hb : Valid T b h η s L k) (hab : a < b) (e : Grid.Both.Joined T half a b h word u v ω) :
    Layout half (gridPoint false 1 u) (gridAngles half false A u v) ∧
    Layout half (gridPoint true 1 v) (gridAngles half true A u v) := by
  cases half
  · have hrot : BulkLift.rotate (gridSort v) 0 = gridSort v := by ext i; simp
    have h := joined_layouts_bulk g ha hb hab e 0
    simp only [hrot,sub_zero,neg_zero,liftMid_zero] at h
    simpa [gridAngles] using And.intro h.1.unpermute h.2.unpermute
  · obtain ⟨li,lo⟩ := joined_layout_mid g ha hb hab e
    simpa [gridAngles] using And.intro li.unpermute lo.unpermute

end PercolationRSW.ArmSweep.Flat.Road
