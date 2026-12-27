-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.BulkLiftCut
public import PercolationRSW.BulkLiftOrder
public import PercolationRSW.PairOrderSort

@[expose] public section

/-!
# Cyclic order of separated windows

Trim the joining paths, apply the lift comparison, and return to the
original windows. This recovers the order of contacts lost during trimming.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.BulkLift

open Set GuardAnnuli
open PairOrder (Ordered sort)

variable {m : ℕ} {a b R : ℝ} {A U V W : Fin m → Set ℂ} {i j : Fin m}
  {x y : ℂ} {p q : Fin m → ℂ} {σ : Equiv.Perm (Fin m)}

def rim (R : ℝ) (A : Set ℂ) := {x ∈ A | box x = R}

/-- A separate interval for each label, avoiding the angular cut within
that interval. The labels themselves may cross the cut in either order. -/
structure Family (R : ℝ) (A W : Fin m → Set ℂ) : Prop where
  pos : 0 < R
  connected : ∀ i, IsPreconnected (W i)
  continuous : ∀ i, ContinuousOn posAngle (W i)
  radius : ∀ i, ∀ x ∈ W i, box x = R
  separate : ∀ i j, i ≠ j → Disjoint (W i) (W j)
  covers : ∀ i, rim R (A i) ⊆ W i
  meets : ∀ i, (rim R (A i)).Nonempty

namespace Family

variable (H : Family R A W)
include H

theorem ne (hij : i ≠ j) (hx : x ∈ W i) (hy : y ∈ W j) : posAngle x ≠ posAngle y := by
  intro h
  have e : x = y := eq_of_box_angle (H.pos.trans_eq (H.radius i x hx).symm)
    ((H.radius i x hx).trans (H.radius j y hy).symm) (by rw [← coe_angle,← coe_angle,h])
  exact disjoint_left.mp (H.separate i j hij) hx (e.symm ▸ hy)

/-- Any pair of representatives determines the order on the whole windows. -/
theorem order (hij : i ≠ j) (hx : x ∈ W i) (hy : y ∈ W j) (h : posAngle x ≤ posAngle y) :
    ∀ u ∈ W i, ∀ v ∈ W j, posAngle u < posAngle v := by
  intro u hu v hv
  by_contra! hn
  obtain ⟨z,hz,he⟩ := ((H.connected i).prod (H.connected j)).intermediate_value₂
    (show (x,y) ∈ W i ×ˢ W j from ⟨hx,hy⟩) (show (u,v) ∈ W i ×ˢ W j from ⟨hu,hv⟩)
    ((H.continuous i).comp continuousOn_fst (fun _ hm => hm.1))
    ((H.continuous j).comp continuousOn_snd (fun _ hm => hm.2)) h hn
  exact H.ne hij hz.1 hz.2 he

theorem ordered (hp : ∀ i, p i ∈ W i) (hs : Monotone (fun i => posAngle (p (σ i)))) :
    Ordered W σ :=
  fun _ _ hij => H.order (σ.injective.ne hij.ne) (hp _) (hp _) (hs hij.le)

theorem contacts (h : Ordered W σ) : Ordered (fun i => rim R (A i)) σ :=
  fun _ _ hij x hx y hy => h hij x (H.covers _ hx) y (H.covers _ hy)

end Family

/-- Reindex the sorted positions by addition on the right. The original
path labels are still the values of the permutation. -/
def rotate [NeZero m] (σ : Equiv.Perm (Fin m)) (k : Fin m) : Equiv.Perm (Fin m) :=
  (Equiv.addRight k).trans σ

@[simp] theorem rotate_apply [NeZero m] (σ : Equiv.Perm (Fin m)) (k i : Fin m) :
    rotate σ k i = σ (i + k) := rfl

structure Matching (a b : ℝ) (A U V : Fin m → Set ℂ) : Prop where
  lt : a < b
  inner : Family a A U
  outer : Family b A V
  joined : ∀ i, ∀ x ∈ rim a (A i), ∀ y ∈ rim b (A i), JoinedIn (A i) x y
  disjoint : ∀ i j, i ≠ j → Disjoint (A i) (A j)

namespace Matching

variable (H : Matching a b A U V)
include H

theorem traversal (i : Fin m) : ∃ p, Traversal a b p ∧ range p ⊆ A i := by
  obtain ⟨x,hx⟩ := H.inner.meets i
  obtain ⟨y,hy⟩ := H.outer.meets i
  obtain ⟨p,hp,hs,_⟩ := cut H.lt hx.2.le hy.2.ge (H.joined i x hx y hy)
  exact ⟨p,hp,hs⟩

variable [NeZero m]

/-- Sorting outer representatives orders the full outer windows. A single
cyclic shift of that order works on the full inner windows as well. -/
theorem of_sorted (hp : ∀ i, p i ∈ V i) (hs : Monotone (fun i => posAngle (p (σ i)))) :
    ∃ k : Fin m, Ordered U (rotate σ k) ∧ Ordered V σ := by
  have hout := H.outer.ordered hp hs
  choose P hP hsub using H.traversal
  have h₀ (i) : P i 0 ∈ U i := H.inner.covers i ⟨hsub i (mem_range_self _),(hP i).start⟩
  have h₁ (i) : P i 1 ∈ V i := H.outer.covers i ⟨hsub i (mem_range_self _),(hP i).finish⟩
  obtain ⟨k,hk⟩ := cyclic (P := P ∘ σ) H.inner.pos (fun i => hP (σ i))
    (fun i j hij => (H.disjoint _ _ (σ.injective.ne hij)).mono (hsub _) (hsub _))
    (hout.strict h₁)
  exact ⟨k,H.inner.ordered (σ := rotate σ k) h₀ hk.monotone,hout⟩

theorem sorted (hp : ∀ i, p i ∈ V i) :
    ∃ k : Fin m, Ordered U (rotate (sort p) k) ∧ Ordered V (sort p) :=
  H.of_sorted hp (Tuple.monotone_sort (posAngle ∘ p))

theorem strict (hq : ∀ i, q i ∈ U i) (hp : ∀ i, p i ∈ V i) :
    ∃ k : Fin m, (StrictMono fun i => posAngle (q (sort p (i + k)))) ∧
      StrictMono fun i => posAngle (p (sort p i)) := by
  obtain ⟨k,hi,ho⟩ := H.sorted hp
  exact ⟨k,hi.strict hq,ho.strict hp⟩

theorem contacts (hp : ∀ i, p i ∈ V i) :
    ∃ k : Fin m, Ordered (fun i => rim a (A i)) (rotate (sort p) k) ∧
      Ordered (fun i => rim b (A i)) (sort p) := by
  obtain ⟨k,hi,ho⟩ := H.sorted hp
  exact ⟨k,H.inner.contacts hi,H.outer.contacts ho⟩

end Matching

end PercolationRSW.ArmSweep.Flat.BulkLift
