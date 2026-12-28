-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RouteWitness

@[expose] public section

/-!
# Gluing the routes on both sides of the paired event
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Road

open GuardAnnuli Grid PairOrder RadialArm PeriodicTriangulation
open Grid.Both (Valid Joined)
open Annular (Ends Linked CrossingSet)
open Annular.Turn (Chart Bare)
open scoped Classical

variable {T : PeriodicTriangulation} {half : Bool} {m n k : ℕ}
  {R h s L a b α ε η : ℝ} {i : Fin m} {x : T.V}
  {u v : Grid.Index m η} {θ ψ B D : Fin m → ℝ} {A : Fin m → AngleArc}
  {ω : T.V → Bool} {word : Fin m → Bool} {P Q : Fin m → Set T.V}
  {σ : Equiv.Perm (Fin m)}

variable (g : Pattern A α ε) (ha : Valid T a h η s L n)
  (hb : Valid T b h η s L k) (hab : 4*a ≤ b) (e : Joined T half a b h word u v ω)
  (hi : ∀ i, Link T half false a ε u θ B word i ω (e.inner i).path (P i))
  (ho : ∀ i, Link T half true b ε v ψ D word i ω (e.outer.bar i).path (Q i))
  (ti : ∀ i, ray (θ (σ i)) = ray ((ends half A).axis i))
  (to' : ∀ i, ray (ψ (σ i)) = ray ((ends half A).axis i))

def union (e : Joined T half a b h word u v ω) (P Q : Fin m → Set T.V) (i : Fin m) :=
  e.arm i ∪ (P i ∪ Q i)

include ha hb hab hi ho

theorem unified :
    (∀ i, Linked T (union e P Q i)) ∧
    (∀ i, ∀ x ∈ union e P Q i, ω x = word i ∧ InDomain half (T.pos x)) ∧
    Pairwise fun i j => Disjoint (union e P Q i) (union e P Q j) := by
  apply e.extend ha hb hab (outside ha.size.rp half false ε _ u θ B)
    (outside hb.size.rp half true ε _ v ψ D)
    (separate ha.size.rp hab half ε u v θ ψ B D)
    (fun i => (hi i).chain) (fun i => (ho i).chain)
    (fun i => (hi i).inside) (fun i => (ho i).inside)
    _ (fun i => (hi i).hit) (fun i => (ho i).hit)
  intro i x hx
  rcases hx with hx|hx
  · exact ⟨(hi i).color x hx,domain ha.size.rp ((hi i).inside x hx)⟩
  · exact ⟨(ho i).color x hx,domain hb.size.rp ((ho i).inside x hx)⟩

theorem union_bounds (hx : x ∈ union e P Q i) :
    4*(a/32) ≤ ‖T.pos x-0‖ ∧ ‖T.pos x-0‖ ≤ 5*(32*b/6)/4 := by
  rw [sub_zero]
  rcases hx with hx|hx|hx
  · have h := old_bounds e ha hb hab hx
    constructor <;> linarith [ha.size.rp,hb.size.rp]
  · have h := inner_bounds ha.size.rp ((hi i).inside x hx)
    constructor <;> linarith [ha.size.rp]
  · have h := outer_bounds hb.size.rp ((ho i).inside x hx)
    constructor <;> linarith [ha.size.rp]

theorem union_support (hx : x ∈ union e P Q i) :
    x ∈ Annular.band T 0 (6*(a/32)) (32*b/6) := by
  have h := union_bounds ha hb hab e hi ho hx
  have adj : ∃ w, T.G.Adj x w := by
    rcases hx with hx|hx|hx
    · exact ArmSweep.Square.incident_of_ball (Finset.mem_filter.mp (e.mem_band ha hb hab hx)).1
    · exact incident ((hi i).inside _ hx)
    · exact incident ((ho i).inside _ hx)
  obtain ⟨w,hw⟩ := adj
  exact Finset.mem_filter.mpr ⟨T.mem_ballVertsFinset_of_adj _ _ hw (by linarith [hb.size.rp]),
    by linarith [ha.size.rp],by linarith [hb.size.rp]⟩

include g ti in
theorem union_first (hx : x ∈ union e P Q (σ i)) (h : ‖T.pos x-0‖ ≤ 9*(a/32)) :
    T.pos x ∈ (ends half A).area i := by
  rw [sub_zero] at h
  rcases hx with hx|hx|hx
  · linarith [(old_bounds e ha hb hab hx).1,ha.size.rp]
  · exact in_sector g ha.size.rp ((hi (σ i)).inside x hx) (by simp; linarith) (ti i)
  · linarith [(outer_bounds hb.size.rp ((ho (σ i)).inside x hx)).1,ha.size.rp]

include g to' in
theorem union_last (hx : x ∈ union e P Q (σ i)) (h : 2*(32*b/6)/3 ≤ ‖T.pos x-0‖) :
    T.pos x ∈ (ends half A).area i := by
  rw [sub_zero] at h
  rcases hx with hx|hx|hx
  · linarith [(old_bounds e ha hb hab hx).2,hb.size.rp]
  · linarith [(inner_bounds ha.size.rp ((hi (σ i)).inside x hx)).2,ha.size.rp]
  · exact in_sector g hb.size.rp ((ho (σ i)).inside x hx) (by simp; linarith) (to' i)

include g ti to' in
theorem joined_target : ω ∈ target T half (word ∘ σ) A ε (a/32) (32*b) := by
  have near (i) := (hi (σ i)).near ha.size.rp (ti i)
  have far (i) := (ho (σ i)).far hb.size.rp (to' i)
  obtain ⟨hlink,hm,hd⟩ := unified ha hb hab e hi ho
  have H : Bare T ω (plane half) 0 (word ∘ σ) (ends half A) ε
      (a/32) (32*b/6) (union e P Q ∘ σ) := by
    refine ⟨?_,fun i j hij => hd (σ.injective.ne hij),fun i _ hx =>
      union_support ha hb hab e hi ho (i := σ i) hx,
      fun i _ hx => union_bounds ha hb hab e hi ho (i := σ i) hx,
      fun i _ hx => union_first g ha hb hab e hi ho ti (i := i) hx,
      fun i _ hx => union_last g ha hb hab e hi ho to' (i := i) hx,?_,?_⟩
    · intro i
      obtain ⟨y,hy,hny,_⟩ := near i
      obtain ⟨w,hw,hfw,_⟩ := far i
      exact ⟨hlink _,fun x hx => (hm _ x hx).1,fun x hx => plane_mem.mpr (hm _ x hx).2,
        ⟨y,Or.inr (Or.inl hy),hny⟩,w,Or.inr (Or.inr hw),hfw⟩
    · intro i
      obtain ⟨x,hx,_,hc⟩ := near i
      exact ⟨x,Or.inr (Or.inl hx),hc⟩
    · intro i
      obtain ⟨x,hx,_,hc⟩ := far i
      exact ⟨x,Or.inr (Or.inr hx),hc⟩
  cases half <;> exact ⟨_,H⟩

omit ha hb hab hi ho in
theorem paid_join [NeZero m] (g : Pattern A α ε) (ha : Valid T a h η s L n)
    (hb : Valid T b h η s L k) (hab : 4*a ≤ b)
    (e : Joined T half a b h word u v ω)
    (hx : ∀ i, ω ∈ paid T half false a ε u (gridAngles half false A u v) B word i)
    (hy : ∀ i, ω ∈ paid T half true b ε v (gridAngles half true A u v) D word i) :
    ω ∈ target T half (word ∘ gridSort v) A ε (a/32) (32*b) := by
  choose P hp using fun i => link (e.inner i) (hx i)
  choose Q hq using fun i => link (e.outer.bar i) (hy i)
  exact joined_target g ha hb hab e hp hq (fun i => by rw [axis,ray_gridAngles])
    (fun i => by rw [axis,ray_gridAngles])

end PercolationRSW.ArmSweep.Flat.Road
