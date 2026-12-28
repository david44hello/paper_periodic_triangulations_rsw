-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairBarsGeometry

@[expose] public section

/-!
# Local extensions from a pair of attached bars

Use one support on each side of each arm. They may meet their own bars
and paths. The two supports for a single colour slot need no mutual
separation, and the two continuations need no direct contact.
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

local notation "𝓟" => Measure.real (PeriodicTriangulation.percMeasure T p)

local instance : IsProbabilityMeasure (T.percMeasure p) := by
  unfold PeriodicTriangulation.percMeasure
  infer_instance

variable {S U : Fin m → Finset T.V}

/-- The two clearance tests force separation even for the same arm index. -/
theorem outside_apart (ha : Valid T a h η s L na) (hab : 4*a ≤ b)
    (hi : Outside T false a (thickness h a) u S) (ho : Outside T true b (thickness h b) v U)
    (i k : Fin m) : Disjoint (S i) (U k) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hl := (hi i x hx).1
  have hr := (ho k x hy).1
  simp only [level,sign,Bool.false_eq_true,↓reduceIte] at hl hr
  linarith [ha.size.mesh,ha.size.small,T.dMax_pos]

theorem outside_disjoint (ha : Valid T a h η s L na) (hab : 4*a ≤ b)
    (hi : Outside T false a (thickness h a) u S) (ho : Outside T true b (thickness h b) v U)
    (hS : Pairwise fun i k => Disjoint (S i) (S k))
    (hU : Pairwise fun i k => Disjoint (U i) (U k)) :
    Pairwise fun i k => Disjoint (S i ∪ U i) (S k ∪ U k) := by
  intro i k hik
  rw [Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.disjoint_union_right]
  exact ⟨⟨hS hik,outside_apart ha hab hi ho i k⟩,(outside_apart ha hab hi ho k i).symm,hU hik⟩

namespace Joined

variable (e : Joined T half a b h word u v ω)

/-- A contact on the original list, with both signed depth and tangential control. -/
theorem inner_end (ha : Valid T a h η s L na) (i : Fin m) :
    ∃ x ∈ e.outer.paths i, x ∈ (e.inner i).path ∧
      η*(8*a)/5 ≤ level false a (T.pos x) ∧ level false a (T.pos x) ≤ 4*(η*(8*a))/5 ∧
      Side a (thickness h a) (faces u i) (T.pos x) ∧
      ‖(faces u i).view false a (T.pos x) - rounded a u i‖ < 9*rad η (8*a) (3/4)/4 := by
  obtain ⟨x,hx,ht⟩ := e.inner_touch i
  obtain ⟨_,hl,hr⟩ := ha.patch_info (e.inside.admissible ha.sc) ((e.inner i).support x ht)
  exact ⟨x,hx,ht,hl,hr,e.inside.cap (List.mem_reverse.mpr hx)
    (by linarith [mul_pos ha.sc.pos ha.sc.M_pos,T.dMax_pos])⟩

theorem outer_end (hb : Valid T b h η s L nb) (i : Fin m) :
    ∃ x ∈ e.outer.paths i, x ∈ (e.outer.bar i).path ∧
      η*(8*b)/5 ≤ level true b (T.pos x) ∧ level true b (T.pos x) ≤ 4*(η*(8*b))/5 ∧
      Side b (thickness h b) (faces v i) (T.pos x) ∧
      ‖(faces v i).view true b (T.pos x) - rounded b v i‖ < 9*rad η (8*b) (3/4)/4 := by
  obtain ⟨x,hx,ht⟩ := (e.outer.bar i).touch
  obtain ⟨_,hl,hr⟩ := hb.patch_info (e.outer.onGrid.admissible hb.sc) ((e.outer.bar i).support x ht)
  exact ⟨x,hx,ht,hl,hr,e.outer.onGrid.cap hx
    (by linarith [mul_pos hb.sc.pos hb.sc.M_pos,T.dMax_pos])⟩

theorem avoid_sites (ha : Valid T a h η s L na) (hb : Valid T b h η s L nb) (hab : 4*a ≤ b)
    (hi : Outside T false a (thickness h a) u S) (ho : Outside T true b (thickness h b) v U)
    (hik : i ≠ k) (hx : x ∈ S i ∪ U i) : x ∉ e.arm k := by
  intro hw
  rcases Finset.mem_union.mp hx with hs | hu
  · exact hi.avoid ha.sc ha.small e.innerAttachment hik hs
      (e.near_inner ha hb hab hw (hi i x hs).1)
  · exact ho.avoid hb.sc hb.small e.outer hik hu (e.near_outer ha hab hw (ho i x hu).1)

/-- Extend through both transverse paths. The contact premises can be
obtained from `Bar.meet` separately in each of the two moved frames. -/
theorem extend (ha : Valid T a h η s L na) (hb : Valid T b h η s L nb) (hab : 4*a ≤ b)
    (hi : Outside T false a (thickness h a) u S) (ho : Outside T true b (thickness h b) v U)
    (hs : Pairwise fun i k => Disjoint (S i ∪ U i) (S k ∪ U k))
    {A B : Fin m → Set T.V}
    (hA : ∀ i, Annular.Linked T (A i)) (hB : ∀ i, Annular.Linked T (B i))
    (hS : ∀ i, ∀ x ∈ A i, x ∈ S i) (hU : ∀ i, ∀ x ∈ B i, x ∈ U i)
    (hc : ∀ i, ∀ x ∈ A i ∪ B i, ω x = word i ∧ InDomain half (T.pos x))
    (hm : ∀ i, ∃ x ∈ (e.inner i).path, x ∈ A i)
    (hn : ∀ i, ∃ x ∈ (e.outer.bar i).path, x ∈ B i) :
    let W := fun i => e.arm i ∪ (A i ∪ B i)
    (∀ i, Annular.Linked T (W i)) ∧
    (∀ i, ∀ x ∈ W i, ω x = word i ∧ InDomain half (T.pos x)) ∧
    Pairwise fun i k => Disjoint (W i) (W k) := by
  have mem (i) (x) (hx : x ∈ A i ∪ B i) : x ∈ S i ∪ U i :=
    hx.elim (fun h => Finset.mem_union_left _ (hS i x h))
      (fun h => Finset.mem_union_right _ (hU i x h))
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨x,hx,hx'⟩ := hm i
    obtain ⟨y,hy,hy'⟩ := hn i
    change Annular.Linked T (e.arm i ∪ (A i ∪ B i))
    rw [← Set.union_assoc]
    exact ((e.linked i).union (hA i) ⟨x,Or.inr hx,hx'⟩).union (hB i)
      ⟨y,Or.inl (Or.inl (Or.inr hy)),hy'⟩
  · intro i x hx
    exact hx.elim (fun hw => ⟨e.color i x hw,e.domain ha hb i x hw⟩) (hc i x)
  · intro i k hik
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Set.disjoint_left.mp (e.disjoint hik) hx hy
    · exact e.avoid_sites ha hb hab hi ho hik.symm (mem k x hy) hx
    · exact e.avoid_sites ha hb hab hi ho hik (mem i x hx) hy
    · exact Finset.disjoint_left.mp (hs hik) (mem i x hx) (mem k x hy)

end Joined

theorem joined_stable (ha : Valid T a h η s L na) (hb : Valid T b h η s L nb) (hab : 4*a ≤ b)
    (hi : Outside T false a (thickness h a) u S) (ho : Outside T true b (thickness h b) v U)
    (half : Bool) (word : Fin m → Bool) :
    RadialArm.Stable (joined T half a b h word u v) (fun i => S i ∪ U i) word := by
  rintro c ω σ hc hd ⟨e⟩
  apply e.transfer
  intro k x hx
  have hw := e.color k x hx
  by_cases he : ω x = σ x
  · exact he.symm.trans hw
  obtain ⟨i,hc',hs⟩ := hd x he
  have hi' : i = k := by_contra fun hn => e.avoid_sites ha hb hab hi ho hn hs hx
  subst i
  exact (hc x (hw.trans hc')).trans hc'.symm

/-- Each proposed event may cover both onward tubes of one arm. -/
theorem extend_lower {E : Fin m → Event T} {D : Event T} {q : ℝ}
    (ha : Valid T a h η s L na) (hb : Valid T b h η s L nb) (hab : 4*a ≤ b)
    (hi : Outside T false a (thickness h a) u S) (ho : Outside T true b (thickness h b) v U)
    (hs : Pairwise fun i k => Disjoint (S i ∪ U i) (S k ∪ U k))
    (hq : 0 ≤ q) (hp : ∀ i, q ≤ 𝓟 (E i))
    (hd : ∀ i, DependsOnFinset (E i) (S i ∪ U i))
    (hu : ∀ i, word i = true → IsUpperSet (E i))
    (hl : ∀ i, word i = false → IsLowerSet (E i))
    (hg : joined T half a b h word u v ∩ (⋂ i, E i) ⊆ D) :
    𝓟 (joined T half a b h word u v) * q^m ≤ 𝓟 D := by
  obtain ⟨e,he⟩ := RadialArm.family_harris p E (fun i => S i ∪ U i) hs hd hu hl
    ⟨_,joined_dep ha hb hab⟩ (joined_stable ha hb hab hi ho half word) hg
  have h := gather (S := fun i => S i ∪ U i) hq hp hd hs
  rw [← he] at h
  exact (mul_le_mul_of_nonneg_left h measureReal_nonneg).trans (e.prob p)

end PercolationRSW.ArmSweep.Flat.Grid.Both
