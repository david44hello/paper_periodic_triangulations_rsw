-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RouteJoin
public import PercolationRSW.OuterCharge

@[expose] public section

/-!
# Paying for all the routed windows

There are finitely many pairs of rounded grids. Their normalized paths
are determined before the scale and the translated embedding are chosen.
Take a common positive lower price and a common base length over all
realizable normalized curves.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Road

open GuardAnnuli Grid PairOrder RadialArm PeriodicTriangulation MeasureTheory
open Grid.Both (Valid Joined joined)
open Annular (Bound)
open scoped Classical

variable {T : PeriodicTriangulation} {out half : Bool} {m n k : ℕ}
  {R h s L a b α ε η q : ℝ} {i : Fin m}
  {u v : Grid.Index m η} {θ ψ B D : Fin m → ℝ} {A : Fin m → AngleArc}
  {ω : T.V → Bool} {word : Fin m → Bool} {profile : ℝ → ℝ} {p : unitInterval}

theorem paid_dep :
    DependsOnFinset (paid T half out R ε u θ B word i) (sites T half out R ε u θ B i) :=
  RouteTube.depends

theorem joined_cost [NeZero m] (g : Pattern A α ε) (ha : Valid T a h η s L n)
    (hb : Valid T b h η s L k) (hab : 4*a ≤ b) (hq : 0 < q)
    (hi : ∀ i, Bound p (word i)
      (paid T half false a ε u (gridAngles half false A u v) B word i) q)
    (ho : ∀ i, Bound p (word i)
      (paid T half true b ε v (gridAngles half true A u v) D word i) q) :
    (T.percMeasure p).real (joined T half a b h word u v) * (q*q)^m ≤
      (T.percMeasure p).real (target T half (word ∘ gridSort v) A ε (a/32) (32*b)) := by
  let E := fun i => paid T half false a ε u (gridAngles half false A u v) B word i ∩
    paid T half true b ε v (gridAngles half true A u v) D word i
  have cost (i) : Bound p (word i) (E i) (q*q) := (hi i).inter (ho i)
  apply Both.extend_lower (E := E) ha hb hab
    (outside ha.size.rp half false ε _ u (gridAngles half false A u v) B)
    (outside hb.size.rp half true ε _ v (gridAngles half true A u v) D)
    (separate ha.size.rp hab half ε u v _ _ B D)
    (mul_pos hq hq).le (fun i => (cost i).lower)
  · intro i ω σ he
    exact and_congr (paid_dep _ _ fun x hx => he x (Finset.mem_union_left _ hx))
      (paid_dep _ _ fun x hx => he x (Finset.mem_union_right _ hx))
  · intro i he
    have hm := (cost i).mono
    rw [he] at hm
    exact hm.upper
  · intro i he
    have hm := (cost i).mono
    rw [he] at hm
    exact hm.lower
  · rintro ξ ⟨⟨e⟩,hξ⟩
    exact paid_join g ha hb hab e (B := B) (D := D)
      (fun i => (Set.mem_iInter.mp hξ i).1) (fun i => (Set.mem_iInter.mp hξ i).2)

section Uniform

variable [NeZero m]

private abbrev Key (m : ℕ) (η : ℝ) :=
  Bool × Bool × Grid.Index m η × Grid.Index m η × Fin m

private def endsAt (x : Key m η) := if x.2.1 then x.2.2.2.1 else x.2.2.1

private def direction (A : Fin m → AngleArc) (x : Key m η) :=
  gridAngles x.1 x.2.1 A x.2.2.1 x.2.2.2.1

private def usable (A : Fin m → AngleArc) (ε : ℝ) (x : Key m η) :=
  Nonempty (RouteTube.Data x.2.1 (endsAt x) x.2.2.2.2
    (area x.1 x.2.1 (endsAt x) (direction A x) ε x.2.2.2.2)
    (endZone x.2.1 (direction A x x.2.2.2.2) ε))

private def criterion (A : Fin m → AngleArc) (ε s : ℝ) (profile : ℝ → ℝ)
    (x : Key m η) (B R₀ q : ℝ) : Prop :=
  usable A ε x → ∀ R ≥ R₀, ∀ {T : PeriodicTriangulation} {p : unitInterval} {L : ℝ},
    HasUniformEuclideanRSW T p s L profile → 4*R ≤ L → ∀ c : Bool,
    Bound p c (RouteTube.event T x.2.1 R B (endsAt x) x.2.2.2.2
      (area x.1 x.2.1 (endsAt x) (direction A x) ε x.2.2.2.2)
      (endZone x.2.1 (direction A x x.2.2.2.2) ε) c) q

private theorem common (A : Fin m → AngleArc) (ε s η : ℝ) (hf : 0 < profile 4) :
    ∃ (B : Key m η → ℝ) (R₀ q : ℝ), 0 < R₀ ∧ 0 < q ∧
      ∀ x, criterion A ε s profile x (B x) R₀ q := by
  have pick (x : Key m η) : ∃ B R₀ q : ℝ, 0 < R₀ ∧ 0 < q ∧ criterion A ε s profile x B R₀ q := by
    by_cases hx : usable A ε x
    · obtain ⟨B,_,r,hr,q,hq,h⟩ := (Classical.choice hx).uniform_of_cutoff hf s
      exact ⟨B,r,q,hr,hq,fun _ => h⟩
    · exact ⟨1,1,1,zero_lt_one,zero_lt_one,fun hu => (hx hu).elim⟩
  choose B r q hr hq hp using pick
  have : Nonempty (Grid.Index m η) := ⟨fun _ => ((.east,true),⟨0,Nat.zero_lt_succ _⟩)⟩
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ q Finset.univ_nonempty
  refine ⟨B,r k,q j,hr k,hq j,?_⟩
  intro x hx R hR T p L h hl c
  have e := hp x hx R ((hk x (Finset.mem_univ _)).trans hR) h hl c
  exact ⟨e.mono,e.dep,(hq j).le,(hj x (Finset.mem_univ _)).trans e.lower⟩

/-- The same constant works for every translated and rotated copy.
Thus the choice of normalized curves costs no compactness assumption
on the family of triangulations. -/
theorem joined_routes (T : PeriodicTriangulation) (word : Fin m → Bool)
    (g : Pattern A α ε) : Both.JoinedPermRoutes T word A ε := by
  intro h η _ _ he hu _ s f rsw
  have hs : Small η ε := ⟨he,hu.le.trans (by norm_num),g.pos,g.small⟩
  obtain ⟨B,R₀,q,h₀,hq,cost⟩ := common A ε s η ((rsw 1).2.1 4 (by norm_num)).1
  have hqq := pow_pos (mul_pos hq hq) m
  refine ⟨((q*q)^m)⁻¹,R₀,by positivity,?_⟩
  intro φ x half a b _ hr hab ha hb u v hw
  obtain ⟨ω,⟨e⟩⟩ := hw
  have hab' : a < b := by linarith
  obtain ⟨li,lo⟩ := joined_layouts g ha hb hab' e
  let I := fun i => B (half,false,u,v,i)
  let O := fun i => B (half,true,u,v,i)
  have U : HasUniformEuclideanRSW (T.reframe φ x) halfParam s (8*b) f :=
    (rsw _).reframe _ _
  refine ⟨gridSort v,?_⟩
  rw [inv_mul_eq_div,le_div_iff₀ hqq]
  apply joined_cost (T := T.reframe φ x) (p := halfParam) (B := I) (D := O)
    g ha hb (by linarith) hq
  · intro i
    exact cost (half,false,u,v,i) (data li hs ha (e.inside.admissible ha.sc) i)
      a hr U (by linarith) (word i)
  · intro i
    exact cost (half,true,u,v,i) (data lo hs hb (e.outer.onGrid.admissible hb.sc) i)
      b (by linarith) U (by linarith) (word i)

end Uniform
end PercolationRSW.ArmSweep.Flat.Road
