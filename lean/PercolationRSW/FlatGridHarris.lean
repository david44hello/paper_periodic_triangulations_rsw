-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatGridBars
public import PercolationRSW.RadialArmSeparation

@[expose] public section

/-!
# Local Harris for multiple moved tiles

The crossing events are all events of the same product space. Each uses
its own view of the embedding for RSW. The supports and old arms are
compared in the original graph, including the two edge endpoints.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Grid

open MeasureTheory GuardAnnuli ArmSeparation
open scoped Classical

variable {T : PeriodicTriangulation} {out : Bool} {R t η s L : ℝ} {m l : ℕ}
  {p : unitInterval} {profile : ℝ → ℝ} {u : Index m η} {i k : Fin m}
  {paths : Fin m → List T.V} {z : Fin m → ℂ} {v : T.V}
  {word : Fin m → Bool} {ω : T.V → Bool} {c : Bool} {K : Keep T m}
  {S : Fin m → Finset T.V}

local notation "𝓟" => Measure.real (PeriodicTriangulation.percMeasure T p)

local instance : IsProbabilityMeasure (T.percMeasure p) := by
  unfold PeriodicTriangulation.percMeasure
  infer_instance

/-- A support for arm i may touch its own cap. It must avoid the caps of
the other arms on the half-sides on which those caps actually lie. -/
def Clear (T : PeriodicTriangulation) (out : Bool) (R t : ℝ) (u : Index m η)
    (S : Fin m → Finset T.V) : Prop :=
  ∀ i, ∀ v ∈ S i, -T.dMax < level out R (T.pos v) ∧ ∀ k, i ≠ k →
    Side R t (faces u k) (T.pos v) →
    9*rad η (8*R) (3/4)/4 ≤ ‖(faces u k).view out R (T.pos v) - rounded R u k‖

theorem clear (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hu : Admissible out R t u) :
    Clear T out R t u (patch T out R u) := by
  intro i v hv
  have hs := patch_side sc hsmall hu hv
  refine ⟨by linarith [(patch_level ht hs hv).1,T.dMax_pos,mul_pos sc.pos sc.M_pos],?_⟩
  intro k hik hk
  linarith [far sc hu hik (hs.unique hk ht.tp) hv,sc.rad_pos (3/4)]

theorem Clear.avoid (h : Clear T out R t u S) (hg : OnGrid T out R t η paths z u)
    (hik : i ≠ k) (hv : v ∈ S i) : v ∉ paths k := by
  intro hk
  obtain ⟨h₁,h₂⟩ := hg.cap hk (h i v hv).1
  exact h₂.not_ge ((h i v hv).2 k hik h₁)

theorem Clear.stable (h : Clear T out R t u S) (word : Fin m → Bool) (K : Keep T m) :
    RadialArm.Stable (grid T out R t word K u) S word := by
  rintro c ω σ hc hd ⟨paths,z,hg,hcol,hK⟩
  refine ⟨paths,z,hg,?_,hK⟩
  intro k v hv
  have hω := hcol k v hv
  by_cases he : ω v = σ v
  · exact he.symm.trans hω
  obtain ⟨i,hi,hs⟩ := hd v he
  have hik : i = k := by_contra fun hn => h.avoid hg hn hs hv
  subst i
  exact (hc v (hω.trans hi)).trans hi.symm

theorem crossing_dep (sc : Scales s L η (8*R) l) (hR : HasUniformEuclideanRSW T p s L profile)
    (out : Bool) (u : Index m η) (i : Fin m) (c : Bool) :
    DependsOnFinset (crossing T out R u i c) (patch T out R u i) :=
  (tile R u i).depends (T := (faces u i).moved out R T) (inside sc hR out u i) c

theorem crossing_lower (sc : Scales s L η (8*R) l) (hR : HasUniformEuclideanRSW T p s L profile)
    (out : Bool) (u : Index m η) (i : Fin m) (c : Bool) :
    profile (ratio η) ≤ 𝓟 (crossing T out R u i c) :=
  (tile R u i).rsw (T := (faces u i).moved out R T)
    (hR.reframe _ _) (fits sc u i) c

theorem factor_pos (sc : Scales s L η (8*R) l) (hR : HasUniformEuclideanRSW T p s L profile) :
    0 < profile (ratio η) := (hR.2.1 _ (ratio_pos sc.pos)).1

/-- Joint lower bound for any disjoint family on the original vertices. -/
theorem gather {E : Fin m → Event T} {q : ℝ}
    (hq : 0 ≤ q) (hb : ∀ i, q ≤ 𝓟 (E i))
    (hd : ∀ i, DependsOnFinset (E i) (S i)) (hs : Pairwise fun i k => Disjoint (S i) (S k)) :
    q^m ≤ 𝓟 (⋂ i, E i) := by
  have dep (A : Finset (Fin m)) : DependsOnFinset (⋂ i ∈ A, E i) (A.biUnion S) := by
    intro ω σ he
    simp only [Set.mem_iInter]
    exact forall₂_congr fun i hi => hd i ω σ fun v hv =>
      he v (Finset.mem_biUnion.mpr ⟨i,hi,hv⟩)
  suffices h : ∀ A : Finset (Fin m), q^A.card ≤ 𝓟 (⋂ i ∈ A, E i) by
    simpa only [Finset.card_univ,Fintype.card_fin,Finset.mem_univ,Set.iInter_true] using h Finset.univ
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have he : Disjoint (S i) (A.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun k hk => hs (fun h => hi (h ▸ hk))
    have heq : (⋂ k ∈ insert i A, E k) = E i ∩ (⋂ k ∈ A, E k) := by ext; simp
    rw [heq,Finset.card_insert_of_notMem hi,pow_succ',
      percMeasure_inter_eq_mul_of_disjoint T p he (hd i) (dep A)]
    exact mul_le_mul (hb i) ih (pow_nonneg hq _) measureReal_nonneg

/-- This variant accepts subsequent crossings too, provided each arm's
combined support is clear and the combined supports are disjoint. -/
theorem Clear.corridors {E : Fin m → Event T} {D : Event T} {q : ℝ}
    (h : Clear T out R t u S) (hq : 0 ≤ q) (hb : ∀ i, q ≤ 𝓟 (E i))
    (hd : ∀ i, DependsOnFinset (E i) (S i)) (hs : Pairwise fun i k => Disjoint (S i) (S k))
    (hu : ∀ i, word i = true → IsUpperSet (E i)) (hl : ∀ i, word i = false → IsLowerSet (E i))
    (ha : ∃ P, DependsOnFinset (grid T out R t word K u) P)
    (hg : grid T out R t word K u ∩ (⋂ i, E i) ⊆ D) :
    ∃ e : Corridors T (grid T out R t word K u) D, q^m ≤ 𝓟 e.black * 𝓟 e.white := by
  obtain ⟨e,he⟩ := RadialArm.family_harris p E S hs hd hu hl ha (h.stable word K) hg
  exact ⟨e,he.symm ▸ gather hq hb hd hs⟩

theorem corridors (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hR : HasUniformEuclideanRSW T p s L profile)
    (hu : Admissible out R t u) (ha : ∃ P, DependsOnFinset (grid T out R t word K u) P) :
    ∃ e : Corridors T (grid T out R t word K u) (attached T out R t word K u),
      profile (ratio η)^m ≤ 𝓟 e.black * 𝓟 e.white := by
  refine (clear sc ht hsmall hu).corridors (E := fun i => crossing T out R u i (word i))
    (factor_pos sc hR).le (fun i => crossing_lower sc hR out u i (word i))
    (fun i => crossing_dep sc hR out u i (word i))
    (fun _ _ hik => disjoint sc ht hsmall hu hik) ?_ ?_ ha ?_
  · intro i hi
    rw [hi]
    exact (tile R u i).upper ((faces u i).moved out R T)
  · intro i hi
    rw [hi]
    exact (tile R u i).lower ((faces u i).moved out R T)
  · exact fun _ h => attach sc ht hsmall hR h.1 (Set.mem_iInter.mp h.2)

theorem grid_empty (sc : Scales s L η (8*R) l) (h : ¬Admissible out R t u)
    (word : Fin m → Bool) (K : Keep T m) : grid T out R t word K u = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro ω ⟨_,_,hg,_⟩
  exact h (hg.admissible sc)

theorem attached_lower_of_dep (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hR : HasUniformEuclideanRSW T p s L profile)
    (ha : ∃ P, DependsOnFinset (grid T out R t word K u) P) :
    𝓟 (grid T out R t word K u) * profile (ratio η)^m ≤ 𝓟 (attached T out R t word K u) := by
  by_cases hu : Admissible out R t u
  · obtain ⟨e,he⟩ := corridors sc ht hsmall hR hu ha
    exact (mul_le_mul_of_nonneg_left he measureReal_nonneg).trans (e.prob p)
  · rw [grid_empty sc hu,measureReal_empty,zero_mul]
    exact measureReal_nonneg

end PercolationRSW.ArmSweep.Flat.Grid
