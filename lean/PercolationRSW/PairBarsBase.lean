-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatGridPaired

@[expose] public section

/-!
# The price of adding bars to both ends of one family of paths

The outer attachment retains the inner grid on the reverse lists.
The second local Harris step uses stability of that entire attachment,
so all the transverse crossings coexist on the final paths.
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

theorem joined_eq (ha : Valid T a h η s L na) (hb : Valid T b h η s L nb) (hab : a ≤ b)
    (hR : HasUniformEuclideanRSW T p s L profile) :
    joined T half a b h word u v =
      attached T true b (thickness h b) word (keep T half a h u) v ∩
        (⋂ i, crossing T false a u i (word i)) := by
  ext ω
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨e.outer⟩,Set.mem_iInter.mpr fun i => (e.inner i).crosses ha.sc.pos⟩
  · exact fun h => join ha hb hab hR h.1 (Set.mem_iInter.mp h.2)

theorem inner_lower (ha : Valid T a h η s L na) (hb : Valid T b h η s L nb) (hab : a ≤ b)
    (hR : HasUniformEuclideanRSW T p s L profile) (half : Bool) (word : Fin m → Bool)
    (u v : Index m η) :
    𝓟 (attached T true b (thickness h b) word (keep T half a h u) v) *
      profile (ratio η)^m ≤ 𝓟 (joined T half a b h word u v) := by
  by_cases hu : Admissible false a (thickness h a) u
  · let E := fun i => crossing T false a u i (word i)
    have hd := fun i => crossing_dep ha.sc hR false u i (word i)
    have hs : Pairwise fun i k => Disjoint (patch T false a u i) (patch T false a u k) :=
      fun _ _ hik => Grid.disjoint ha.sc ha.size ha.small hu hik
    have hup (i) (hi : word i = true) : IsUpperSet (E i) := by
      unfold E
      rw [hi]
      exact (tile a u i).upper ((faces u i).moved false a T)
    have hlo (i) (hi : word i = false) : IsLowerSet (E i) := by
      unfold E
      rw [hi]
      exact (tile a u i).lower ((faces u i).moved false a T)
    have dep := attached_dep hb.sc hb.size hb.small hR
      (grid_outward word (keep T half a h u) v)
    obtain ⟨e,he⟩ := RadialArm.family_harris (D := joined T half a b h word u v)
      p E _ hs hd hup hlo ⟨_,dep⟩ (stable ha hb hab half word u v)
      (joined_eq ha hb hab hR).symm.subset
    have hx := gather (E := E) (factor_pos ha.sc hR).le
      (fun i => crossing_lower ha.sc hR false u i (word i)) hd hs
    rw [← he] at hx
    exact (mul_le_mul_of_nonneg_left hx measureReal_nonneg).trans (e.prob p)
  · have hempty : attached T true b (thickness h b) word (keep T half a h u) v = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro ω ⟨e⟩
      obtain ⟨_,hg⟩ := e.keep.2.2
      exact hu (hg.admissible ha.sc)
    rw [hempty,measureReal_empty,zero_mul]
    exact measureReal_nonneg

/-- With the grids already fixed, pay one RSW factor per end per arm. -/
theorem joined_lower (ha : Valid T a h η s L na) (hb : Valid T b h η s L nb) (hab : a ≤ b)
    (hR : HasUniformEuclideanRSW T p s L profile) (half : Bool) (word : Fin m → Bool)
    (u v : Index m η) :
    𝓟 (landed T half a b h word (u,v)) * profile (ratio η)^(2*m) ≤
      𝓟 (joined T half a b h word u v) := by
  rw [two_mul,pow_add,← mul_assoc]
  refine le_trans ?_ (inner_lower ha hb hab hR half word u v)
  exact mul_le_mul_of_nonneg_right (attached_lower_of_dep hb.sc hb.size hb.small hR
    ⟨_,grid_outward word (keep T half a h u) v⟩) (pow_nonneg (factor_pos ha.sc hR).le _)

theorem card_pair (m : ℕ) (η : ℝ) :
    Fintype.card (Index m η × Index m η) =
      (8 * ArmSeparation.gridSize (SweepPass.width η)) ^ (2*m) := by
  rw [Fintype.card_prod,Grid.card,two_mul,pow_add]

/-- The grids are chosen jointly by maximizing the probability before
the bars are added. No independence between the two landings is used. -/
theorem optimal_joined (ha : Valid T a h η s L na) (hb : Valid T b h η s L nb) (hab : a ≤ b)
    (hR : HasUniformEuclideanRSW T p s L profile) (half : Bool) (word : Fin m → Bool) :
    ∃ u v : Index m η, (∀ w : Index m η × Index m η, 𝓟 (landed T half a b h word w) ≤
        𝓟 (landed T half a b h word (u,v))) ∧
      𝓟 (paired T half a b h η word) * freeFactor profile η ^ (2*m) ≤
        𝓟 (joined T half a b h word u v) := by
  let _ : Nonempty (Index m η) := ⟨fun _ => ((.east,true),⟨0,Nat.zero_lt_succ _⟩)⟩
  obtain ⟨⟨u,v⟩,hmax,hc⟩ := ArmSeparation.exists_optimal_landing p
    (landed T half a b h word) (cover ha hb half word).subset
  rw [card_pair,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at hc
  refine ⟨u,v,hmax,le_trans ?_ (joined_lower ha hb hab hR half word u v)⟩
  rw [freeFactor,div_pow,← mul_div_assoc,
    div_le_iff₀ (by unfold ArmSeparation.gridSize; positivity)]
  exact (mul_le_mul_of_nonneg_right hc
    (pow_nonneg (factor_pos ha.sc hR).le (2*m))).trans_eq (by ring)

end PercolationRSW.ArmSweep.Flat.Grid.Both
