-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ArcTubes
public import PercolationRSW.TubeLandings

@[expose] public section

/-!
# Arbitrary landing windows at bounded radius ratios

This is the bounded-ratio part of Proposition 2.16. The same constants
work for every word of length j, every center, every admissible pair
of landing arcs and every orientation, even at a finite RSW cutoff.
-/

namespace PercolationRSW.RadialArm

open MeasureTheory ArmSeparation

noncomputable section

variable {T : PeriodicTriangulation} {p : unitInterval} {rStar L₀ : ℝ} {f : ℝ → ℝ}
  {j : ℕ} {η η' r R : ℝ}

local notation "P" => Measure.real (PeriodicTriangulation.percMeasure T p)

/-- One sequence fits both domains and both separation parameters. -/
theorem common_arcs (hj : 0 < j) (hp : 0 < η) (hp' : 0 < η')
    (h : η < 1 / (4 * (j : ℝ))) (h' : η' < 1 / (4 * (j : ℝ))) :
    ∃ I : Fin j → AngleArc, IsSeparatedArcs η I ∧ IsSeparatedArcs η' I ∧
      IsSeparatedHalfPlaneArcs η I ∧ IsSeparatedHalfPlaneArcs η' I := by
  let e := 1 / (4 * (j : ℝ))
  have he : 0 < e := hp.trans h
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have heq : 4 * (j : ℝ) * e = 1 := by unfold e; field_simp
  have hsmall : e ≤ 1/4 := by nlinarith [mul_le_mul_of_nonneg_right hj' he.le]
  let lo := fun i : Fin j => (2 * (i.val : ℝ) + 1) * e
  have lower (i : Fin j) : e ≤ lo i := by
    unfold lo
    nlinarith [show 0 ≤ (i.val : ℝ) * e by positivity]
  have upper (i : Fin j) : lo i + e ≤ 1/2 := by
    have hi : (i.val : ℝ) + 1 ≤ j := by exact_mod_cast i.isLt
    unfold lo
    linarith [mul_le_mul_of_nonneg_right hi he.le]
  let I : Fin j → AngleArc := fun i =>
    ⟨lo i, lo i + e, he.le.trans (lower i), by linarith [upper i, Real.pi_gt_three],
      lt_add_of_pos_right _ he⟩
  have both (t : ℝ) (ht : 0 < t) (hte : t < e) :
      IsSeparatedArcs t I ∧ IsSeparatedHalfPlaneArcs t I := by
    have gap : ∀ i k : Fin j, i.val + 1 = k.val → (I i).hi + t ≤ (I k).lo := by
      intro i k hik
      change lo i + e + t ≤ lo k
      unfold lo
      rw [← hik, Nat.cast_add, Nat.cast_one]
      linarith
    refine ⟨⟨ht, ?_, gap, ?_⟩, ht, ?_, gap⟩
    · intro i
      change t ≤ lo i + e - lo i
      linarith
    · intro hj
      change lo ⟨j-1, by omega⟩ + e + t ≤ lo ⟨0, hj⟩ + 2 * Real.pi
      linarith [upper ⟨j-1, by omega⟩, lower ⟨0, hj⟩, Real.pi_gt_three]
    · intro i
      exact ⟨hte.le.trans (lower i), (upper i).trans (by linarith [Real.pi_gt_three]),
        by change t ≤ lo i + e - lo i; linarith⟩
  exact ⟨I, (both η hp h).1, (both η' hp' h').1, (both η hp h).2, (both η' hp' h').2⟩

def Prepared (T : PeriodicTriangulation) (p : unitInterval) (q : ℝ)
    (E : Event T) : Prop :=
  ∃ e : Corridors T Set.univ E,
    q ≤ (T.percMeasure p).real e.black * (T.percMeasure p).real e.white

theorem Prepared.lower {q : ℝ} {E : Event T} (h : Prepared T p q E) :
    q ≤ P E := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  obtain ⟨e, he⟩ := h
  have hh := e.prob p
  rw [probReal_univ, one_mul] at hh
  exact he.trans hh

theorem Prepared.mono {q : ℝ} {E F : Event T} (h : Prepared T p q E) (hf : E ⊆ F) :
    Prepared T p q F := by
  obtain ⟨e, he⟩ := h
  exact ⟨{ e with glue := e.glue.trans hf }, he⟩

def Short (T : PeriodicTriangulation) (p : unitInterval) (j : ℕ)
    (η η' q r R : ℝ) : Prop :=
  ∀ word : Fin j → Bool,
    (∀ (x : ℂ) (I J : Fin j → AngleArc), IsSeparatedArcs η I → IsSeparatedArcs η' J →
      Prepared T p q (armEventSeparated T word I J x r R)) ∧
    ∀ (φ t : ℝ) (I J : Fin j → AngleArc),
      IsSeparatedHalfPlaneArcs η I → IsSeparatedHalfPlaneArcs η' J →
      Prepared T p q (halfPlaneArmEventSeparated T φ word I J
        (Complex.exp (φ * Complex.I) * (t : ℂ)) r R)

/-- Uniformity is fixed before the Bernoulli parameter and the cutoff.
The only numerical crossing constant used is f 4. -/
theorem short_of_rsw (T : PeriodicTriangulation) (j : ℕ) (hp : 0 < η) (hp' : 0 < η')
    (rStar : ℝ) (hf : 0 < f 4) :
    ∃ q s : ℝ, 0 < q ∧ max 1 rStar ≤ s ∧
    ∀ (p : unitInterval) (L₀ : ℝ), HasUniformEuclideanRSW T p rStar L₀ f →
      ∀ r R : ℝ, s ≤ r → 2 * r ≤ R → R ≤ 256 * r → R ≤ L₀ →
        Short T p j η η' q r R := by
  obtain ⟨a, N, ha, ha', bulk, half⟩ := exists_arc_tubes hp hp'
  refine ⟨tubeRate f N j, max (max 1 rStar) (rStar / a),
    tubeRate_pos hf N j, le_max_left _ _, ?_⟩
  intro p L₀ hrsw r R hr hR hu hL word
  have hpos : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans ((le_max_left _ _).trans hr))
  have hs : rStar ≤ a * r := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp ((le_max_right _ _).trans hr)
  have hlast : 4 * (a * r) ≤ L₀ := by linarith [mul_le_mul_of_nonneg_right ha' hpos.le]
  constructor
  · intro x I J hi hj
    exact (bulk x r R I J hpos hR hu hi hj).corridors hrsw (by linarith) hs hlast word
  · intro φ t I J hi hj
    exact (half φ t r R I J hpos hR hu hi hj).corridors hrsw (by linarith) hs hlast word

/-- Pointwise lower bounds give the unrestricted comparison as well. -/
theorem Prepared.separation {q : ℝ} {E F : Event T} (h : Prepared T p q E) (hq : 0 ≤ q) :
    q * P F ≤ P E := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  exact (mul_le_of_le_one_right hq ((measureReal_mono (Set.subset_univ F)).trans_eq
    probReal_univ)).trans h.lower

end

end PercolationRSW.RadialArm
