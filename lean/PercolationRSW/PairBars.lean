-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairBarsCritical
public import PercolationRSW.PairBarsExtend
public import PercolationRSW.PairBarsSpacing
public import PercolationRSW.FlatCompare

@[expose] public section

/-!
# Simultaneous bar attachment in all frames

For the two-grid estimate use `optimal_joined`. For free paired arms at
criticality use `critical_joined` or `uniform_joined`. The latter works
with every embedding produced by the synchronized trial. The last two
theorems reduce the remaining comparison to nonempty, fixed-grid joined
events, with the bar and rounding factors already paid.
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

open PeriodicTriangulation

/-- One base and one price in the original critical law, simultaneously
for all translated and rotated embeddings, either domain and all words. -/
theorem uniform_joined (T : PeriodicTriangulation) (br : BollobasRiordanLR T)
    (hh : h ≤ 1/10000) (he : 0 < η) (hu : η < (2 : ℝ)^(-(48 : ℤ)))
    (hf : η ^ (1/16 : ℝ) ≤ h/100) :
    ∃ (s : ℝ) (f : ℝ → ℝ) (r₀ : ℝ), (∀ L, HasUniformEuclideanRSW T halfParam s L f) ∧
      1 ≤ r₀ ∧ 0 < freeFactor f η ∧
      ∀ (φ : ℝ) (x : ℂ) {a b : ℝ}, r₀ ≤ a → 4*a ≤ b →
        Valid (T.reframe φ x) a h η s (8*b) 0 ∧ Valid (T.reframe φ x) b h η s (8*b) 0 ∧
        ∀ {m : ℕ} (word : Fin m → Bool) (half : Bool), ∃ u v : Index m η,
          T.critMeasure.real (paired (T.reframe φ x) half a b h η word) *
              freeFactor f η ^ (2*m) ≤
            T.critMeasure.real (joined (T.reframe φ x) half a b h word u v) := by
  obtain ⟨s,f,_,hpos,rsw⟩ := critical_uniform_rsw_of_br T br
  refine ⟨s,f,max 1 (max 1 (20*s) / η),rsw,le_max_left _ _,?_,?_⟩
  · unfold freeFactor ArmSeparation.gridSize
    exact div_pos (hpos _ (ratio_pos he)).1 (by positivity)
  · intro φ x a b hr hab
    exact large_joined hh he hu hf ((rsw (8*b)).reframe φ x) hr hab le_rfl

variable {A : Fin m → AngleArc} {ε : ℝ}

/-- The outstanding estimate with transverse bars already present.
A witness of nonemptiness supplies both admissible tuples and locates
the half-sides in the chosen domain. The probability concerns the
entire joined event for those tuples. -/
def JoinedRebox (T : PeriodicTriangulation) (word : Fin m → Bool) (A : Fin m → AngleArc)
    (ε h η s C r₀ : ℝ) : Prop :=
  ∀ (φ : ℝ) (x : ℂ) (half : Bool) (a b : ℝ), r₀ ≤ a → 256*a ≤ b →
    Valid (T.reframe φ x) a h η s (8*b) 0 → Valid (T.reframe φ x) b h η s (8*b) 0 →
    ∀ (u v : Index m η), (joined (T.reframe φ x) half a b h word u v).Nonempty →
      T.critMeasure.real (joined (T.reframe φ x) half a b h word u v) ≤
        C * T.critMeasure.real (target (T.reframe φ x) half word A ε (a/32) (32*b))

theorem rebox_of_joined (br : BollobasRiordanLR T) (hh : h ≤ 1/10000)
    (he : 0 < η) (hu : η < (2 : ℝ)^(-(48 : ℤ))) (hf : η ^ (1/16 : ℝ) ≤ h/100)
    (route : ∀ (s : ℝ) (f : ℝ → ℝ), (∀ L, HasUniformEuclideanRSW T halfParam s L f) →
      ∃ C r₀ : ℝ, 0 ≤ C ∧ JoinedRebox T word A ε h η s C r₀) :
    ∃ D r₀ : ℝ, 0 ≤ D ∧ Rebox T word A ε h η D r₀ := by
  obtain ⟨s,f,r,rsw,hr,hq,paid⟩ := uniform_joined T br hh he hu hf
  obtain ⟨C,t,hC,hcost⟩ := route s f rsw
  refine ⟨C / freeFactor f η ^ (2*m),max r t,div_nonneg hC (pow_nonneg hq.le _),?_⟩
  intro φ x half a b ha hab
  obtain ⟨hr',ht⟩ := max_le_iff.mp ha
  obtain ⟨h₁,h₂,h₃⟩ := paid φ x hr' (by linarith : 4*a ≤ b)
  obtain ⟨u,v,hp⟩ := h₃ word half
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hq _)]
  refine hp.trans ?_
  rcases Set.eq_empty_or_nonempty (joined (T.reframe φ x) half a b h word u v) with he | hw
  · rw [he]
    exact (show T.critMeasure.real ∅ ≤ 0 by simp).trans (mul_nonneg hC measureReal_nonneg)
  · exact hcost φ x half a b ht hab h₁ h₂ u v hw

theorem routes_of_joined (br : BollobasRiordanLR T)
    (route : ∀ h η : ℝ, 0 < h → h ≤ 1/10000 → 0 < η → η < (2 : ℝ)^(-(48 : ℤ)) →
      η ^ (1/16 : ℝ) ≤ h/100 →
      ∀ (s : ℝ) (f : ℝ → ℝ), (∀ L, HasUniformEuclideanRSW T halfParam s L f) →
        ∃ C r₀ : ℝ, 0 ≤ C ∧ JoinedRebox T word A ε h η s C r₀) :
    Routes T word A ε :=
  fun h η hp hh he hu hf => rebox_of_joined br hh he hu hf (route h η hp hh he hu hf)

end PercolationRSW.ArmSweep.Flat.Grid.Both
