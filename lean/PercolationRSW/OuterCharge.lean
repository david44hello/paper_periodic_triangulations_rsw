-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairBars

@[expose] public section

/-!
# Local routing with a permutation of the word

Each fixed pair of grids may use its own permutation. The estimate is
for the whole joined event, so the permutation is fixed before sampling
a configuration. Choosing one pair of grids costs the same bar and
rounding factors as for routing in the original order.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat

open MeasureTheory PeriodicTriangulation

variable {T : PeriodicTriangulation} {m : ℕ} {word : Fin m → Bool}
  {A : Fin m → AngleArc} {ε h η : ℝ}

/-- The comparison needed at one successful trial, after paying for grids. -/
def PermRebox (T : PeriodicTriangulation) (word : Fin m → Bool) (A : Fin m → AngleArc)
    (ε h η C r₀ : ℝ) : Prop :=
  ∀ (φ : ℝ) (x : ℂ) (half : Bool) (a b : ℝ), Positioned half φ x → r₀ ≤ a → 256*a ≤ b →
    ∃ π : Equiv.Perm (Fin m),
      T.critMeasure.real (paired (T.reframe φ x) half a b h η word) ≤
        C * T.critMeasure.real (target (T.reframe φ x) half (word ∘ π) A ε (a/32) (32*b))

def PermRoutes (T : PeriodicTriangulation) (word : Fin m → Bool) (A : Fin m → AngleArc)
    (ε : ℝ) : Prop :=
  ∀ h η : ℝ, 0 < h → h ≤ 1/10000 → 0 < η → η < (2 : ℝ)^(-(48 : ℤ)) →
    η^(1/16 : ℝ) ≤ h/100 → ∃ C r₀ : ℝ, 0 ≤ C ∧ PermRebox T word A ε h η C r₀

namespace Grid.Both

/-- A deterministic choice such as sorting the outer grid is sufficient.
Only nonempty joined events in the two canonical frames need routing. -/
def JoinedPermRebox (T : PeriodicTriangulation) (word : Fin m → Bool) (A : Fin m → AngleArc)
    (ε h η s C r₀ : ℝ) : Prop :=
  ∀ (φ : ℝ) (x : ℂ) (half : Bool) (a b : ℝ), Positioned half φ x → r₀ ≤ a → 256*a ≤ b →
    Valid (T.reframe φ x) a h η s (8*b) 0 → Valid (T.reframe φ x) b h η s (8*b) 0 →
    ∀ (u v : Index m η), (joined (T.reframe φ x) half a b h word u v).Nonempty →
      ∃ π : Equiv.Perm (Fin m),
        T.critMeasure.real (joined (T.reframe φ x) half a b h word u v) ≤
          C * T.critMeasure.real (target (T.reframe φ x) half (word ∘ π) A ε (a/32) (32*b))

/-- The local price and base scale may depend on the test parameters
and the available uniform rectangle estimate. -/
def JoinedPermRoutes (T : PeriodicTriangulation) (word : Fin m → Bool)
    (A : Fin m → AngleArc) (ε : ℝ) : Prop :=
  ∀ h η : ℝ, 0 < h → h ≤ 1/10000 → 0 < η → η < (2 : ℝ)^(-(48 : ℤ)) →
    η^(1/16 : ℝ) ≤ h/100 →
    ∀ (s : ℝ) (f : ℝ → ℝ), (∀ L, HasUniformEuclideanRSW T halfParam s L f) →
      ∃ C r₀ : ℝ, 0 ≤ C ∧ JoinedPermRebox T word A ε h η s C r₀

theorem permRebox_of_joined (br : BollobasRiordanLR T) (hh : h ≤ 1/10000)
    (he : 0 < η) (hu : η < (2 : ℝ)^(-(48 : ℤ))) (hf : η^(1/16 : ℝ) ≤ h/100)
    (route : ∀ (s : ℝ) (f : ℝ → ℝ), (∀ L, HasUniformEuclideanRSW T halfParam s L f) →
      ∃ C r₀ : ℝ, 0 ≤ C ∧ JoinedPermRebox T word A ε h η s C r₀) :
    ∃ D r₀ : ℝ, 0 ≤ D ∧ PermRebox T word A ε h η D r₀ := by
  obtain ⟨s,f,r,rsw,_,hq,paid⟩ := uniform_joined T br hh he hu hf
  obtain ⟨C,t,hC,hcost⟩ := route s f rsw
  refine ⟨C / freeFactor f η ^ (2*m),max r t,div_nonneg hC (pow_nonneg hq.le _),?_⟩
  intro φ x half a b pos ha hab
  obtain ⟨hr,ht⟩ := max_le_iff.mp ha
  obtain ⟨h₁,h₂,h₃⟩ := paid φ x hr (by linarith : 4*a ≤ b)
  obtain ⟨u,v,hp⟩ := h₃ word half
  rcases Set.eq_empty_or_nonempty (joined (T.reframe φ x) half a b h word u v) with hz | hw
  · refine ⟨1,?_⟩
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hq _)]
    rw [hz] at hp
    exact hp.trans ((show T.critMeasure.real ∅ ≤ 0 by simp).trans
      (mul_nonneg hC measureReal_nonneg))
  · obtain ⟨π,hπ⟩ := hcost φ x half a b pos ht hab h₁ h₂ u v hw
    refine ⟨π,?_⟩
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hq _)]
    exact hp.trans hπ

theorem JoinedPermRoutes.paired (route : JoinedPermRoutes T word A ε)
    (br : BollobasRiordanLR T) : PermRoutes T word A ε :=
  fun h η hp hh he hu hf => permRebox_of_joined br hh he hu hf (route h η hp hh he hu hf)

end Grid.Both

end PercolationRSW.ArmSweep.Flat
