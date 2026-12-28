-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.TurningJoin
public import PercolationRSW.FloodPay

@[expose] public section

/-!
# Separation with just one pair of fixed landing patterns

The only separation input here is on the central region between 6r
and R/6. It uses one and the same sequence of angles on both boundaries,
in the plane and in the rotated half-plane. All choices of the prescribed
terminal arcs, their widths and the costs of reaching them come afterwards.
-/

namespace PercolationRSW.Annular.Turn

open MeasureTheory RadialArm RadialArm.ArcTubes PeriodicTriangulation
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {j : ℕ} {φ a b s R r t η δ ε : ℝ} {x z : ℂ}
  {H : Set ℂ} {I J : Fin j → AngleArc} {U V W : Ends j} {i : Fin j}
  {ω : T.V → Bool} {word : Fin j → Bool} {c : Bool}

variable {A : Fin j → AngleArc} {L P Q : Fin j → Set T.V} {q : ℝ}
  {θ : Parameters} {D : Event T}

variable (g : Connect φ H x η I A J U V W a b)

include g in
theorem corridors (h : Rates T η δ q s) (hq : 0 < q) (ha : s ≤ a)
    (hd : δ ≤ ε) (hs : ε ≤ 1/128) (word : Fin j → Bool) :
    ∃ e : ArmSeparation.Corridors T (centerEvent T H x word V ε a b)
        (guarded T H x word U W δ a (6*b)),
      (q*q)^j ≤ T.critMeasure.real e.black * T.critMeasure.real e.white := by
  let P := paid T φ H x I A U V word δ a
  let Q := paid T φ H x A J V W word δ b
  have hb : s ≤ b := by linarith [g.far,g.pos]
  refine combine (p := fun i => P i ∩ Q i) (mul_pos hq hq)
    (fun i => (h g.left ha word i).inter (h g.right hb word i))
    ?_ (disjoint g) ⟨_,center_dep⟩ (stable g) ?_
  · intro i ω σ he
    exact and_congr (piece_dep ω σ fun v hv => he v (Finset.mem_union_left _ hv))
      (piece_dep ω σ fun v hv => he v (Finset.mem_union_right _ hv))
  · rintro ω ⟨⟨L,hl⟩,he⟩
    have h₁ (i) := (Set.mem_iInter.mp he i).1
    have h₂ (i) := (Set.mem_iInter.mp he i).2
    choose l hleft using h₁
    choose p hright using h₂
    exact ⟨_,bundle g hl hleft hright hd hs⟩

/-- The two localized passes ending at F. No prescribed arcs or final
corridor occur here. -/
def Passes (T : PeriodicTriangulation) (θ : Parameters) (r R : ℝ) (E F : Event T) : Prop :=
  ∀ k d, ArmSeparation.Window r R k d →
    ∃ (ρ : T.V → ℝ) (S B : Event T), E ⊆ S ∧
      Nonempty (ArmSeparation.Pass T halfParam (Fin θ.outerCount) θ.outward
        .outer ρ (2^k) d S B) ∧
      Nonempty (ArmSeparation.Pass T halfParam (Fin θ.innerCount) θ.inward
        .inner ρ (2^k) d B F)

def setPrice (θ : Parameters) (j : ℕ) {q : ℝ} (hq : 0 < q) : Parameters :=
  {θ with mass := (q*q)^j, pos := pow_pos (mul_pos hq hq) _}

include g in
theorem finish (h : Rates T η δ q s) (hq : 0 < q) (ha : s ≤ a)
    (hd : δ ≤ ε) (hs : ε ≤ 1/128) (hR : 6*b = R)
    (he : Passes T θ a R D (centerEvent T H x word V ε a b)) :
    Long halfParam (setPrice θ j hq) a R D (guarded T H x word U W δ a R) := by
  subst R
  intro k d hw
  obtain ⟨ρ,S,B,hcut,⟨out⟩,⟨back⟩⟩ := he k d hw
  obtain ⟨e,hcost⟩ := corridors g h hq ha hd hs word
  exact ⟨CentralRoute.of_passes hw ⟨ρ,S,B,_,hcut,out,back,e,hcost⟩⟩

/-- The residual construction. One pattern may be selected separately
for each word. It need not depend on either final tolerance. -/
def FixedData (T : PeriodicTriangulation) : Prop :=
  ∀ {j : ℕ}, 2 ≤ j → ∀ w : Fin j → Bool,
    ∃ (s ε α : ℝ) (A : Fin j → AngleArc) (θ : Parameters),
      max 1 (10*(T.dMax + T.dLambda)) ≤ s ∧ 0 < ε ∧ ε ≤ 1/128 ∧
      IsSeparatedArcs α A ∧ IsSeparatedHalfPlaneArcs α A ∧
      (∀ x : ℂ, ∀ r R : ℝ, s ≤ r → 256*r ≤ R →
        Passes T θ r R (block x (armEvent T w x) r R)
          (centerEvent T Set.univ x w (bulkEnds x A) ε r (R/6))) ∧
      ∀ φ t r R : ℝ, s ≤ r → 256*r ≤ R →
        let x := Complex.exp (φ * Complex.I) * (t : ℂ)
        Passes T θ r R (block x (halfPlaneArmEvent T φ w x) r R)
          (centerEvent T (rotHalfPlane φ) x w (halfEnds φ x A) ε r (R/6))

theorem FixedData.guarded (h : FixedData T) (hBR : BollobasRiordanLR T) :
    GuardedData T := by
  intro j hj w μ ν hμ _ hν _
  obtain ⟨s, ε, α, A, θ, hs, he, he', hA, hA', hb, hh⟩ := h hj w
  let η := min μ (min ν α)
  have hp : 0 < η := lt_min hμ (lt_min hν hA.1)
  have hu : η ≤ μ := min_le_left _ _
  have hv : η ≤ ν := (min_le_right _ _).trans (min_le_left _ _)
  have hα : η ≤ α := (min_le_right _ _).trans (min_le_right _ _)
  let δ := min ε (η/128)
  have hd : 0 < δ := lt_min he (by positivity)
  have hd' : δ ≤ ε := min_le_left _ _
  have hw : δ ≤ η/128 := min_le_right _ _
  obtain ⟨q,d,hq,hd₀,hcost⟩ := rates hBR hd (hd'.trans he') hw
  refine ⟨max s d,δ,setPrice θ j hq,hs.trans (le_max_left _ _),hd,hd'.trans he',
    by linarith,?_,?_⟩
  · intro x r R I J hr hR hi ho
    obtain ⟨hr',hrd⟩ := max_le_iff.mp hr
    have g : Connect 0 Set.univ x η I A J (bulkEnds x I) (bulkEnds x A) (bulkEnds x J) r (R/6) :=
      ⟨⟨chart_bulk x hi hu,chart_bulk x hA hα⟩,⟨chart_bulk x hA hα,chart_bulk x ho hv⟩,
        by linarith,by linarith⟩
    exact finish g hcost hq hrd hd' he' (by ring) (hb x r R hr' hR)
  · intro φ t r R I J hr hR hi ho
    let x := Complex.exp (φ * Complex.I) * (t : ℂ)
    obtain ⟨hr',hrd⟩ := max_le_iff.mp hr
    have g : Connect φ (rotHalfPlane φ) x η I A J
        (halfEnds φ x I) (halfEnds φ x A) (halfEnds φ x J) r (R/6) :=
      ⟨⟨chart_half φ t hi hu,chart_half φ t hA' hα⟩,
       ⟨chart_half φ t hA' hα,chart_half φ t ho hv⟩,by linarith,by linarith⟩
    exact finish g hcost hq hrd hd' he' (by ring) (hh φ t r R hr' hR)

end

end PercolationRSW.Annular.Turn

namespace PercolationRSW

theorem theorem_1_1_of_fixed_landings (T : PeriodicTriangulation)
    (hBR : BollobasRiordanLR T) (hReimer : ReimerInequality T PeriodicTriangulation.halfParam)
    (h : Annular.Turn.FixedData T) : Theorem_1_1_Statement T :=
  theorem_1_1_of_guarded T hBR hReimer (h.guarded hBR)

end PercolationRSW
