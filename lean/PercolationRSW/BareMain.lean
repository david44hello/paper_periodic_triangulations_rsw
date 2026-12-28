-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.BareLandings

@[expose] public section

/-!
# Main theorem from fixed central paths without terminal circuits

This reduction uses two localized passes for long
annuli with at least two arms. Their last event consists of connected
sets confined near a single prescribed sequence of angles at each end.
It need not contain any guards. The two passes need not know the final
choice of landing arcs.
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
  {α : ℝ} {S : Set T.V} {v : T.V} {ψ : ℝ}

def Priced (T : PeriodicTriangulation) (θ : Parameters) (r R : ℝ) (D F : Event T) : Prop :=
  ∀ k d, ArmSeparation.Window r R k d →
    T.critMeasure.real D ≤ θ.loss * T.critMeasure.real F

theorem Passes.priced {F : Event T} (h : Passes T θ r R D F) : Priced T θ r R D F := by
  have : IsProbabilityMeasure T.critMeasure := by
    unfold critMeasure percMeasure
    infer_instance
  intro k d hw
  obtain ⟨ρ,S,B,hcut,⟨out⟩,⟨back⟩⟩ := h k d hw
  have hd := hw.gap
  have hb := ArmSeparation.two_pass out back (by positivity) (by omega)
  rw [Fintype.card_fin,Fintype.card_fin] at hb
  exact (measureReal_mono (μ := T.critMeasure) hcut).trans (hb.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) measureReal_nonneg))

theorem priced_finish {d m : ℝ} (f : AtEnds φ H x η α ε I A J U V W a b)
    (h : Rates T η δ q s) (hq : 0 < q) (ha : s ≤ a) (hd : δ ≤ ε)
    (cost : GuardPrice T ε d m) (hd' : 0 < d) (hm : m ≤ a) (hR : 6*b = R)
    (he : Priced T θ a R D (bare T H x word V ε a b)) :
    Long halfParam (setPrice θ j (mul_pos hq hd')) a R D (guarded T H x word U W δ a R) := by
  subst R
  intro k l hw
  obtain ⟨e,hcost⟩ := bare_corridors f h hq ha hd cost hd' hm word
  exact ⟨⟨_,he k l hw,e,hcost⟩⟩

theorem bare_finish {d m : ℝ} (f : AtEnds φ H x η α ε I A J U V W a b)
    (h : Rates T η δ q s) (hq : 0 < q) (ha : s ≤ a) (hd : δ ≤ ε)
    (cost : GuardPrice T ε d m) (hd' : 0 < d) (hm : m ≤ a) (hR : 6*b = R)
    (he : Passes T θ a R D (bare T H x word V ε a b)) :
    Long halfParam (setPrice θ j (mul_pos hq hd')) a R D (guarded T H x word U W δ a R) :=
  priced_finish f h hq ha hd cost hd' hm hR he.priced

/-- The fixed center pattern, its width and the approach precision
are chosen once per word. No event in the desired conclusion is an
input to either pass as its target. -/
def BareWith (T : PeriodicTriangulation)
    (pay : Parameters → ℝ → ℝ → Event T → Event T → Prop) : Prop :=
  ∀ {j : ℕ}, 2 ≤ j → ∀ w : Fin j → Bool,
    ∃ (s ε α : ℝ) (A : Fin j → AngleArc) (θ : Parameters),
      max 1 (10*(T.dMax + T.dLambda)) ≤ s ∧ 0 < ε ∧ ε ≤ 1/128 ∧ ε ≤ α/128 ∧
      IsSeparatedArcs α A ∧ IsSeparatedHalfPlaneArcs α A ∧
      (∀ x : ℂ, ∀ r R : ℝ, s ≤ r → 256*r ≤ R →
        pay θ r R (block x (armEvent T w x) r R)
          (bare T Set.univ x w (bulkEnds x A) ε r (R/6))) ∧
      ∀ φ t r R : ℝ, s ≤ r → 256*r ≤ R →
        let x := Complex.exp (φ * Complex.I) * (t : ℂ)
        pay θ r R (block x (halfPlaneArmEvent T φ w x) r R)
          (bare T (rotHalfPlane φ) x w (halfEnds φ x A) ε r (R/6))

def BareData (T : PeriodicTriangulation) : Prop := BareWith T (Passes T)

def PricedData (T : PeriodicTriangulation) : Prop := BareWith T (Priced T)

theorem BareData.priced (h : BareData T) : PricedData T := by
  intro j hj w
  obtain ⟨s,ε,α,A,θ,hs,he,he',heα,hA,hA',hb,hh⟩ := h hj w
  exact ⟨s,ε,α,A,θ,hs,he,he',heα,hA,hA',
    fun x r R hr hR => (hb x r R hr hR).priced,
    fun φ t r R hr hR => (hh φ t r R hr hR).priced⟩

theorem PricedData.guarded (h : PricedData T) (hBR : BollobasRiordanLR T) :
    GuardedData T := by
  intro j hj w μ ν hμ _ hν _
  obtain ⟨s, ε, α, A, θ, hs, he, he', heα, hA, hA', hb, hh⟩ := h hj w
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
  obtain ⟨p,m,hp',hcir⟩ := guard_price hBR he
  refine ⟨max s (max d m),δ,setPrice θ j (mul_pos hq hp'),hs.trans (le_max_left _ _),hd,hd'.trans he',
    by linarith,?_,?_⟩
  · intro x r R I J hr hR hi ho
    simp only [max_le_iff] at hr
    obtain ⟨hr',hrd,hrm⟩ := hr
    have g : Connect 0 Set.univ x η I A J (bulkEnds x I) (bulkEnds x A) (bulkEnds x J) r (R/6) :=
      ⟨⟨chart_bulk x hi hu,chart_bulk x hA hα⟩,⟨chart_bulk x hA hα,chart_bulk x ho hv⟩,
        by linarith,by linarith⟩
    exact priced_finish ⟨g,chart_bulk x hA le_rfl,he,he',heα⟩ hcost hq hrd hd'
      hcir hp' hrm (by ring) (hb x r R hr' hR)
  · intro φ t r R I J hr hR hi ho
    let x := Complex.exp (φ * Complex.I) * (t : ℂ)
    simp only [max_le_iff] at hr
    obtain ⟨hr',hrd,hrm⟩ := hr
    have g : Connect φ (rotHalfPlane φ) x η I A J
        (halfEnds φ x I) (halfEnds φ x A) (halfEnds φ x J) r (R/6) :=
      ⟨⟨chart_half φ t hi hu,chart_half φ t hA' hα⟩,
       ⟨chart_half φ t hA' hα,chart_half φ t ho hv⟩,by linarith,by linarith⟩
    exact priced_finish ⟨g,chart_half φ t hA' le_rfl,he,he',heα⟩ hcost hq hrd hd'
      hcir hp' hrm (by ring) (hh φ t r R hr' hR)

theorem BareData.guarded (h : BareData T) (hBR : BollobasRiordanLR T) :
    GuardedData T := PricedData.guarded h.priced hBR

end

end PercolationRSW.Annular.Turn

namespace PercolationRSW

/-- Conditional main theorem with the two estimates and the
central separation construction displayed explicitly. -/
theorem theorem_1_1_of_central_passes (T : PeriodicTriangulation) (hBR : BollobasRiordanLR T)
    (hReimer : ReimerInequality T PeriodicTriangulation.halfParam)
    (h : Annular.Turn.BareData T) : Theorem_1_1_Statement T :=
  theorem_1_1_of_guarded T hBR hReimer (h.guarded hBR)

end PercolationRSW
