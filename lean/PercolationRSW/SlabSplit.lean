-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SlabSplitChart

@[expose] public section

/-!
# Separation in the buffered square slab

The only input specific to a stroke is its parametrization as a proper
arc. Both ambient open sets, their connected intersections with the
slab, and incidence along the entire arc follow from the square theorem.
-/

set_option autoImplicit false

noncomputable section

namespace PercolationRSW.ArmSweep.Square

open GuardAnnuli Reroute

namespace SlabSplit

open Set

variable {r R : ℝ} {γ : unitInterval → ℂ}

/-- Transfer the two sides through a square chart whose inverse coordinates
extend continuously to the plane. -/
theorem split_of_chart {A : Set ℂ} {f : Q → ℂ} {g : ℂ → Q}
    (hf : Continuous f) (hg : Continuous g) (hA : ∀ p, f p ∈ A)
    (hfg : ∀ z ∈ A, f (g z) = z) (hgf : ∀ p, g (f p) = p)
    (hin : ∀ t, γ t ∈ A) (cut : Crosscut (g ∘ γ)) :
    Split A (range γ) (f ∘ bank) (fun b => g ⁻¹' side (g ∘ γ) b) := by
  let V := side (g ∘ γ)
  obtain ⟨ho,hc,hd,hs,hcover,hfront⟩ := cut.split
  have image_side (b) : A ∩ g ⁻¹' V b = f '' V b := by
    ext z
    constructor
    · exact fun h => ⟨g z,h.2,hfg z h.1⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨hA p,show g (f p) ∈ V b by rwa [hgf]⟩
  refine ⟨fun b => (ho b).preimage hg,?_,hd.preimage g,?_,?_,?_⟩
  · intro b
    rw [image_side]
    exact (hc b).isConnected.isPreconnected.image f hf.continuousOn
  · intro b
    exact ⟨hA _,show g (f (bank b)) ∈ V b by rw [hgf]; exact hs b⟩
  · intro z hz
    change z ∉ range γ ↔ g z ∈ side (g ∘ γ) true ∪ side (g ∘ γ) false
    rw [← hcover]
    constructor
    · rintro hn ⟨t,ht⟩
      exact hn ⟨t,(hfg _ (hin t)).symm.trans ((congrArg f ht).trans (hfg z hz))⟩
    · rintro hn ⟨t,rfl⟩
      exact hn (mem_range_self t)
  · rintro _ ⟨t,rfl⟩ b
    have h : g (γ t) ∈ closure (V b) := by
      apply frontier_subset_closure
      rw [show frontier (V b) = _ from hfront b]
      exact mem_range_self t
    rw [image_side]
    exact image_closure_subset_closure_image hf ⟨_,h,hfg _ (hin t)⟩

/-- An arc strictly above the base in a closed upper half-annulus, meeting
the inner and outer rims only at its respective endpoints. -/
theorem split_band (hr : 0 < r) (h : r < R)
    (hc : Continuous γ) (hi : Function.Injective γ)
    (him : ∀ t, 0 < (γ t).im) (h₀ : box (γ 0) = r) (h₁ : box (γ 1) = R)
    (hint : ∀ t, t ≠ 0 → t ≠ 1 → r < box (γ t) ∧ box (γ t) < R) :
    ∃ U, Split (band r R) (range γ) (corner R) U := by
  have hb (t) : γ t ∈ band r R := by
    refine ⟨(him t).le,?_⟩
    by_cases e₀ : t = 0
    · rw [e₀,h₀]
      exact ⟨le_rfl,h.le⟩
    by_cases e₁ : t = 1
    · rw [e₁,h₁]
      exact ⟨h.le,le_rfl⟩
    exact ⟨(hint t e₀ e₁).1.le,(hint t e₀ e₁).2.le⟩
  have cut : Crosscut (coord r R ∘ γ) := by
    refine ⟨(continuous_coord hr h).comp hc,?_,fun t => coord_interior hr (hb t) (him t),?_,?_⟩
    · intro s t he
      exact hi ((point_coord hr h (hb s)).symm.trans
        ((congrArg (point r R) he).trans (point_coord hr h (hb t))))
    · intro t
      rw [Function.comp_apply,coord_bottom h (hb t)]
      refine ⟨fun e => ?_,fun e => e.symm ▸ h₀⟩
      by_contra ne
      have nt : t ≠ 1 := by rintro rfl; exact h.ne (e.symm.trans h₁)
      exact (hint t ne nt).1.ne' e
    · intro t
      rw [Function.comp_apply,coord_top h (hb t)]
      refine ⟨fun e => ?_,fun e => e.symm ▸ h₁⟩
      by_contra ne
      have nt : t ≠ 0 := by rintro rfl; exact h.ne (h₀.symm.trans e)
      exact (hint t nt ne).2.ne e
  have hbanks : point r R ∘ bank = corner R := funext (point_bank r R)
  rw [← hbanks]
  exact ⟨_,split_of_chart (continuous_point r R) (continuous_coord hr h)
    (point_mem hr h) (fun _ => point_coord hr h) (coord_point hr h) hb cut⟩

/-- The same result stated using the topological interior, with height
conditions only at the two endpoints. -/
theorem split_band_of_interior (hr : 0 < r) (h : r < R)
    (hc : Continuous γ) (hi : Function.Injective γ)
    (h₀ : 0 < (γ 0).im ∧ box (γ 0) = r) (h₁ : 0 < (γ 1).im ∧ box (γ 1) = R)
    (hint : MapsTo γ (Ioo 0 1) (interior (band r R))) :
    ∃ U, Split (band r R) (range γ) (corner R) U := by
  rw [interior_band hr] at hint
  have inside (t : unitInterval) (h₀ : t ≠ 0) (h₁ : t ≠ 1) : t ∈ Ioo 0 1 :=
    ⟨lt_of_le_of_ne bot_le h₀.symm,lt_of_le_of_ne le_top h₁⟩
  refine split_band hr h hc hi ?_ h₀.2 h₁.2 (fun t a b => (hint (inside t a b)).2)
  intro t
  by_cases a : t = 0
  · exact a.symm ▸ h₀.1
  by_cases b : t = 1
  · exact b.symm ▸ h₁.1
  exact (hint (inside t a b)).1

end SlabSplit

variable {T : PeriodicTriangulation} {N ε : ℝ}

/-- The topological part of the slab construction, independent of any graph. -/
theorem split_of_arc (hn : 20*T.dMax ≤ N) (he : ε ∈ Set.Icc 0 T.dMax)
    {S : Set ℂ} {γ : unitInterval → ℂ} (hc : Continuous γ) (hiγ : Function.Injective γ)
    (hs : Set.range γ = S) (him : ∀ t, 0 < (γ t).im)
    (h₀ : box (γ 0) = lo T N ε) (h₁ : box (γ 1) = hi T N ε)
    (hint : ∀ t, t ≠ 0 → t ≠ 1 → lo T N ε < box (γ t) ∧ box (γ t) < hi T N ε) :
    ∃ U, Split (slab T N ε) S (corner (hi T N ε)) U := by
  rw [← hs]
  exact SlabSplit.split_band (by unfold lo; linarith [he.1,T.dMax_pos])
    (by unfold lo hi; linarith [he.2,T.dMax_pos]) hc hiγ him h₀ h₁ hint

namespace Attachments

variable {hn : 20*T.dMax ≤ N} {he : ε ∈ Set.Icc 0 T.dMax}
local notation "K" => Reroute.Domain.belt (domain T hn he)

/-- The polygonal input can be supplied one crossing at a time, with no
side labels, complementary components or local incidence data. -/
theorem polygonCuts_of_arcs (P : Attachments T hn he)
    (arcs : ∀ a : List K, Crossing (domain T hn he) (a.map Subtype.val) →
      ∃ γ : unitInterval → ℂ, Continuous γ ∧ Function.Injective γ ∧
        Set.range γ = P.stroke a ∧ (∀ t, 0 < (γ t).im) ∧
        box (γ 0) = lo T N ε ∧ box (γ 1) = hi T N ε ∧
        ∀ t, t ≠ 0 → t ≠ 1 → lo T N ε < box (γ t) ∧ box (γ t) < hi T N ε) :
    P.PolygonCuts := by
  intro a ha
  obtain ⟨γ,hc,hiγ,hs,him,h₀,h₁,hint⟩ := arcs a ha
  exact split_of_arc hn he hc hiγ hs him h₀ h₁ hint

end Attachments

end PercolationRSW.ArmSweep.Square
