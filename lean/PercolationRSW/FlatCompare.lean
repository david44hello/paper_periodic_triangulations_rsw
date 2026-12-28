-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatRelative

@[expose] public section

/-!
# Synchronized separation from local window routing and radial growth

The source event, trial schedules, prices, terminal guards and final
corridors are all accounted for here. Only the two estimates stated in
the hypotheses are used, with the ordinary radial price chosen first.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat

open Annular Annular.Turn PeriodicTriangulation

variable {T : PeriodicTriangulation} {φ ε α h η r R s a b K C : ℝ} {x : ℂ}
  {j k d : ℕ} {word : Fin j → Bool} {A : Fin j → AngleArc} {half : Bool}

structure Pattern (A : Fin j → AngleArc) (α ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1/128
  narrow : ε ≤ α/128
  bulk : IsSeparatedArcs α A
  upper : IsSeparatedHalfPlaneArcs α A

/-- One uniform loss for each choice of the two tolerances. All radii
in the comparison have fixed ratios to the free landing radii. -/
def Routes (T : PeriodicTriangulation) (word : Fin j → Bool) (A : Fin j → AngleArc)
    (ε : ℝ) : Prop :=
  ∀ h η : ℝ, 0 < h → h ≤ 1/10000 → 0 < η → η < (2 : ℝ)^(-(48 : ℤ)) →
    η^(1/16 : ℝ) ≤ h/100 → ∃ C s : ℝ, 0 ≤ C ∧ Rebox T word A ε h η C s

def Routing (T : PeriodicTriangulation) : Prop :=
  ∀ {j : ℕ}, 2 ≤ j → ∀ w : Fin j → Bool,
    ∃ (A : Fin j → AngleArc) (α ε : ℝ), Pattern A α ε ∧ Routes T w A ε

theorem Growth.raise (hg : Growth T word A ε K a) (hs : a ≤ s) : Growth T word A ε K s :=
  fun φ x half pos i r R hr => hg φ x half pos i r R (hs.trans hr)

theorem Rebox.raise (hb : Rebox T word A ε h η C b) (hs : b ≤ s) :
    Rebox T word A ε h η C s :=
  fun φ x half r R hr => hb φ x half r R (hs.trans hr)

/-- Any positive numerical loss can be bounded by a pair of cost
parameters. Only their product bound is used in a synchronized proof. -/
theorem loss_exists (hC : 0 < C) : ∃ θ : Parameters, C ≤ θ.loss := by
  let c : ArmSeparation.Costs := ⟨1,C,1,0,le_rfl,hC.le,zero_lt_one,le_rfl,by norm_num⟩
  refine ⟨⟨c,c,1,0,1,zero_lt_one⟩,le_trans ?_ (le_max_right _ _)⟩
  change C ≤ c.bound 1 * c.bound 0
  simp only [c,ArmSeparation.Costs.bound,Nat.cast_one,Nat.cast_zero]
  linarith

theorem comparison (br : BollobasRiordanLR T) (re : ReimerInequality T halfParam)
    (g : Pattern A α ε) (hK : 1 ≤ K) (growth : Growth T word A ε K s)
    (routes : Routes T word A ε) :
    ∃ (s' : ℝ) (θ : Parameters), max 1 (10*(T.dMax+T.dLambda)) ≤ s' ∧
      (∀ x : ℂ, ∀ r R : ℝ, s' ≤ r → 256*r ≤ R →
        Priced T θ r R (block x (armEvent T word x) r R)
          (bare T Set.univ x word (bulkEnds x A) ε r (R/6))) ∧
      ∀ φ t r R : ℝ, s' ≤ r → 256*r ≤ R →
        let x := Complex.exp (φ * Complex.I) * (t : ℂ)
        Priced T θ r R (block x (halfPlaneArmEvent T φ word x) r R)
          (bare T (rotHalfPlane φ) x word (halfEnds φ x A) ε r (R/6)) := by
  obtain ⟨s₀,_,h₀⟩ := uniform_bare_pair_sum br g.pos (by linarith [g.pos,g.narrow] : 2*ε ≤ α)
  obtain ⟨δ,hδ,h₁⟩ := h₀ j K hK
  obtain ⟨h,η,a,hh,hb,he,hu,hfit,ha,sum⟩ := uniform_first_sum T br re hδ
  obtain ⟨C,b,hC,hbox⟩ := routes h η hh hb he hu hfit
  obtain ⟨L,hL,pay⟩ := h₁ C hC
  obtain ⟨θ,hθ⟩ := loss_exists hL
  let s' := max a (max s₀ (max s b))
  have core (φ : ℝ) (x : ℂ) (half : Bool) (pos : Positioned half φ x)
      {H : Set ℂ} {U : Ends j} (chart : Chart φ H x α A U)
      (eq : ∀ r R, target (T.reframe φ x) half word A ε r R =
        bare T H x word U ε r (R/6))
      (r R : ℝ) (hr : s' ≤ r) :
      Priced T θ r R (source (T.reframe φ x) half word r R)
        (bare T H x word U ε r (R/6)) := by
    intro k d hw
    simp only [s',max_le_iff] at hr
    have hg := growth.raise (le_max_left s b)
    have hq := hbox.raise (le_max_right s b)
    have cost := charge (φ := φ) (x := x) hg hq pos hC (max_le hr.2.2.1 hr.2.2.2) hw
    rw [eq] at cost
    exact (pay chart word hr.2.1 hw (sum φ x word half hr.1 hw) cost).trans
      (mul_le_mul_of_nonneg_right hθ MeasureTheory.measureReal_nonneg)
  refine ⟨s',θ,ha.trans (le_max_left _ _),?_,?_⟩
  · intro x r R hr _
    have h := core 0 x false rfl (chart_bulk x g.bulk le_rfl)
      (fun _ _ => target_bulk) r R hr
    rwa [source_bulk] at h
  · intro φ t r R hr _
    have h := core φ _ true ⟨t,rfl⟩ (chart_half φ t g.upper le_rfl)
      (fun _ _ => target_half (boundary_point φ t)) r R hr
    rwa [source_half (boundary_point φ t)] at h

theorem Routing.priced (h : Routing T) (br : BollobasRiordanLR T)
    (re : ReimerInequality T halfParam)
    (grow : ∀ {j : ℕ} (word : Fin j → Bool) {A : Fin j → AngleArc} {α ε : ℝ},
      Pattern A α ε → ∃ K s : ℝ, 1 ≤ K ∧ Growth T word A ε K s) :
    PricedData T := by
  intro j hj w
  obtain ⟨A,α,ε,g,route⟩ := h hj w
  obtain ⟨K,s,hK,gs⟩ := grow w g
  obtain ⟨s',θ,hs,hb,hh⟩ := comparison br re g hK gs route
  exact ⟨s',ε,α,A,θ,hs,g.pos,g.small,g.narrow,g.bulk,g.upper,hb,hh⟩

end PercolationRSW.ArmSweep.Flat
