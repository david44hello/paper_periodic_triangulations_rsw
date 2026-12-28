-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.OuterChargeSum
public import PercolationRSW.PairColorBare

@[expose] public section

/-!
# Restoring the prescribed word in the reserved annulus

Run the synchronized comparison between `4*r` and `R/4`. The original
ordered block restricts to this smaller block, with the continuation
retained. The permutation estimate then uses the reserved space at both
ends. For short spans the prior already gives the original word.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat

open Annular Annular.Turn PeriodicTriangulation MeasureTheory
open ArmSeparation (Window)

variable {T : PeriodicTriangulation} {ε α r R : ℝ} {j k d : ℕ}
  {word : Fin j → Bool} {A : Fin j → AngleArc} {half : Bool}

/-- The smallest ratio forced by the window is `2^(d+2)`.
Ten doublings suffice to retain ratio 256 after reserving both ends. -/
theorem window_four (hw : Window r R k d) (hd : 10 ≤ d) :
    Window (4*r) (R/4) (k+2) (d-4) := by
  have hr := (PairSchedule.window_pos hw).1
  have span : (2 : ℝ)^10 * (2*r) ≤ R/2 :=
    (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd)
      hw.near.1 (by positivity) (by positivity)).trans hw.far.2
  have hf := hw.far
  rw [show (2 : ℝ)^d = 2^(d-4) * 2^4 by
    rw [← pow_add,Nat.sub_add_cancel (by omega : 4 ≤ d)]] at hf
  refine ⟨by linarith,?_,?_,by omega⟩
  · rw [pow_add]
    constructor <;> linarith only [hw.near.1,hw.near.2]
  · rw [pow_add]
    constructor <;> linarith only [hf.1,hf.2]

theorem source_four (hr : 0 < r) (hR : 0 < R) :
    source T half word r R ⊆ source T half word (4*r) (R/4) := by
  unfold source
  split <;> exact block_mono (by linarith) (by linarith)

/-- The two cut tests are on the original embedding, for the axes of
the same pattern used for the local estimate. The outer argument of
`WindowCuts` is the actual outer radius of the bare landing. -/
def PatternCuts (T : PeriodicTriangulation) (A : Fin j → AngleArc) (ε : ℝ) : Prop :=
  ∃ s : ℝ,
    (∀ x : ℂ, ∀ r R : ℝ, s ≤ r → 4096*r ≤ R →
      PairColor.WindowCuts T x 0 (bulkEnds x A) ε r (R/6)) ∧
    ∀ φ t r R : ℝ, s ≤ r → 4096*r ≤ R →
      let x := Complex.exp (φ * Complex.I) * (t : ℂ)
      PairColor.WindowCuts T x φ (halfEnds φ x A) ε r (R/6)

/-- The prior and the first-success sum use the same window throughout
each comparison. Only the final change of word uses the extra space. -/
theorem PermRoutes.priced (route : PermRoutes T word A ε)
    (br : BollobasRiordanLR T) (re : ReimerInequality T halfParam)
    (g : Pattern A α ε) (cuts : PatternCuts T A ε) :
    ∃ (s : ℝ) (θ : Parameters), max 1 (10*(T.dMax+T.dLambda)) ≤ s ∧
      (∀ x : ℂ, ∀ r R : ℝ, s ≤ r → 256*r ≤ R →
        Priced T θ r R (block x (armEvent T word x) r R)
          (bare T Set.univ x word (bulkEnds x A) ε r (R/6))) ∧
      ∀ φ t r R : ℝ, s ≤ r → 256*r ≤ R →
        let x := Complex.exp (φ * Complex.I) * (t : ℂ)
        Priced T θ r R (block x (halfPlaneArmEvent T φ word x) r R)
          (bare T (rotHalfPlane φ) x word (halfEnds φ x A) ε r (R/6)) := by
  obtain ⟨a,L,ha,hL,compare⟩ := route.compare br re g
  obtain ⟨b,K,_,hK,restore⟩ := PairColor.bare_permutation br g.pos g.small g.narrow j
  obtain ⟨c,bulk,upper⟩ := cuts
  obtain ⟨θ,hθ⟩ := loss_exists (mul_pos hL (zero_lt_one.trans_le hK))
  let s := max a (max b c)
  have core (φ : ℝ) (x : ℂ) (half : Bool) (pos : Positioned half φ x)
      {H : Set ℂ} {U : Ends j} (chart : Chart φ H x α A U)
      (eq : ∀ w r R, target (T.reframe φ x) half w A ε r R = bare T H x w U ε r (R/6))
      (r R : ℝ) (hr : s ≤ r)
      (hc : 4096*r ≤ R → PairColor.WindowCuts T x φ U ε r (R/6)) :
      Priced T θ r R (source (T.reframe φ x) half word r R)
        (bare T H x word U ε r (R/6)) := by
    intro k d hw
    have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
    obtain ⟨hp,hR⟩ := PairSchedule.window_pos hw
    obtain ⟨ha',hb⟩ := max_le_iff.mp hr
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hθ measureReal_nonneg)
    by_cases hd : 10 ≤ d
    · have hw' := window_four hw hd
      obtain ⟨π,_,hπ⟩ := compare φ x half pos (by linarith : a ≤ 4*r) hw'
      rw [eq] at hπ
      have hperm := restore chart word π (4*r) (R/4)
        (by linarith [(max_le_iff.mp hb).1]) hw'.large
      rw [show 4*r/4 = r by ring,show 4*(R/4) = R by ring] at hperm
      have sub := source_four (T := T.reframe φ x) (half := half) (word := word) hp hR
      rw [mul_assoc]
      exact (measureReal_mono sub).trans (hπ.trans
        (mul_le_mul_of_nonneg_left (hperm (hc (by linarith [hw'.large]))) hL.le))
    · obtain ⟨π,hid,hπ⟩ := compare φ x half pos ha' hw
      have hz : PairSchedule.count d = 0 := by unfold PairSchedule.count; omega
      rw [hid hz,eq] at hπ
      exact hπ.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hL.le hK) measureReal_nonneg)
  refine ⟨s,θ,ha.trans (le_max_left _ _),?_,?_⟩
  · intro x r R hr _
    have hc : c ≤ r := (le_max_right b c).trans ((le_max_right a _).trans hr)
    have h := core 0 x false rfl (chart_bulk x g.bulk le_rfl)
      (fun _ _ _ => target_bulk) r R hr (bulk x r R hc)
    rwa [source_bulk] at h
  · intro φ t r R hr _
    have hc : c ≤ r := (le_max_right b c).trans ((le_max_right a _).trans hr)
    have h := core φ _ true ⟨t,rfl⟩ (chart_half φ t g.upper le_rfl)
      (fun _ _ _ => target_half (boundary_point φ t)) r R hr (upper φ t r R hc)
    rwa [source_half (boundary_point φ t)] at h

/-- After paying for grid selection and transverse bars, a single
pattern per word suffices for both domains. -/
def PermRouting (T : PeriodicTriangulation) : Prop :=
  ∀ {j : ℕ}, 2 ≤ j → ∀ w : Fin j → Bool,
    ∃ (A : Fin j → AngleArc) (α ε : ℝ), Pattern A α ε ∧
      PermRoutes T w A ε ∧ PatternCuts T A ε

theorem PermRouting.priced (h : PermRouting T)
    (br : BollobasRiordanLR T) (re : ReimerInequality T halfParam) : PricedData T := by
  intro j hj w
  obtain ⟨A,α,ε,g,route,cuts⟩ := h hj w
  obtain ⟨s,θ,hs,hb,hh⟩ := route.priced br re g cuts
  exact ⟨s,ε,α,A,θ,hs,g.pos,g.small,g.narrow,g.bulk,g.upper,hb,hh⟩

/-- Fix one angular pattern and approach precision per word before
choosing the trial parameters. The cut tests are purely geometric. -/
def JoinedPermRouting (T : PeriodicTriangulation) : Prop :=
  ∀ {j : ℕ}, 2 ≤ j → ∀ w : Fin j → Bool,
    ∃ (A : Fin j → AngleArc) (α ε : ℝ), Pattern A α ε ∧
      Grid.Both.JoinedPermRoutes T w A ε ∧ PatternCuts T A ε

theorem JoinedPermRouting.paired (h : JoinedPermRouting T)
    (br : BollobasRiordanLR T) : PermRouting T := by
  intro j hj w
  obtain ⟨A,α,ε,g,route,cuts⟩ := h hj w
  exact ⟨A,α,ε,g,route.paired br,cuts⟩

end PercolationRSW.ArmSweep.Flat

namespace PercolationRSW

/-- Entry point when the local comparison starts from paired windows. -/
theorem theorem_1_1_of_perm_routing (T : PeriodicTriangulation)
    (br : BollobasRiordanLR T) (re : ReimerInequality T PeriodicTriangulation.halfParam)
    (route : ArmSweep.Flat.PermRouting T) : Theorem_1_1_Statement T :=
  theorem_1_1_of_guarded T br re (Annular.Turn.PricedData.guarded (route.priced br re) br)

/-- The local routing estimate may sort the word separately for each
fixed pair of grids. The final statement retains the prescribed order. -/
theorem theorem_1_1_of_joined_perm_routing (T : PeriodicTriangulation)
    (br : BollobasRiordanLR T) (re : ReimerInequality T PeriodicTriangulation.halfParam)
    (route : ArmSweep.Flat.JoinedPermRouting T) : Theorem_1_1_Statement T :=
  theorem_1_1_of_perm_routing T br re (route.paired br)

end PercolationRSW
