-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.CriticalArms
public import PercolationRSW.FiveArmCover
public import PercolationRSW.FiveArmSwitch
public import PercolationRSW.HalfPlanePacking
public import PercolationRSW.ArmRecoding

@[expose] public section

/-!
# Critical five-arm and half-plane estimates

This file isolates the macroscopic and local constructions
for the separated scales. No hypothesis about the dual words is required.
The switch disk is common to all packing centers. Half-plane cells may
use different landing witnesses but must share the extremal selection.
-/

namespace PercolationRSW

open MeasureTheory PeriodicTriangulation
open FiveArmSwitch (switchIn)
open HalfPlanePacking (Window TwoData ThreeData)

variable {T : PeriodicTriangulation}

namespace CriticalFive

/-- Lower construction in the macroscopic disk, with the quantitative
angular clearance used when changing the center. -/
def Global (T : PeriodicTriangulation) : Prop :=
  ∃ q R₀ : ℝ, 0 < q ∧ ∀ R : ℝ, R₀ ≤ R →
    q ≤ T.critMeasure.real (FiveArmCover.globalWitness T R)

/-- Local switching construction for the upper estimate. -/
def Switches (T : PeriodicTriangulation) : Prop :=
  ∃ q r₀ : ℝ, 0 < q ∧ ∀ r R : ℝ, r₀ ≤ r → 40 * r ≤ R →
    ∃ (cyc : List T.V) (hc : T.IsSimplePrimalCycle cyc),
      IsLexMaxCCW (cyc.map T.pos) ∧
      ∃ (I : Fin 5 → Set T.V) (start : ℕ) (a b d : Fin (cyc.length + 1)),
        FiveArmSwitch.Disk.OrderedArcs hc I start a b d ∧
        ∀ x : ℂ, openDisk x (4 * r) ⊆ openDisk 0 (R / 2) →
          q * alphaArm T halfParam word5Poly r R ≤ T.critMeasure.real
            (switchIn (FiveArmSwitch.Disk.region T (T.interiorFaces cyc)) I true
              (openDisk x (4 * r)))

/-- The local two- and three-arm constructions. At criticality the cutoff
for the auxiliary rectangles need not be the outer radius. -/
def Cells (T : PeriodicTriangulation) : Prop :=
  ∀ (s : ℝ) (f : ℝ → ℝ), (∀ L, HasUniformEuclideanRSW T halfParam s L f) →
    ∃ η δ r₀ : ℝ, 0 < η ∧ 0 < δ ∧
      ∀ r R : ℝ, r₀ ≤ r → 40 * r ≤ R → ∀ φ : ℝ,
        (∃ (D : Window T) (L : ℝ), D.angle = φ ∧ TwoData D halfParam s L f η δ r R true) ∧
        (∃ (D : Window T) (L : ℝ), D.angle = φ ∧ ThreeData D halfParam s L f η δ r R true)

theorem half (hBR : BollobasRiordanLR T) (h : Cells T) :
    ∃ C r₀ : ℝ, 0 < C ∧ 1 ≤ r₀ ∧ ∀ r R : ℝ, r₀ ≤ r → r ≤ R → ∀ φ : ℝ,
      alphaHalfPlane T halfParam φ word2BW r R ≤ C * (r / R) ∧
      alphaHalfPlane T halfParam φ word3BWB r R ≤ C * (r / R) ^ 2 := by
  obtain ⟨s, f, _, _, hRSW⟩ := critical_uniform_rsw_of_br T hBR
  obtain ⟨η, δ, a, hη, hδ, hcell⟩ := h s f hRSW
  let C := max 1600 (1600 / (η * δ))
  refine ⟨C, max 1 (max (4 * T.dMax) a), by dsimp [C]; positivity, le_max_left _ _, ?_⟩
  intro r R hr hrR φ
  obtain ⟨hr₁, hr₂⟩ := max_le_iff.mp hr
  obtain ⟨hd, ha⟩ := max_le_iff.mp hr₂
  have hpos : 0 < r := by linarith
  have hdiv := div_nonneg hpos.le (hpos.le.trans hrR)
  rcases le_total R (40 * r) with hc | hc
  · exact ⟨(ArmCorridors.halfPlane_upper T halfParam hpos hrR hc φ word2BW).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hdiv),
      (ArmCorridors.halfPlane_upper T halfParam hpos hrR hc φ word3BWB).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  obtain ⟨⟨D, L, he, h₂⟩, ⟨E, M, he', h₃⟩⟩ := hcell r R ha hc φ
  have hl := h₂.upper (hRSW L) hη hδ hpos (by linarith) hc
  have hu := h₃.upper (hRSW M) hη hδ hpos hd hc
  rw [he] at hl
  rw [he'] at hu
  have hconst : 20 / (η * δ) ≤ C :=
    (div_le_div_of_nonneg_right (by norm_num : (20 : ℝ) ≤ 1600)
      (by positivity : 0 ≤ η * δ)).trans (le_max_right _ _)
  exact ⟨hl.trans (mul_le_mul_of_nonneg_right hconst hdiv),
    hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

theorem lower (hBR : BollobasRiordanLR T) (hsep : CriticalArmSepQMStatement T)
    (hg : Global T) :
    ∃ b r₅ : ℝ, 0 < b ∧ 1 ≤ r₅ ∧ ∀ r R : ℝ, r₅ ≤ r → r ≤ R →
      b * (r / R) ^ 2 ≤ alphaArm T halfParam word5Poly r R := by
  obtain ⟨s, f, _, hf, hRSW⟩ := critical_uniform_rsw_of_br T hBR
  obtain ⟨q, R₀, hq, hmass⟩ := hg
  obtain ⟨c, _, a, _, hc, _, _, _, _, h₁, _⟩ :=
    hsep (j := 5) (by decide) word5Poly (1/40) (1/40)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hext (L : ℝ) : FiveArmCover.Extends T halfParam a L c :=
    fun x r R hr hR _ => (h₁ x r R hr hR).1
  have h₉ := (hf 960 (by norm_num)).1
  refine ⟨min (f 960 ^ 5) (q * c ^ 3 / 16), max 1 (max R₀ (max (960*s) (2*a))),
    by positivity, le_max_left _ _, ?_⟩
  intro r R hr hrR
  simp only [max_le_iff] at hr
  exact FiveArmCover.lower_all_scales (hRSW R) (hext R) hc hq hr.2.2.1 hr.2.2.2
    hrR le_rfl (fun _ => hmass _ (hr.2.1.trans hrR))

/-- Exact critical conclusion, conditional on the construction
of the global witness, the local switches and the boundary cells. -/
theorem of_constructions (hBR : BollobasRiordanLR T)
    (hsep : CriticalArmSepQMStatement T) (hg : Global T) (hsw : Switches T)
    (hcell : Cells T) : CriticalFiveArmStatement T := by
  obtain ⟨b, a, hb, ha, hlo⟩ := lower hBR hsep hg
  obtain ⟨q, m, hq, hsw⟩ := hsw
  obtain ⟨C, n, _, _, hH⟩ := half hBR hcell
  let M := max (400 / q) 1600
  let K := max b (max M C)
  refine ⟨b, K, max a (max m n), hb, le_max_left _ _, ha.trans (le_max_left _ _), ?_⟩
  intro r R hr hrR
  simp only [max_le_iff] at hr
  have hpos := zero_lt_one.trans_le (ha.trans hr.1)
  have hle := div_nonneg hpos.le (hpos.le.trans hrR)
  have h₁ := hlo r R hr.1 hrR
  have h₂ : alphaArm T halfParam word5Poly r R ≤ M * (r / R) ^ 2 :=
    FiveArmSwitch.bulk_upper T true halfParam hpos hrR hq (hsw r R hr.2.1)
  have hm : M ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hn : C ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hu := h₂.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  rw [ArmRecoding.alphaArm_word5PolyDual]
  refine ⟨h₁, hu, h₁, hu, ?_⟩
  intro φ
  rw [ArmRecoding.alphaHalfPlane_word2WB, ArmRecoding.alphaHalfPlane_word3WBW]
  obtain ⟨ht, ht'⟩ := hH r R hr.2.2 hrR φ
  have hu₂ := ht.trans (mul_le_mul_of_nonneg_right hn hle)
  have hu₃ := ht'.trans (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
  exact ⟨hu₂, hu₂, hu₃, hu₃⟩

end CriticalFive
end PercolationRSW
