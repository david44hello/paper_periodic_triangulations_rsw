-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PortBudget
public import PercolationRSW.PortTail
public import PercolationRSW.PortGrid
public import PercolationRSW.PortConflict
public import PercolationRSW.ShiftedPorts
public import PercolationRSW.LooseGrid

@[expose] public section

/-!
# Four-arm landings from ordinary separation

First prescribe four fixed macroscopic arcs. Subdivide them at a much
smaller scale. A path entering the wrong-color neighborhood of an exit
gives an unordered three-arm test. Its probability is superlinear in the
mesh, while the number of such tests grows only linearly in the inverse
mesh. Discarding them leaves room to join the paths to the four sides
at a uniform cost. No claim that a truncated arm keeps its angle is used.
-/

namespace PercolationRSW.Garban.Grid.Ports

open MeasureTheory PeriodicTriangulation QuadDisk

variable {T : PeriodicTriangulation}

local notation "P" => Measure.real (PeriodicTriangulation.critMeasure T)

set_option maxHeartbeats 800000 in
theorem four_landings (hBR : BollobasRiordanLR T) (hReimer : ReimerInequality T halfParam)
    (hfive : CriticalFiveArmStatement T) (hlong : Annular.LongArmData T) :
    FourLandings T := by
  have hRSW := thm_thm_2_13_all_scales_rsw T hBR
  obtain ⟨p₀, a, hp₀, ha, hshort⟩ := short_land hRSW
  obtain ⟨b, _, d, _, hb, _, _, _, hsep, _⟩ :=
    hlong.critical hBR (j := 4) (by decide) word4Alt (1/2048) (1/2048)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C, u, s₀, hC, hu, _, htail⟩ := tail hBR hReimer hfive hlong
  obtain ⟨η, hη, hη', hsmall⟩ := choose_port_width hu hC hb
  obtain ⟨n, α, hn, hn', hα, hgrid⟩ := grids hη hη'
  obtain ⟨q, s₁, hq, _, hland⟩ := landing hRSW hη hη'
  obtain ⟨s, K, hJ⟩ := four_arm_join_of_landings hBR hlong
  have hK := zero_lt_one.trans_le hJ.2.1
  let p := q * (b/2) / (n:ℝ)^4
  have hp : 0 < p := by unfold p; positivity
  let L := max s₀ (100*(T.dMax + T.dLambda))
  let S := max a (max s₁ (max (8*d) (max (8*s) (max s₀ (L / η)))))
  have hs : 1 ≤ S := ha.trans (le_max_left _ _)
  refine ⟨min p₀ (p / K^2), S, lt_min hp₀ (by positivity), hs, ?_⟩
  intro r R δ hR hr hscale hδ j
  have hr₀ := zero_lt_one.trans_le (hs.trans hr)
  have hlt : r < R := by linarith
  obtain ⟨x, hx, hmax⟩ := ArmRecoding.exists_maximizer T halfParam word4Alt (center r R j) hlt
  have hnn : 0 ≤ alphaArm T halfParam word4Alt r R := hmax.symm ▸ measureReal_nonneg
  rcases le_total R (256*r) with h | h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hnn).trans
      (hshort hR ((le_max_left _ _).trans hr) hscale h hδ j)
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hnn).trans ?_
  rw [hmax]
  unfold S at hr
  simp only [max_le_iff] at hr
  obtain ⟨_, h₁, hd, hs', h₀, hL⟩ := hr
  have hm : L ≤ η*R := by rw [mul_comm]; exact (div_le_iff₀ hη).mp (hL.trans hlt.le)
  obtain ⟨ht, hmesh⟩ := max_le_iff.mp hm
  have hbase : 20*T.dMax ≤ r := by linarith [hJ.1, T.dMax_pos]
  let A := armEvent T word4Alt x (r/8) (R/8)
  let E := armEventSeparated T word4Alt arcs arcs x (r/8) (R/8)
  let D := (quad T hR).EB r δ j ∩ (quad T hR).EW r δ j
  let G := fun i k => A ∩ conflict T x r R (η*R) (α i k) (word4Alt i)
  let H := fun f : Fin 4 → Fin n => isolated T x r R (η*R) (fun i => α i (f i))
  have he : b * P A ≤ P E :=
    hsep x (r/8) (R/8) arcs arcs (by linarith) (by linarith) valid_arcs valid_arcs
  have hsub : E ⊆ (⋃ f, H f) ∪ (⋃ i, ⋃ k, G i k) := by
    intro ω hω
    rcases hgrid T x r R hbase h hmesh hω with hg | hg
    · exact Or.inl hg
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hi
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
        ⟨k, RadialArm.separated_subset_bulk valid_arcs hω, hk⟩⟩)
  have hG (i : Fin 4) (k : Fin n) : P (G i k) ≤ C * η^(1+u) * P A := by
    have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
    obtain ⟨z, hz, hz'⟩ := conflict_subset T x (α i k) hbase h hmesh
      (by linarith [mul_le_mul_of_nonneg_right hη' (hr₀.le.trans hlt.le)] : η*R ≤ R/8192)
    exact (measureReal_mono (Set.inter_subset_inter (Set.Subset.refl A) (hz' (word4Alt i)))).trans
      (htail x r R η z (α i k) _ h₀ h hη hη' ht hz)
  have hH (f) : q * P (H f) ≤ P D := hland hR h₁ h hδ j x _ hx (fun i => hα i (f i))
  have hcost : p * P A ≤ P D := cost G H hη hC hn' hn hsmall hq he hsub hG hH
  refine le_trans ?_ hcost
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < K^2)]
  have hv := smaller_annulus hJ (by linarith : s ≤ r/8) h x
  rw [mul_assoc, mul_comm (P A)]
  exact mul_le_mul_of_nonneg_left hv hp.le

/-- Proposition 2.18 has no further geometric input after long-arm
separation and the critical estimates of Proposition 2.17. -/
theorem strict (hBR : BollobasRiordanLR T) (hReimer : ReimerInequality T halfParam)
    (hfive : CriticalFiveArmStatement T) (hlong : Annular.LongArmData T) :
    FourArmStrictStatement T := by
  obtain ⟨_, _, hJ⟩ := four_arm_join_of_landings hBR hlong
  exact (four_landings hBR hReimer hfive hlong).strict
    (thm_thm_2_13_all_scales_rsw T hBR) hReimer hJ hfive

end PercolationRSW.Garban.Grid.Ports

namespace PercolationRSW

/-- The main implication with the remaining inputs to Propositions
2.16 and 2.17 explicit. No separate four-arm estimate is assumed. -/
theorem theorem_1_1_of_long_and_five (T : PeriodicTriangulation)
    (hBR : BollobasRiordanLR T) (hReimer : ReimerInequality T PeriodicTriangulation.halfParam)
    (hlong : Annular.LongArmData T)
    (hglobal : CriticalFive.Global T) (hswitch : CriticalFive.Switches T)
    (hcells : CriticalFive.Cells T) : Theorem_1_1_Statement T := by
  have h := thm_thm_2_13_all_scales_rsw T hBR
  have hsep : CriticalArmSepQMStatement T := hlong.critical hBR
  have hfive := CriticalFive.of_constructions hBR hsep hglobal hswitch hcells
  exact ⟨h, thm_prop_2_14_part1_one_arm_decay T h, hfive,
    Garban.Grid.Ports.strict hBR hReimer hfive hlong, hsep⟩

end PercolationRSW
