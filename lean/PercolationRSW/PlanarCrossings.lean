-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import PercolationRSW.HarrisFKG
public import PercolationRSW.AllScalesRSW
public import PercolationRSW.PlanarGeometry
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Planar Crossing Topology, Winding Numbers, and Staircase Gluing (§2.2)

These results supply the planar geometry used in Section 2.2.
1. **2D Sperner's Lemma** (`sperner_grid_2d`) on the `N × N` triangulated grid via `ZMod 2`
   edge-telescoping, yielding the **2D Poincaré–Miranda Theorem** (`poincare_miranda_2d`) on
   `[0, 1]²` and **Continuous Strip-Crossing Intersection** (`continuous_crossings_intersect`).
2. **Transverse Straight-Edge Crossing Intersection** (`overlapping_rect_crossings_share_vertex`,
   `rect_crossings_share_vertex`) and **Planar Complementarity**
   (`disjoint_horizBlackCross_vertWhiteCross`).
3. **Finite-Support, Monotonicity, Lattice-Shift, Color-Flip, and `π/2`-Rotation Identities** for
   `horizBlackCross`, `vertBlackCross`, `horizWhiteCross`, `vertWhiteCross`.
4. **Discrete Winding Number & Loop Extraction** (`windingSum`,
   `extract_simple_cycle_nonzero_winding`) yielding the **4-Rectangle Annulus Circuit Lemma**
   (`four_rects_subset_annulusCircuit`).
5. **Arbitrary-Angle Staircase Gluing** (`staircase_crossings_subset_horizBlackCross`), which
   together with Lemma 2.12 (bounded aspect ratio) closes **Theorem 2.13 (`AllScalesRSWStatement`)**
   directly!
-/

namespace PercolationRSW

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-! ### 1. 2D Sperner's Lemma, 2D Poincaré–Miranda, and Continuous Crossing Intersection -/

/-- `{0, 1}`-edge parity indicator in `ZMod 2`. -/
private def is01Edge (a b : Fin 3) : ZMod 2 :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1 else 0

/-- A triple `(a, b, c) : Fin 3 × Fin 3 × Fin 3` has `{0, 1}`-edge sum `1` in `ZMod 2` iff it is a
rainbow triangle (all three colors `0, 1, 2` occur). -/
private lemma is01Edge_tri_sum (a b c : Fin 3) :
    is01Edge a b + is01Edge b c + is01Edge c a =
      if (a ≠ b ∧ b ≠ c ∧ c ≠ a) then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma is01Edge_symm (a b : Fin 3) : is01Edge a b = is01Edge b a := by
  fin_cases a <;> fin_cases b <;> decide

private lemma is01Edge_eq_xor_of_ne_two {a b : Fin 3} (ha : a ≠ 2) (hb : b ≠ 2) :
    is01Edge a b = (if a = 1 then (1 : ZMod 2) else 0) + (if b = 1 then (1 : ZMod 2) else 0) := by
  fin_cases a <;> fin_cases b <;> simp_all [is01Edge] <;> decide

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_sum_telescope (N : ℕ) (f : ℕ → ZMod 2) :
    ∑ i ∈ Finset.range N, (f i + f (i + 1)) = f 0 + f N := by
  induction N with
  | zero => simp [zmod2_add_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have : f 0 + f n + (f n + f (n + 1)) = f 0 + (f n + f n) + f (n + 1) := by ring
    rw [this, zmod2_add_self, add_zero]

/-- **2D Sperner's Lemma on an `N × N` grid (`N ≥ 1`)**:
Given a 3-coloring `col : ℕ × ℕ → Fin 3` of `{0, ..., N}²` such that:
- left edge (`i = 0`): `col (0, j) = 0`,
- right edge (`i = N`): `col (N, j) ≠ 0`,
- bottom edge (`j = 0`): `col (i, 0) ≠ 2`,
- top edge (`j = N`): `col (i, N) ≠ 1`,
there exists a unit cell `(i, j)` (`i < N, j < N`) whose four corners contain all three colors
`0, 1, 2`. -/
theorem sperner_grid_2d (N : ℕ) (hN : 1 ≤ N) (col : ℕ × ℕ → Fin 3)
    (hL : ∀ j ≤ N, col (0, j) = 0)
    (hR : ∀ j ≤ N, col (N, j) ≠ 0)
    (hB : ∀ i ≤ N, col (i, 0) ≠ 2)
    (hT : ∀ i ≤ N, col (i, N) ≠ 1) :
    ∃ i < N, ∃ j < N,
      (∃ a ∈ ({(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} : Finset (ℕ × ℕ)), col a = 0) ∧
      (∃ a ∈ ({(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} : Finset (ℕ × ℕ)), col a = 1) ∧
      (∃ a ∈ ({(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} : Finset (ℕ × ℕ)), col a = 2) := by
  let h : ℕ → ℕ → ZMod 2 := fun i j => is01Edge (col (i, j)) (col (i + 1, j))
  let v : ℕ → ℕ → ZMod 2 := fun i j => is01Edge (col (i, j)) (col (i, j + 1))
  let cellSum : ℕ → ℕ → ZMod 2 := fun i j =>
    (is01Edge (col (i, j)) (col (i + 1, j)) +
     is01Edge (col (i + 1, j)) (col (i + 1, j + 1)) +
     is01Edge (col (i + 1, j + 1)) (col (i, j))) +
    (is01Edge (col (i, j)) (col (i, j + 1)) +
     is01Edge (col (i, j + 1)) (col (i + 1, j + 1)) +
     is01Edge (col (i + 1, j + 1)) (col (i, j)))
  have hcell_eq : ∀ i j, cellSum i j = (h i j + h i (j + 1)) + (v i j + v (i + 1) j) := by
    intro i j
    simp only [cellSum, h, v]
    have hdiag := zmod2_add_self (is01Edge (col (i + 1, j + 1)) (col (i, j)))
    have hsym := is01Edge_symm (col (i, j + 1)) (col (i + 1, j + 1))
    linear_combination hdiag
  -- Sum `cellSum i j` over `i < N` and `j < N`: telescopes to `1` in `ZMod 2`!
  have htotal : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, cellSum i j = (1 : ZMod 2) := by
    have hsplit : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, cellSum i j =
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (h i j + h i (j + 1))) +
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (v i j + v (i + 1) j)) := by
      simp_rw [hcell_eq]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_add_distrib]
    rw [hsplit]
    have hH : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (h i j + h i (j + 1)) = 1 := by
      have htel : ∀ i, ∑ j ∈ Finset.range N, (h i j + h i (j + 1)) = h i 0 + h i N :=
        fun i => zmod2_sum_telescope N (h i)
      simp_rw [htel]
      have htop0 : ∀ i ∈ Finset.range N, h i N = 0 := by
        intro i hi
        have hiN : i ≤ N := le_of_lt (Finset.mem_range.mp hi)
        have hi1N : i + 1 ≤ N := Finset.mem_range.mp hi
        have h1 := hT i hiN
        have h2 := hT (i + 1) hi1N
        simp only [h, is01Edge]
        split_ifs with hc
        · rcases hc with ⟨_, hc2⟩ | ⟨hc1, _⟩
          · exact absurd hc2 h2
          · exact absurd hc1 h1
        · rfl
      have hbot : ∀ i ∈ Finset.range N,
          h i 0 = (if col (i, 0) = 1 then (1 : ZMod 2) else 0) +
                  (if col (i + 1, 0) = 1 then (1 : ZMod 2) else 0) := by
        intro i hi
        have hiN : i ≤ N := le_of_lt (Finset.mem_range.mp hi)
        have hi1N : i + 1 ≤ N := Finset.mem_range.mp hi
        exact is01Edge_eq_xor_of_ne_two (hB i hiN) (hB (i + 1) hi1N)
      calc ∑ i ∈ Finset.range N, (h i 0 + h i N)
          = ∑ i ∈ Finset.range N,
              ((if col (i, 0) = 1 then (1 : ZMod 2) else 0) +
               (if col (i + 1, 0) = 1 then (1 : ZMod 2) else 0)) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [htop0 i hi, add_zero, hbot i hi]
        _ = (if col (0, 0) = 1 then (1 : ZMod 2) else 0) +
            (if col (N, 0) = 1 then (1 : ZMod 2) else 0) :=
            zmod2_sum_telescope N (fun i => if col (i, 0) = 1 then (1 : ZMod 2) else 0)
        _ = 1 := by
            have hc0 : col (0, 0) = 0 := hL 0 (Nat.zero_le N)
            have hcN0 : col (N, 0) ≠ 0 := hR 0 (Nat.zero_le N)
            have hcN2 : col (N, 0) ≠ 2 := hB N (le_refl N)
            have hcN1 : col (N, 0) = 1 := by
              generalize hval : col (N, 0) = c at hcN0 hcN2
              fin_cases c <;> simp_all
            simp [hc0, hcN1]
    have hV : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (v i j + v (i + 1) j) = 0 := by
      rw [Finset.sum_comm]
      have htel : ∀ j, ∑ i ∈ Finset.range N, (v i j + v (i + 1) j) = v 0 j + v N j :=
        fun j => zmod2_sum_telescope N (fun i => v i j)
      simp_rw [htel]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjN : j ≤ N := le_of_lt (Finset.mem_range.mp hj)
      have hj1N : j + 1 ≤ N := Finset.mem_range.mp hj
      have hv0 : v 0 j = 0 := by
        simp only [v, hL j hjN, hL (j + 1) hj1N, is01Edge]; decide
      have hvN : v N j = 0 := by
        have h1 := hR j hjN
        have h2 := hR (j + 1) hj1N
        simp only [v, is01Edge]
        split_ifs with hc
        · rcases hc with ⟨hc1, _⟩ | ⟨_, hc2⟩
          · exact absurd hc1 h1
          · exact absurd hc2 h2
        · rfl
      rw [hv0, hvN, add_zero]
    rw [hH, hV, add_zero]
  -- Since total sum is `1 ≠ 0`, some `(i, j)` has `cellSum i j ≠ 0`!
  have hne : ∃ i ∈ Finset.range N, ∃ j ∈ Finset.range N, cellSum i j ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, cellSum i j = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => hall i hi j hj
    rw [htotal] at h0
    exact one_ne_zero h0
  rcases hne with ⟨i, hi, j, hj, hcell_ne⟩
  refine ⟨i, Finset.mem_range.mp hi, j, Finset.mem_range.mp hj, ?_⟩
  simp only [cellSum, is01Edge_tri_sum] at hcell_ne
  -- One of the two triangles in cell `(i, j)` must be rainbow!
  have hrainbow :
      (col (i, j) ≠ col (i + 1, j) ∧ col (i + 1, j) ≠ col (i + 1, j + 1) ∧
       col (i + 1, j + 1) ≠ col (i, j)) ∨
      (col (i, j) ≠ col (i, j + 1) ∧ col (i, j + 1) ≠ col (i + 1, j + 1) ∧
       col (i + 1, j + 1) ≠ col (i, j)) := by
    by_contra hnone
    push Not at hnone
    have h1 : ¬ (col (i, j) ≠ col (i + 1, j) ∧ col (i + 1, j) ≠ col (i + 1, j + 1) ∧
        col (i + 1, j + 1) ≠ col (i, j)) := fun h => h.2.2 (hnone.1 h.1 h.2.1)
    have h2 : ¬ (col (i, j) ≠ col (i, j + 1) ∧ col (i, j + 1) ≠ col (i + 1, j + 1) ∧
        col (i + 1, j + 1) ≠ col (i, j)) := fun h => h.2.2 (hnone.2 h.1 h.2.1)
    simp [h1, h2] at hcell_ne
  have htri_all : ∀ {a b c : Fin 3}, a ≠ b → b ≠ c → c ≠ a →
      ∀ target : Fin 3, a = target ∨ b = target ∨ c = target := by
    intro a b c hab hbc hca target
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases target <;> simp_all
  rcases hrainbow with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine ⟨?_, ?_, ?_⟩
    · rcases htri_all h1 h2 h3 0 with ha | hb | hc
      · exact ⟨(i, j), by simp, ha⟩
      · exact ⟨(i + 1, j), by simp, hb⟩
      · exact ⟨(i + 1, j + 1), by simp, hc⟩
    · rcases htri_all h1 h2 h3 1 with ha | hb | hc
      · exact ⟨(i, j), by simp, ha⟩
      · exact ⟨(i + 1, j), by simp, hb⟩
      · exact ⟨(i + 1, j + 1), by simp, hc⟩
    · rcases htri_all h1 h2 h3 2 with ha | hb | hc
      · exact ⟨(i, j), by simp, ha⟩
      · exact ⟨(i + 1, j), by simp, hb⟩
      · exact ⟨(i + 1, j + 1), by simp, hc⟩
  · refine ⟨?_, ?_, ?_⟩
    · rcases htri_all h1 h2 h3 0 with ha | hb | hc
      · exact ⟨(i, j), by simp, ha⟩
      · exact ⟨(i, j + 1), by simp, hb⟩
      · exact ⟨(i + 1, j + 1), by simp, hc⟩
    · rcases htri_all h1 h2 h3 1 with ha | hb | hc
      · exact ⟨(i, j), by simp, ha⟩
      · exact ⟨(i, j + 1), by simp, hb⟩
      · exact ⟨(i + 1, j + 1), by simp, hc⟩
    · rcases htri_all h1 h2 h3 2 with ha | hb | hc
      · exact ⟨(i, j), by simp, ha⟩
      · exact ⟨(i, j + 1), by simp, hb⟩
      · exact ⟨(i + 1, j + 1), by simp, hc⟩

/-- Strict 2D Poincaré–Miranda theorem on `[0, 1]²`. -/
private lemma poincare_miranda_2d_strict (F₁ F₂ : ℝ × ℝ → ℝ)
    (hF₁ : ContinuousOn F₁ (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hF₂ : ContinuousOn F₂ (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hL : ∀ y ∈ Set.Icc (0 : ℝ) 1, F₁ (0, y) < 0)
    (hR : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < F₁ (1, y))
    (hB : ∀ x ∈ Set.Icc (0 : ℝ) 1, F₂ (x, 0) < 0)
    (hT : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < F₂ (x, 1)) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, F₁ p = 0 ∧ F₂ p = 0 := by
  let S : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
  have hS_compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  -- For each `n : ℕ`, run `sperner_grid_2d` on grid size `N = n + 1`!
  have hstep : ∀ n : ℕ, ∃ p₀ p₁ p₂ : ℝ × ℝ,
      p₀ ∈ S ∧ p₁ ∈ S ∧ p₂ ∈ S ∧
      |p₁.1 - p₀.1| ≤ 1 / ((n : ℝ) + 1) ∧ |p₁.2 - p₀.2| ≤ 1 / ((n : ℝ) + 1) ∧
      |p₂.1 - p₀.1| ≤ 1 / ((n : ℝ) + 1) ∧ |p₂.2 - p₀.2| ≤ 1 / ((n : ℝ) + 1) ∧
      F₁ p₀ < 0 ∧ (0 ≤ F₁ p₁ ∧ F₂ p₁ < 0) ∧ (0 ≤ F₁ p₂ ∧ 0 ≤ F₂ p₂) := by
    intro n
    let N : ℕ := n + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    let pt : ℕ × ℕ → ℝ × ℝ := fun a => ((a.1 : ℝ) / (N : ℝ), (a.2 : ℝ) / (N : ℝ))
    let col : ℕ × ℕ → Fin 3 := fun a =>
      if F₁ (pt a) < 0 then 0 else if F₂ (pt a) < 0 then 1 else 2
    have hpt_mem : ∀ {i j : ℕ}, i ≤ N → j ≤ N → pt (i, j) ∈ S := by
      intro i j hi hj
      refine ⟨⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hi)⟩,
              ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hj)⟩⟩
    obtain ⟨i, hi, j, hj, ⟨a₀, ha₀, hc₀⟩, ⟨a₁, ha₁, hc₁⟩, ⟨a₂, ha₂, hc₂⟩⟩ :=
      sperner_grid_2d N (Nat.succ_pos n) col
        (fun j hj => by
          have hj' : ((j : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := (hpt_mem (Nat.zero_le N) hj).2
          have hlt := hL _ hj'
          simp [col, pt, hlt])
        (fun j hj => by
          have hj' : ((j : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := (hpt_mem (le_refl N) hj).2
          have hgt := hR _ hj'
          have hdiv : (N : ℝ) / (N : ℝ) = 1 := div_self (ne_of_gt hN_pos)
          simp only [col, pt, hdiv, not_lt.mpr (le_of_lt hgt), ↓reduceIte]
          split_ifs <;> decide)
        (fun i hi => by
          have hi' : ((i : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := (hpt_mem hi (Nat.zero_le N)).1
          have hlt := hB _ hi'
          simp only [col, pt, Nat.cast_zero, zero_div]
          split_ifs <;> simp_all)
        (fun i hi => by
          have hi' : ((i : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := (hpt_mem hi (le_refl N)).1
          have hgt := hT _ hi'
          have hdiv : (N : ℝ) / (N : ℝ) = 1 := div_self (ne_of_gt hN_pos)
          simp only [col, pt, hdiv]
          split_ifs with h1 h2
          · decide
          · linarith
          · decide)
    have hmem_le : ∀ {a : ℕ × ℕ},
        a ∈ ({(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} : Finset (ℕ × ℕ)) →
        a.1 ≤ N ∧ a.2 ≤ N ∧ (i : ℝ) ≤ (a.1 : ℝ) ∧ (a.1 : ℝ) ≤ (i : ℝ) + 1 ∧
        (j : ℝ) ≤ (a.2 : ℝ) ∧ (a.2 : ℝ) ≤ (j : ℝ) + 1 := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;>
        exact ⟨by omega, by omega, by push_cast; linarith, by push_cast; linarith,
               by push_cast; linarith, by push_cast; linarith⟩
    have hdist : ∀ {a b : ℕ × ℕ},
        a ∈ ({(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} : Finset (ℕ × ℕ)) →
        b ∈ ({(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} : Finset (ℕ × ℕ)) →
        |(pt a).1 - (pt b).1| ≤ 1 / ((n : ℝ) + 1) ∧
        |(pt a).2 - (pt b).2| ≤ 1 / ((n : ℝ) + 1) := by
      intro a b ha hb
      rcases hmem_le ha with ⟨_, _, ha1l, ha1u, ha2l, ha2u⟩
      rcases hmem_le hb with ⟨_, _, hb1l, hb1u, hb2l, hb2u⟩
      have hNcast : (N : ℝ) = (n : ℝ) + 1 := by simp [N]
      constructor
      · rw [← hNcast]; simp only [pt, ← sub_div, abs_div, abs_of_pos hN_pos]
        exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (le_of_lt hN_pos)
      · rw [← hNcast]; simp only [pt, ← sub_div, abs_div, abs_of_pos hN_pos]
        exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (le_of_lt hN_pos)
    refine ⟨pt a₀, pt a₁, pt a₂,
      hpt_mem (hmem_le ha₀).1 (hmem_le ha₀).2.1,
      hpt_mem (hmem_le ha₁).1 (hmem_le ha₁).2.1,
      hpt_mem (hmem_le ha₂).1 (hmem_le ha₂).2.1,
      (hdist ha₁ ha₀).1, (hdist ha₁ ha₀).2,
      (hdist ha₂ ha₀).1, (hdist ha₂ ha₀).2, ?_, ?_, ?_⟩
    · simp only [col] at hc₀
      by_contra hge
      rw [if_neg hge] at hc₀
      split_ifs at hc₀ <;> simp at hc₀
    · simp only [col] at hc₁
      by_cases h1 : F₁ (pt a₁) < 0
      · rw [if_pos h1] at hc₁; simp at hc₁
      · rw [if_neg h1] at hc₁
        by_cases h2 : F₂ (pt a₁) < 0
        · exact ⟨not_lt.mp h1, h2⟩
        · rw [if_neg h2] at hc₁; simp at hc₁
    · simp only [col] at hc₂
      by_cases h1 : F₁ (pt a₂) < 0
      · rw [if_pos h1] at hc₂; simp at hc₂
      · rw [if_neg h1] at hc₂
        by_cases h2 : F₂ (pt a₂) < 0
        · rw [if_pos h2] at hc₂; simp at hc₂
        · exact ⟨not_lt.mp h1, not_lt.mp h2⟩
  choose p₀ p₁ p₂ hp₀ hp₁ hp₂ hd11 hd12 hd21 hd22 hF₀ hF₁_1 hF₂_2 using hstep
  obtain ⟨p, hpS, φ, hφ_mono, hφ_lim⟩ := hS_compact.tendsto_subseq hp₀
  have hzero : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hlim_close : ∀ (q : ℕ → ℝ × ℝ),
      (∀ n, |(q n).1 - (p₀ n).1| ≤ 1 / ((n : ℝ) + 1)) →
      (∀ n, |(q n).2 - (p₀ n).2| ≤ 1 / ((n : ℝ) + 1)) →
      Filter.Tendsto (q ∘ φ) Filter.atTop (nhds p) := by
    intro q hq1 hq2
    rw [Prod.tendsto_iff] at hφ_lim ⊢
    constructor
    · have hdiff : Filter.Tendsto (fun k => (q (φ k)).1 - (p₀ (φ k)).1) Filter.atTop (nhds 0) := by
        refine squeeze_zero_norm (fun k => ?_) hzero
        simpa [Real.norm_eq_abs] using hq1 (φ k)
      simpa using hdiff.add hφ_lim.1
    · have hdiff : Filter.Tendsto (fun k => (q (φ k)).2 - (p₀ (φ k)).2) Filter.atTop (nhds 0) := by
        refine squeeze_zero_norm (fun k => ?_) hzero
        simpa [Real.norm_eq_abs] using hq2 (φ k)
      simpa using hdiff.add hφ_lim.2
  have hp₁_lim := hlim_close p₁ hd11 hd12
  have hp₂_lim := hlim_close p₂ hd21 hd22
  have hF₁_0_lim : Filter.Tendsto (fun k => F₁ (p₀ (φ k))) Filter.atTop (nhds (F₁ p)) :=
    (hF₁.continuousWithinAt hpS).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
        (Filter.Eventually.of_forall fun k => hp₀ (φ k)))
  have hF₁_1_lim : Filter.Tendsto (fun k => F₁ (p₁ (φ k))) Filter.atTop (nhds (F₁ p)) :=
    (hF₁.continuousWithinAt hpS).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp₁_lim
        (Filter.Eventually.of_forall fun k => hp₁ (φ k)))
  have hF₂_1_lim : Filter.Tendsto (fun k => F₂ (p₁ (φ k))) Filter.atTop (nhds (F₂ p)) :=
    (hF₂.continuousWithinAt hpS).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp₁_lim
        (Filter.Eventually.of_forall fun k => hp₁ (φ k)))
  have hF₂_2_lim : Filter.Tendsto (fun k => F₂ (p₂ (φ k))) Filter.atTop (nhds (F₂ p)) :=
    (hF₂.continuousWithinAt hpS).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp₂_lim
        (Filter.Eventually.of_forall fun k => hp₂ (φ k)))
  have h1le : F₁ p ≤ 0 := le_of_tendsto hF₁_0_lim (Filter.Eventually.of_forall fun k => le_of_lt (hF₀ (φ k)))
  have h1ge : 0 ≤ F₁ p := ge_of_tendsto hF₁_1_lim (Filter.Eventually.of_forall fun k => (hF₁_1 (φ k)).1)
  have h2le : F₂ p ≤ 0 := le_of_tendsto hF₂_1_lim (Filter.Eventually.of_forall fun k => le_of_lt (hF₁_1 (φ k)).2)
  have h2ge : 0 ≤ F₂ p := ge_of_tendsto hF₂_2_lim (Filter.Eventually.of_forall fun k => (hF₂_2 (φ k)).2)
  exact ⟨p, hpS, le_antisymm h1le h1ge, le_antisymm h2le h2ge⟩

/-- **2D Poincaré–Miranda Theorem on `[0, 1]²`**:
If `F₁, F₂ : ℝ × ℝ → ℝ` are continuous on `[0, 1]²` with `F₁(0, y) ≤ 0 ≤ F₁(1, y)` and
`F₂(x, 0) ≤ 0 ≤ F₂(x, 1)`, then there exists `p ∈ [0, 1]²` with `F₁(p) = 0` and `F₂(p) = 0`. -/
theorem poincare_miranda_2d (F₁ F₂ : ℝ × ℝ → ℝ)
    (hF₁ : ContinuousOn F₁ (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hF₂ : ContinuousOn F₂ (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hL : ∀ y ∈ Set.Icc (0 : ℝ) 1, F₁ (0, y) ≤ 0)
    (hR : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ F₁ (1, y))
    (hB : ∀ x ∈ Set.Icc (0 : ℝ) 1, F₂ (x, 0) ≤ 0)
    (hT : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ F₂ (x, 1)) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, F₁ p = 0 ∧ F₂ p = 0 := by
  let S : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
  have hS_compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have happrox : ∀ n : ℕ, ∃ p ∈ S,
      F₁ p + (1 / ((n : ℝ) + 1)) * (2 * p.1 - 1) = 0 ∧
      F₂ p + (1 / ((n : ℝ) + 1)) * (2 * p.2 - 1) = 0 := by
    intro n
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    refine poincare_miranda_2d_strict
      (fun p => F₁ p + ε * (2 * p.1 - 1))
      (fun p => F₂ p + ε * (2 * p.2 - 1))
      (hF₁.add (by fun_prop))
      (hF₂.add (by fun_prop))
      (fun y hy => by linarith [hL y hy])
      (fun y hy => by linarith [hR y hy])
      (fun x hx => by linarith [hB x hx])
      (fun x hx => by linarith [hT x hx])
  choose p hpS h1 h2 using happrox
  obtain ⟨pStar, hpStar, φ, hφ_mono, hφ_lim⟩ := hS_compact.tendsto_subseq hpS
  have hzero : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hF₁_lim : Filter.Tendsto (fun k => F₁ (p (φ k))) Filter.atTop (nhds (F₁ pStar)) :=
    (hF₁.continuousWithinAt hpStar).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
        (Filter.Eventually.of_forall fun k => hpS (φ k)))
  have hF₂_lim : Filter.Tendsto (fun k => F₂ (p (φ k))) Filter.atTop (nhds (F₂ pStar)) :=
    (hF₂.continuousWithinAt hpStar).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
        (Filter.Eventually.of_forall fun k => hpS (φ k)))
  have hF₁_zero : Filter.Tendsto (fun k => F₁ (p (φ k))) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun k => ?_) hzero
    have heq : F₁ (p (φ k)) = -((1 / ((φ k : ℝ) + 1)) * (2 * (p (φ k)).1 - 1)) := by
      linarith [h1 (φ k)]
    rw [heq, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((φ k : ℝ) + 1))]
    have hbd : |2 * (p (φ k)).1 - 1| ≤ 1 := by
      have hmem := (hpS (φ k)).1
      exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    nlinarith [div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ (φ k : ℝ) + 1)]
  have hF₂_zero : Filter.Tendsto (fun k => F₂ (p (φ k))) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun k => ?_) hzero
    have heq : F₂ (p (φ k)) = -((1 / ((φ k : ℝ) + 1)) * (2 * (p (φ k)).2 - 1)) := by
      linarith [h2 (φ k)]
    rw [heq, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((φ k : ℝ) + 1))]
    have hbd : |2 * (p (φ k)).2 - 1| ≤ 1 := by
      have hmem := (hpS (φ k)).2
      exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    nlinarith [div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ (φ k : ℝ) + 1)]
  exact ⟨pStar, hpStar, tendsto_nhds_unique hF₁_lim hF₁_zero, tendsto_nhds_unique hF₂_lim hF₂_zero⟩

/-- **Continuous Strip-Crossing Intersection**:
If `γ₁ : [0, 1] → ℂ` stays in the horizontal strip `y₁ ≤ Im z ≤ y₂` and crosses from `Re ≤ x₁` to
`Re ≥ x₂`, while `γ₂ : [0, 1] → ℂ` stays in the vertical strip `x₁ ≤ Re z ≤ x₂` and crosses from
`Im ≤ y₁` to `Im ≥ y₂`, then `γ₁` and `γ₂` intersect. -/
theorem continuous_crossings_intersect {γ₁ γ₂ : ℝ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hγ₁ : ContinuousOn γ₁ (Set.Icc 0 1)) (hγ₂ : ContinuousOn γ₂ (Set.Icc 0 1))
    (h1_strip : ∀ s ∈ Set.Icc (0 : ℝ) 1, y₁ ≤ (γ₁ s).im ∧ (γ₁ s).im ≤ y₂)
    (h1_L : (γ₁ 0).re ≤ x₁) (h1_R : x₂ ≤ (γ₁ 1).re)
    (h2_strip : ∀ t ∈ Set.Icc (0 : ℝ) 1, x₁ ≤ (γ₂ t).re ∧ (γ₂ t).re ≤ x₂)
    (h2_B : (γ₂ 0).im ≤ y₁) (h2_T : y₂ ≤ (γ₂ 1).im) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, γ₁ s = γ₂ t := by
  let F₁ : ℝ × ℝ → ℝ := fun p => (γ₁ p.1).re - (γ₂ p.2).re
  let F₂ : ℝ × ℝ → ℝ := fun p => (γ₂ p.2).im - (γ₁ p.1).im
  have hc1 : ContinuousOn (fun p : ℝ × ℝ => γ₁ p.1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    hγ₁.comp continuousOn_fst (fun p hp => hp.1)
  have hc2 : ContinuousOn (fun p : ℝ × ℝ => γ₂ p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    hγ₂.comp continuousOn_snd (fun p hp => hp.2)
  obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, hre, him⟩ := poincare_miranda_2d F₁ F₂
    ((Complex.continuous_re.comp_continuousOn hc1).sub (Complex.continuous_re.comp_continuousOn hc2))
    ((Complex.continuous_im.comp_continuousOn hc2).sub (Complex.continuous_im.comp_continuousOn hc1))
    (fun y hy => by simp only [F₁]; linarith [(h2_strip y hy).1])
    (fun y hy => by simp only [F₁]; linarith [(h2_strip y hy).2])
    (fun x hx => by simp only [F₂]; linarith [(h1_strip x hx).1])
    (fun x hx => by simp only [F₂]; linarith [(h1_strip x hx).2])
  refine ⟨s, hs, t, ht, Complex.ext ?_ ?_⟩
  · simp only [F₁] at hre; linarith
  · simp only [F₂] at him; linarith

/-! ### 2. Trimmed Crossing Curves and Straight-Edge Planarity Intersections -/

private lemma rotatedRect_convex_seg (θ : ℝ) (x : ℂ) (a b : ℝ) {z₁ z₂ p : ℂ}
    (h1 : z₁ ∈ rotatedRect θ x a b) (h2 : z₂ ∈ rotatedRect θ x a b) (hp : p ∈ closedSeg z₁ z₂) :
    p ∈ rotatedRect θ x a b := by
  rcases hp with ⟨t, ht0, ht1, rfl⟩
  simp only [rotatedRect, Set.mem_setOf_eq] at h1 h2 ⊢
  set e : ℂ := Complex.exp (-(θ * Complex.I))
  have hw : e * ((((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂) - x) =
      ((1 - t : ℝ) : ℂ) * (e * (z₁ - x)) + (t : ℂ) * (e * (z₂ - x)) := by push_cast; ring
  rw [hw]
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  constructor
  · calc |(1 - t) * (e * (z₁ - x)).re + t * (e * (z₂ - x)).re|
        ≤ |(1 - t) * (e * (z₁ - x)).re| + |t * (e * (z₂ - x)).re| := abs_add_le _ _
      _ = (1 - t) * |(e * (z₁ - x)).re| + t * |(e * (z₂ - x)).re| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
      _ ≤ (1 - t) * (a / 2) + t * (a / 2) := by nlinarith [h1.1, h2.1]
      _ = a / 2 := by ring
  · calc |(1 - t) * (e * (z₁ - x)).im + t * (e * (z₂ - x)).im|
        ≤ |(1 - t) * (e * (z₁ - x)).im| + |t * (e * (z₂ - x)).im| := abs_add_le _ _
      _ = (1 - t) * |(e * (z₁ - x)).im| + t * |(e * (z₂ - x)).im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
      _ ≤ (1 - t) * (b / 2) + t * (b / 2) := by nlinarith [h1.2, h2.2]
      _ = b / 2 := by ring

private lemma closedSeg_subset_of_endpoints {a b z₁ z₂ p : ℂ}
    (h1 : z₁ ∈ closedSeg a b) (h2 : z₂ ∈ closedSeg a b) (hp : p ∈ closedSeg z₁ z₂) :
    p ∈ closedSeg a b := by
  rcases h1 with ⟨t₁, ht10, ht11, rfl⟩
  rcases h2 with ⟨t₂, ht20, ht21, rfl⟩
  rcases hp with ⟨s, hs0, hs1, rfl⟩
  refine ⟨(1 - s) * t₁ + s * t₂, by nlinarith, by nlinarith, ?_⟩
  push_cast; ring

private lemma left_mem_closedSeg (a b : ℂ) : a ∈ closedSeg a b := ⟨0, le_refl 0, zero_le_one, by simp⟩
private lemma right_mem_closedSeg (a b : ℂ) : b ∈ closedSeg a b := ⟨1, zero_le_one, le_refl 1, by simp⟩

/-- Build the trimmed continuous curve on `[0, 1]` from a vertex crossing `l` of `rotatedRect θ x a b`
from `S₁` to `S₂` (where `S₁, S₂ ⊆ rotatedRect θ x a b`). -/
lemma crossing_trimmed_curve (T : PeriodicTriangulation) {θ a b : ℝ} {x : ℂ} {S₁ S₂ : Set ℂ}
    (hS₁ : S₁ ⊆ rotatedRect θ x a b) (hS₂ : S₂ ⊆ rotatedRect θ x a b)
    {l : List T.V} (hlen : 2 ≤ l.length)
    (hint : ∀ (i : ℕ) (h0 : 0 < i) (hi : i + 1 < l.length), T.pos l[i] ∈ rotatedRect θ x a b)
    (hz₁ : ∃ z ∈ closedSeg (T.pos (l[0]'(by omega))) (T.pos (l[1]'(by omega))), z ∈ S₁)
    (hz₂ : ∃ z ∈ closedSeg (T.pos (l[l.length - 2]'(by omega))) (T.pos (l[l.length - 1]'(by omega))),
      z ∈ S₂) :
    ∃ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 ∈ S₁ ∧ γ 1 ∈ S₂ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ rotatedRect θ x a b) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ (i : ℕ) (hi : i + 1 < l.length),
        γ t ∈ closedSeg (T.pos l[i]) (T.pos l[i + 1])) := by
  rcases hz₁ with ⟨z₁, hz₁_seg, hz₁_S₁⟩
  rcases hz₂ with ⟨z₂, hz₂_seg, hz₂_S₂⟩
  by_cases hl2 : l.length = 2
  · refine ⟨plCurve [z₁, z₂], plCurve_continuousOn _ (by simp), ?_, ?_, ?_, ?_⟩
    · simpa [plCurve_zero [z₁, z₂] (by simp)] using hz₁_S₁
    · simpa [plCurve_one [z₁, z₂] (by simp)] using hz₂_S₂
    · intro t ht
      obtain ⟨k, hk, hseg⟩ := plCurve_mem_seg [z₁, z₂] (by simp) ht
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      exact rotatedRect_convex_seg θ x a b (hS₁ hz₁_S₁) (hS₂ hz₂_S₂) hseg
    · intro t ht
      obtain ⟨k, hk, hseg⟩ := plCurve_mem_seg [z₁, z₂] (by simp) ht
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      refine ⟨0, by omega, ?_⟩
      have hz₂_seg' : z₂ ∈ closedSeg (T.pos (l[0]'(by omega))) (T.pos (l[1]'(by omega))) := by
        have h0 : l.length - 2 = 0 := by omega
        have h1 : l.length - 1 = 1 := by omega
        simpa [h0, h1] using hz₂_seg
      exact closedSeg_subset_of_endpoints hz₁_seg hz₂_seg' hseg
  · have hl3 : 3 ≤ l.length := by omega
    let pts : List ℂ := List.ofFn fun idx : Fin l.length =>
      if idx.val = 0 then z₁
      else if idx.val = l.length - 1 then z₂
      else T.pos l[idx.val]
    have hpts_len : pts.length = l.length := by simp [pts]
    have hpts_2 : 2 ≤ pts.length := by omega
    refine ⟨plCurve pts, plCurve_continuousOn pts hpts_2, ?_, ?_, ?_, ?_⟩
    · rw [plCurve_zero pts hpts_2]
      simp [pts, hz₁_S₁]
    · rw [plCurve_one pts hpts_2]
      have hne0 : l.length - 1 ≠ 0 := by omega
      simp [pts, hpts_len, hne0, hz₂_S₂]
    · intro t ht
      obtain ⟨k, hk, hseg⟩ := plCurve_mem_seg pts hpts_2 ht
      have hpt_in : ∀ (m : ℕ) (hm : m < pts.length), pts[m] ∈ rotatedRect θ x a b := by
        intro m hm
        have hml : m < l.length := by omega
        simp only [pts, List.getElem_ofFn]
        split_ifs with h0 hlast
        · exact hS₁ hz₁_S₁
        · exact hS₂ hz₂_S₂
        · exact hint m (by omega) (by omega)
      exact rotatedRect_convex_seg θ x a b (hpt_in k (by omega)) (hpt_in (k + 1) hk) hseg
    · intro t ht
      obtain ⟨k, hk, hseg⟩ := plCurve_mem_seg pts hpts_2 ht
      have hkl : k + 1 < l.length := by omega
      refine ⟨k, hkl, ?_⟩
      simp only [pts, List.getElem_ofFn] at hseg
      by_cases hk0 : k = 0
      · subst hk0
        have h1ne : (1 : ℕ) ≠ l.length - 1 := by omega
        simp only [↓reduceIte, Nat.one_ne_zero, h1ne] at hseg
        exact closedSeg_subset_of_endpoints hz₁_seg (right_mem_closedSeg _ _) hseg
      · by_cases hklast : k + 1 = l.length - 1
        · have hk_eq : k = l.length - 2 := by omega
          have hk_ne_last : k ≠ l.length - 1 := by omega
          have hk1_ne0 : k + 1 ≠ 0 := by omega
          have hlast_ne0 : l.length - 1 ≠ 0 := by omega
          simp only [hk0, hk_ne_last, hk1_ne0, hklast, hlast_ne0, ↓reduceIte] at hseg
          have hz₂_seg' : z₂ ∈ closedSeg (T.pos l[k]) (T.pos l[k + 1]) := by
            have h1 : l[k] = l[l.length - 2]'(by omega) := by congr 1
            have h2 : l[k + 1] = l[l.length - 1]'(by omega) := by congr 1
            rwa [h1, h2]
          exact closedSeg_subset_of_endpoints (left_mem_closedSeg _ _) hz₂_seg' hseg
        · have hk_ne_last : k ≠ l.length - 1 := by omega
          have hk1_ne0 : k + 1 ≠ 0 := by omega
          simp only [hk0, hk_ne_last, hk1_ne0, hklast, ↓reduceIte] at hseg
          exact hseg

/-- **Overlapping Rectangle Crossings Share a Vertex**:
In `θ`-rotated coordinates around `0` (so `w(z) = e^{-iθ} z`), suppose `l₁` is a horizontal
crossing of `rotatedRect θ x₁ a₁ b₁` and `l₂` is a vertical crossing of `rotatedRect θ x₂ a₂ b₂`.
If the horizontal strip of `R₁` lies inside the vertical span of `R₂` AND the vertical strip of
`R₂` lies inside the horizontal span of `R₁`, then `l₁` and `l₂` share a vertex! -/
theorem overlapping_rect_crossings_share_vertex (T : PeriodicTriangulation) (θ : ℝ)
    {x₁ x₂ : ℂ} {a₁ b₁ a₂ b₂ : ℝ} {c₁ c₂ : Bool} {ω₁ ω₂ : T.V → Bool}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (hx_L : (Complex.exp (-(θ * Complex.I)) * x₁).re - a₁ / 2 ≤
            (Complex.exp (-(θ * Complex.I)) * x₂).re - a₂ / 2)
    (hx_R : (Complex.exp (-(θ * Complex.I)) * x₂).re + a₂ / 2 ≤
            (Complex.exp (-(θ * Complex.I)) * x₁).re + a₁ / 2)
    (hy_B : (Complex.exp (-(θ * Complex.I)) * x₂).im - b₂ / 2 ≤
            (Complex.exp (-(θ * Complex.I)) * x₁).im - b₁ / 2)
    (hy_T : (Complex.exp (-(θ * Complex.I)) * x₁).im + b₁ / 2 ≤
            (Complex.exp (-(θ * Complex.I)) * x₂).im + b₂ / 2)
    {l₁ l₂ : List T.V}
    (hl₁ : 2 ≤ l₁.length) (hw₁ : IsVertexWalk T.G l₁)
    (hi₁ : ∀ (i : ℕ) (h0 : 0 < i) (hi : i + 1 < l₁.length),
      T.pos l₁[i] ∈ rotatedRect θ x₁ a₁ b₁)
    (hs₁L : ∃ z ∈ closedSeg (T.pos (l₁[0]'(by omega))) (T.pos (l₁[1]'(by omega))),
      z ∈ rectLeftSide θ x₁ a₁ b₁)
    (hs₁R : ∃ z ∈ closedSeg (T.pos (l₁[l₁.length - 2]'(by omega))) (T.pos (l₁[l₁.length - 1]'(by omega))),
      z ∈ rectRightSide θ x₁ a₁ b₁)
    (hl₂ : 2 ≤ l₂.length) (hw₂ : IsVertexWalk T.G l₂)
    (hi₂ : ∀ (i : ℕ) (h0 : 0 < i) (hi : i + 1 < l₂.length),
      T.pos l₂[i] ∈ rotatedRect θ x₂ a₂ b₂)
    (hs₂B : ∃ z ∈ closedSeg (T.pos (l₂[0]'(by omega))) (T.pos (l₂[1]'(by omega))),
      z ∈ rectBottomSide θ x₂ a₂ b₂)
    (hs₂T : ∃ z ∈ closedSeg (T.pos (l₂[l₂.length - 2]'(by omega))) (T.pos (l₂[l₂.length - 1]'(by omega))),
      z ∈ rectTopSide θ x₂ a₂ b₂) :
    ∃ v : T.V, v ∈ l₁ ∧ v ∈ l₂ := by
  have hLsub : rectLeftSide θ x₁ a₁ b₁ ⊆ rotatedRect θ x₁ a₁ b₁ := fun z hz =>
    ⟨by rw [hz.1, abs_neg, abs_of_nonneg (by linarith)], hz.2⟩
  have hRsub : rectRightSide θ x₁ a₁ b₁ ⊆ rotatedRect θ x₁ a₁ b₁ := fun z hz =>
    ⟨by rw [hz.1, abs_of_nonneg (by linarith)], hz.2⟩
  have hBsub : rectBottomSide θ x₂ a₂ b₂ ⊆ rotatedRect θ x₂ a₂ b₂ := fun z hz =>
    ⟨hz.1, by rw [hz.2, abs_neg, abs_of_nonneg (by linarith)]⟩
  have hTsub : rectTopSide θ x₂ a₂ b₂ ⊆ rotatedRect θ x₂ a₂ b₂ := fun z hz =>
    ⟨hz.1, by rw [hz.2, abs_of_nonneg (by linarith)]⟩
  obtain ⟨γ₁, hγ₁_cont, hγ₁_0, hγ₁_1, hγ₁_rect, hγ₁_seg⟩ :=
    crossing_trimmed_curve T hLsub hRsub hl₁ hi₁ hs₁L hs₁R
  obtain ⟨γ₂, hγ₂_cont, hγ₂_0, hγ₂_1, hγ₂_rect, hγ₂_seg⟩ :=
    crossing_trimmed_curve T hBsub hTsub hl₂ hi₂ hs₂B hs₂T
  set e : ℂ := Complex.exp (-(θ * Complex.I))
  let ψ₁ : ℝ → ℂ := fun s => e * γ₁ s
  let ψ₂ : ℝ → ℂ := fun t => e * γ₂ t
  have hψ₁_cont : ContinuousOn ψ₁ (Set.Icc 0 1) := continuousOn_const.mul hγ₁_cont
  have hψ₂_cont : ContinuousOn ψ₂ (Set.Icc 0 1) := continuousOn_const.mul hγ₂_cont
  have hmul_sub : ∀ z c : ℂ, e * z = e * (z - c) + e * c := fun z c => by ring
  obtain ⟨s, hs, t, ht, hψ_eq⟩ := continuous_crossings_intersect
    (x₁ := (e * x₂).re - a₂ / 2) (x₂ := (e * x₂).re + a₂ / 2)
    (y₁ := (e * x₁).im - b₁ / 2) (y₂ := (e * x₁).im + b₁ / 2)
    hψ₁_cont hψ₂_cont
    (fun s hs => by
      have hmem := (hγ₁_rect s hs).2
      have hadd := congrArg Complex.im (hmul_sub (γ₁ s) x₁)
      simp only [Complex.add_im] at hadd
      have habs := abs_le.mp hmem
      constructor <;> dsimp only [ψ₁] <;> linarith)
    (by
      have h0 := hγ₁_0.1
      have hadd := congrArg Complex.re (hmul_sub (γ₁ 0) x₁)
      simp only [Complex.add_re] at hadd
      dsimp only [ψ₁]; linarith)
    (by
      have h1 := hγ₁_1.1
      have hadd := congrArg Complex.re (hmul_sub (γ₁ 1) x₁)
      simp only [Complex.add_re] at hadd
      dsimp only [ψ₁]; linarith)
    (fun t ht => by
      have hmem := (hγ₂_rect t ht).1
      have hadd := congrArg Complex.re (hmul_sub (γ₂ t) x₂)
      simp only [Complex.add_re] at hadd
      have habs := abs_le.mp hmem
      constructor <;> dsimp only [ψ₂] <;> linarith)
    (by
      have h0 := hγ₂_0.2
      have hadd := congrArg Complex.im (hmul_sub (γ₂ 0) x₂)
      simp only [Complex.add_im] at hadd
      dsimp only [ψ₂]; linarith)
    (by
      have h1 := hγ₂_1.2
      have hadd := congrArg Complex.im (hmul_sub (γ₂ 1) x₂)
      simp only [Complex.add_im] at hadd
      dsimp only [ψ₂]; linarith)
  have hγ_eq : γ₁ s = γ₂ t := mul_left_cancel₀ (Complex.exp_ne_zero _) hψ_eq
  obtain ⟨i, hi, hseg1⟩ := hγ₁_seg s hs
  obtain ⟨j, hj, hseg2⟩ := hγ₂_seg t ht
  rw [hγ_eq] at hseg1
  by_contra hnone
  push Not at hnone
  have hne11 : l₁[i] ≠ l₂[j] := fun h => hnone l₁[i] (List.getElem_mem _) (h.symm ▸ List.getElem_mem _)
  have hne12 : l₁[i] ≠ l₂[j + 1] := fun h => hnone l₁[i] (List.getElem_mem _) (h.symm ▸ List.getElem_mem _)
  have hne21 : l₁[i + 1] ≠ l₂[j] := fun h => hnone l₁[i + 1] (List.getElem_mem _) (h.symm ▸ List.getElem_mem _)
  have hne22 : l₁[i + 1] ≠ l₂[j + 1] := fun h => hnone l₁[i + 1] (List.getElem_mem _) (h.symm ▸ List.getElem_mem _)
  exact Set.disjoint_left.mp
    (T.disjoint_closedSeg_of_disjoint_endpoints (hw₁ i hi) (hw₂ j hj) hne11 hne12 hne21 hne22)
    hseg1 hseg2

/-- **Planar Complementarity (Black Horizontal vs. White Vertical)**:
On any periodic planar triangulation `T`, `H_B(x + R_θ(a, b))` and `V_W(x + R_θ(a, b))` are
disjoint (`0 ≤ a, 0 ≤ b`). -/
theorem disjoint_horizBlackCross_vertWhiteCross (T : PeriodicTriangulation)
    (θ : ℝ) (x : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Disjoint (horizBlackCross T θ x a b) (vertWhiteCross T θ x a b) := by
  rw [Set.disjoint_left]
  rintro ω ⟨l₁, hl₁, hw₁, hc₁, hi₁, hs₁L, hs₁R⟩ ⟨l₂, hl₂, hw₂, hc₂, hi₂, hs₂B, hs₂T⟩
  obtain ⟨v, hv₁, hv₂⟩ := overlapping_rect_crossings_share_vertex T θ
    (c₁ := true) (c₂ := false) (ω₁ := ω) (ω₂ := ω)
    ha hb ha hb (le_refl _) (le_refl _) (le_refl _) (le_refl _)
    hl₁ hw₁ hi₁ hs₁L hs₁R hl₂ hw₂ hi₂ hs₂B hs₂T
  have h1 := hc₁ v hv₁
  have h2 := hc₂ v hv₂
  rw [h1] at h2
  exact Bool.noConfusion h2

theorem disjoint_horizWhiteCross_vertBlackCross (T : PeriodicTriangulation)
    (θ : ℝ) (x : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Disjoint (horizWhiteCross T θ x a b) (vertBlackCross T θ x a b) := by
  rw [Set.disjoint_left]
  rintro ω ⟨l₁, hl₁, hw₁, hc₁, hi₁, hs₁L, hs₁R⟩ ⟨l₂, hl₂, hw₂, hc₂, hi₂, hs₂B, hs₂T⟩
  obtain ⟨v, hv₁, hv₂⟩ := overlapping_rect_crossings_share_vertex T θ
    (c₁ := false) (c₂ := true) (ω₁ := ω) (ω₂ := ω)
    ha hb ha hb (le_refl _) (le_refl _) (le_refl _) (le_refl _)
    hl₁ hw₁ hi₁ hs₁L hs₁R hl₂ hw₂ hi₂ hs₂B hs₂T
  have h1 := hc₁ v hv₁
  have h2 := hc₂ v hv₂
  rw [h1] at h2
  exact Bool.noConfusion h2

/-! ### 3. Monotonicity, Finite Support, Lattice Shift, Flip, and `π/2`-Rotation -/

lemma isUpperSet_horizBlackCross (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ) (a b : ℝ) :
    IsUpperSet (horizBlackCross T θ x a b) := by
  intro ω₁ ω₂ hle ⟨l, hl, hw, hc, hi, hs1, hs2⟩
  refine ⟨l, hl, hw, fun v hv => ?_, hi, hs1, hs2⟩
  have h1 := hc v hv
  have h2 := hle v
  rw [h1] at h2
  exact Bool.eq_true_of_true_le h2

lemma isUpperSet_vertBlackCross (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ) (a b : ℝ) :
    IsUpperSet (vertBlackCross T θ x a b) := by
  intro ω₁ ω₂ hle ⟨l, hl, hw, hc, hi, hs1, hs2⟩
  refine ⟨l, hl, hw, fun v hv => ?_, hi, hs1, hs2⟩
  have h1 := hc v hv
  have h2 := hle v
  rw [h1] at h2
  exact Bool.eq_true_of_true_le h2

lemma isLowerSet_horizWhiteCross (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ) (a b : ℝ) :
    IsLowerSet (horizWhiteCross T θ x a b) := by
  intro ω₁ ω₂ hle ⟨l, hl, hw, hc, hi, hs1, hs2⟩
  refine ⟨l, hl, hw, fun v hv => ?_, hi, hs1, hs2⟩
  have h1 := hc v hv
  have h2 := hle v
  rw [h1] at h2
  cases h : ω₂ v with
  | false => rfl
  | true => rw [h] at h2; cases (Bool.le_iff_imp.mp h2 rfl)

lemma isLowerSet_vertWhiteCross (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ) (a b : ℝ) :
    IsLowerSet (vertWhiteCross T θ x a b) := by
  intro ω₁ ω₂ hle ⟨l, hl, hw, hc, hi, hs1, hs2⟩
  refine ⟨l, hl, hw, fun v hv => ?_, hi, hs1, hs2⟩
  have h1 := hc v hv
  have h2 := hle v
  rw [h1] at h2
  cases h : ω₂ v with
  | false => rfl
  | true => rw [h] at h2; cases (Bool.le_iff_imp.mp h2 rfl)

lemma rotatedRect_norm_le {θ a b : ℝ} {x z : ℂ} (hz : z ∈ rotatedRect θ x a b) :
    ‖z - x‖ ≤ a / 2 + b / 2 := by
  have he : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
    have : -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  set w := Complex.exp (-(θ * Complex.I)) * (z - x)
  have hnw : ‖z - x‖ = ‖w‖ := by
    simp only [w, norm_mul, he, one_mul]
  rw [hnw]
  calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
    _ ≤ a / 2 + b / 2 := add_le_add hz.1 hz.2

lemma flipConfig_preimage_horizBlackCross (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ) (a b : ℝ) :
    flipConfig ⁻¹' horizBlackCross T θ x a b = horizWhiteCross T θ x a b := by
  ext ω
  simp only [Set.mem_preimage, horizBlackCross, horizWhiteCross, Set.mem_setOf_eq,
    HasColorCrossing, flipConfig]
  refine exists_congr fun l => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_left fun _ => forall_congr' fun v => forall_congr' fun _ => ?_
  cases ω v <;> simp

lemma flipConfig_preimage_vertBlackCross (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ) (a b : ℝ) :
    flipConfig ⁻¹' vertBlackCross T θ x a b = vertWhiteCross T θ x a b := by
  ext ω
  simp only [Set.mem_preimage, vertBlackCross, vertWhiteCross, Set.mem_setOf_eq,
    HasColorCrossing, flipConfig]
  refine exists_congr fun l => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_left fun _ => forall_congr' fun v => forall_congr' fun _ => ?_
  cases ω v <;> simp

/-- Rotation by `π / 2` swaps horizontal and vertical crossings:
`vertBlackCross T θ x a b = horizBlackCross T (θ + π / 2) x b a`. -/
lemma vertBlackCross_eq_horizBlackCross_rot (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ) (a b : ℝ) :
    vertBlackCross T θ x a b = horizBlackCross T (θ + Real.pi / 2) x b a := by
  have hexp : Complex.exp (-(((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I)) =
      -Complex.I * Complex.exp (-(θ * Complex.I)) := by
    have h1 : -(((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        -((Real.pi / 2 : ℂ) * Complex.I) + -(θ * Complex.I) := by push_cast; ring
    rw [h1, Complex.exp_add]
    have hpi : Complex.exp (-((Real.pi / 2 : ℂ) * Complex.I)) = -Complex.I := by
      rw [Complex.exp_neg, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      simp
    rw [hpi]
  have hrot_re : ∀ z : ℂ,
      (Complex.exp (-(((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I)) * (z - x)).re =
      (Complex.exp (-(θ * Complex.I)) * (z - x)).im := fun z => by
    rw [hexp, mul_assoc, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
  have hrot_im : ∀ z : ℂ,
      (Complex.exp (-(((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I)) * (z - x)).im =
      -(Complex.exp (-(θ * Complex.I)) * (z - x)).re := fun z => by
    rw [hexp, mul_assoc, neg_mul, Complex.neg_im, Complex.I_mul_im]
  have hrect : rotatedRect (θ + Real.pi / 2) x b a = rotatedRect θ x a b := by
    ext z
    simp only [rotatedRect, Set.mem_setOf_eq, hrot_re, hrot_im, abs_neg]
    exact and_comm
  have hbot : rectLeftSide (θ + Real.pi / 2) x b a = rectBottomSide θ x a b := by
    ext z
    simp only [rectLeftSide, rectBottomSide, Set.mem_setOf_eq, hrot_re, hrot_im, abs_neg]
    exact and_comm
  have htop : rectRightSide (θ + Real.pi / 2) x b a = rectTopSide θ x a b := by
    ext z
    simp only [rectRightSide, rectTopSide, Set.mem_setOf_eq, hrot_re, hrot_im, abs_neg]
    exact and_comm
  ext ω
  simp only [vertBlackCross, horizBlackCross, Set.mem_setOf_eq, hrect, hbot, htop]

/-- Lattice-vector shift of a rectangle crossing event. -/
lemma shiftConfig_preimage_horizBlackCross (T : PeriodicTriangulation) (a : ℤ × ℤ)
    (θ : ℝ) (x : ℂ) (w h : ℝ) :
    shiftConfig T a ⁻¹' horizBlackCross T θ x w h =
      horizBlackCross T θ (x + (a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂) w h := by
  set shift : ℂ := (a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂
  have hshift_sub : ∀ z : ℂ, (z + shift) - (x + shift) = z - x := fun z => by ring
  have hpos_shift : ∀ v : T.V, T.pos (T.shiftV a v) = T.pos v + shift := fun v => by
    simp only [shift, T.shiftV_pos]; ring
  have hseg_shift : ∀ (u v : T.V) (z : ℂ),
      z ∈ closedSeg (T.pos u) (T.pos v) ↔
      z + shift ∈ closedSeg (T.pos (T.shiftV a u)) (T.pos (T.shiftV a v)) := by
    intro u v z; constructor
    · rintro ⟨t, ht0, ht1, rfl⟩
      refine ⟨t, ht0, ht1, ?_⟩
      rw [hpos_shift u, hpos_shift v]; push_cast; ring
    · rintro ⟨t, ht0, ht1, hz⟩
      refine ⟨t, ht0, ht1, ?_⟩
      rw [hpos_shift u, hpos_shift v] at hz
      have : z + shift = (((1 - t : ℝ) : ℂ) * T.pos u + (t : ℂ) * T.pos v) + shift := by
        rw [hz]; push_cast; ring
      exact add_right_cancel this
  ext ω
  simp only [Set.mem_preimage, horizBlackCross, Set.mem_setOf_eq, HasColorCrossing, shiftConfig]
  constructor
  · rintro ⟨l, hlen, hwalk, hcol, hint, ⟨z₁, hz₁_seg, hz₁_L⟩, ⟨z₂, hz₂_seg, hz₂_R⟩⟩
    refine ⟨l.map (T.shiftV a), by simpa using hlen, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (T.shiftV_adj a _ _).mpr (hwalk i hi)
    · intro v hv
      rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
      exact hcol u hu
    · intro i h0 hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map, hpos_shift, rotatedRect, Set.mem_setOf_eq]
      have hmem := hint i h0 hi
      simp only [rotatedRect, Set.mem_setOf_eq] at hmem
      have : T.pos l[i] + shift - (x + (a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂) = T.pos l[i] - x := by
        simp only [shift]; ring
      simpa [this] using hmem
    · refine ⟨z₁ + shift, ?_, ?_⟩
      · simp only [List.getElem_map]
        exact (hseg_shift _ _ _).mp hz₁_seg
      · simp only [rectLeftSide, Set.mem_setOf_eq] at hz₁_L ⊢
        have : z₁ + shift - (x + (a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂) = z₁ - x := by
          simp only [shift]; ring
        simpa [this] using hz₁_L
    · refine ⟨z₂ + shift, ?_, ?_⟩
      · simp only [List.length_map, List.getElem_map]
        exact (hseg_shift _ _ _).mp hz₂_seg
      · simp only [rectRightSide, Set.mem_setOf_eq] at hz₂_R ⊢
        have : z₂ + shift - (x + (a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂) = z₂ - x := by
          simp only [shift]; ring
        simpa [this] using hz₂_R
  · rintro ⟨l, hlen, hwalk, hcol, hint, ⟨z₁, hz₁_seg, hz₁_L⟩, ⟨z₂, hz₂_seg, hz₂_R⟩⟩
    refine ⟨l.map (T.shiftV (-a)), by simpa using hlen, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (T.shiftV_adj (-a) _ _).mpr (hwalk i hi)
    · intro v hv
      rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
      rw [T.shiftV_add_neg_cancel]
      exact hcol u hu
    · intro i h0 hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map, rotatedRect, Set.mem_setOf_eq]
      have hpos_neg : T.pos (T.shiftV (-a) l[i]) = T.pos l[i] - shift := by
        have h := hpos_shift (T.shiftV (-a) l[i])
        rw [T.shiftV_add_neg_cancel] at h
        linear_combination -h
      have hmem := hint i h0 hi
      simp only [rotatedRect, Set.mem_setOf_eq] at hmem
      have : T.pos l[i] - shift - x = T.pos l[i] - (x + (a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂) := by
        simp only [shift]; ring
      simpa [hpos_neg, this] using hmem
    · refine ⟨z₁ - shift, ?_, ?_⟩
      · simp only [List.getElem_map]
        rw [hseg_shift, sub_add_cancel, T.shiftV_add_neg_cancel, T.shiftV_add_neg_cancel]
        exact hz₁_seg
      · simp only [rectLeftSide, Set.mem_setOf_eq] at hz₁_L ⊢
        have : z₁ - shift - x = z₁ - (x + (a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂) := by
          simp only [shift]; ring
        simpa [this] using hz₁_L
    · refine ⟨z₂ - shift, ?_, ?_⟩
      · simp only [List.length_map, List.getElem_map]
        rw [hseg_shift, sub_add_cancel, T.shiftV_add_neg_cancel, T.shiftV_add_neg_cancel]
        exact hz₂_seg
      · simp only [rectRightSide, Set.mem_setOf_eq] at hz₂_R ⊢
        have : z₂ - shift - x = z₂ - (x + (a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂) := by
          simp only [shift]; ring
        simpa [this] using hz₂_R

lemma shiftConfig_preimage_vertBlackCross (T : PeriodicTriangulation) (a : ℤ × ℤ)
    (θ : ℝ) (x : ℂ) (w h : ℝ) :
    shiftConfig T a ⁻¹' vertBlackCross T θ x w h =
      vertBlackCross T θ (x + (a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂) w h := by
  rw [vertBlackCross_eq_horizBlackCross_rot, vertBlackCross_eq_horizBlackCross_rot]
  exact shiftConfig_preimage_horizBlackCross T a (θ + Real.pi / 2) x h w

/-- Every `y ∈ ℂ` lies within `T.dLambda` of a lattice point `(a.1) * v₁ + (a.2) * v₂`. -/
theorem exists_lattice_approx (T : PeriodicTriangulation) (y : ℂ) :
    ∃ a : ℤ × ℤ, ‖(a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂ - y‖ ≤ T.dLambda := by
  set D : ℝ := T.v₁.re * T.v₂.im - T.v₁.im * T.v₂.re
  have hD : D ≠ 0 := T.lattice_indep
  let α : ℝ := (y.re * T.v₂.im - y.im * T.v₂.re) / D
  let β : ℝ := (T.v₁.re * y.im - T.v₁.im * y.re) / D
  have hy : y = (α : ℂ) * T.v₁ + (β : ℂ) * T.v₂ := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, α, β]
      field_simp [hD]; simp only [D]; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, α, β]
      field_simp [hD]; simp only [D]; ring
  let a : ℤ × ℤ := (⌊α⌋, ⌊β⌋)
  refine ⟨a, ?_⟩
  have hsub : (a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂ - y =
      (((a.1 : ℝ) - α : ℝ) : ℂ) * T.v₁ + (((a.2 : ℝ) - β : ℝ) : ℂ) * T.v₂ := by
    conv_lhs => rw [hy]
    push_cast; ring
  rw [hsub]
  have h1 : |(a.1 : ℝ) - α| ≤ 1 := by
    have hlo : (⌊α⌋ : ℝ) ≤ α := Int.floor_le α
    have hhi : α < (⌊α⌋ : ℝ) + 1 := Int.lt_floor_add_one α
    exact abs_le.mpr ⟨by simp only [a]; linarith, by simp only [a]; linarith⟩
  have h2 : |(a.2 : ℝ) - β| ≤ 1 := by
    have hlo : (⌊β⌋ : ℝ) ≤ β := Int.floor_le β
    have hhi : β < (⌊β⌋ : ℝ) + 1 := Int.lt_floor_add_one β
    exact abs_le.mpr ⟨by simp only [a]; linarith, by simp only [a]; linarith⟩
  calc ‖(((a.1 : ℝ) - α : ℝ) : ℂ) * T.v₁ + (((a.2 : ℝ) - β : ℝ) : ℂ) * T.v₂‖
      ≤ ‖(((a.1 : ℝ) - α : ℝ) : ℂ) * T.v₁‖ + ‖(((a.2 : ℝ) - β : ℝ) : ℂ) * T.v₂‖ := norm_add_le _ _
    _ = |(a.1 : ℝ) - α| * ‖T.v₁‖ + |(a.2 : ℝ) - β| * ‖T.v₂‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * ‖T.v₁‖ + 1 * ‖T.v₂‖ := by
        nlinarith [norm_nonneg T.v₁, norm_nonneg T.v₂]
    _ = T.dLambda := by simp [PeriodicTriangulation.dLambda]

/-- Every shifted horizontal crossing `20m × n` at a lattice point has probability `= hProb`. -/
lemma critMeasure_horizBlackCross_lattice (T : PeriodicTriangulation) (a : ℤ × ℤ)
    (θ : ℝ) (w h : ℝ) :
    (T.critMeasure).real
      (horizBlackCross T θ ((a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂) w h) =
    hProb T PeriodicTriangulation.halfParam θ w h := by
  have hpre := shiftConfig_preimage_horizBlackCross T a θ 0 w h
  simp only [zero_add] at hpre
  rw [← hpre, PeriodicTriangulation.critMeasure,
      percMeasure_shift_eq T PeriodicTriangulation.halfParam a
        (dependsOnFinset_horizBlackCross T θ 0 w h)]
  rfl

lemma critMeasure_vertBlackCross_lattice (T : PeriodicTriangulation) (a : ℤ × ℤ)
    (θ : ℝ) (w h : ℝ) :
    (T.critMeasure).real
      (vertBlackCross T θ ((a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂) w h) =
    vProb T PeriodicTriangulation.halfParam θ w h := by
  have hpre := shiftConfig_preimage_vertBlackCross T a θ 0 w h
  simp only [zero_add] at hpre
  rw [← hpre, PeriodicTriangulation.critMeasure,
      percMeasure_shift_eq T PeriodicTriangulation.halfParam a
        (dependsOnFinset_vertBlackCross T θ 0 w h)]
  rfl

/-! ### 4. Discrete Winding Number, Simple Loop Extraction, and 4-Rectangle Annulus Circuit -/

/-- Discrete winding sum `∑_{i} arg((P[i+1] - z) / (P[i] - z))` of a closed polygon `P` around `z`. -/
noncomputable def windingSum (P : List ℂ) (z : ℂ) : ℝ :=
  ∑ i : Fin P.length,
    Complex.arg ((P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)) - z) /
      (P[i.val] - z))

/-- If `z ∉ closedSeg u v`, then `(v - z) / (u - z)` does not lie on the negative real ray `(-∞, 0]`. -/
lemma div_sub_mem_slitPlane_of_not_mem_closedSeg {u v z : ℂ} (hz : z ∉ closedSeg u v) :
    (v - z) / (u - z) ∈ Complex.slitPlane := by
  have hu : u - z ≠ 0 := by
    intro h; exact hz ⟨0, le_refl 0, zero_le_one, by simp [sub_eq_zero.mp h]⟩
  have hv : v - z ≠ 0 := by
    intro h; exact hz ⟨1, zero_le_one, le_refl 1, by simp [sub_eq_zero.mp h]⟩
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hre, him⟩
  set r : ℝ := ((v - z) / (u - z)).re
  have hr_le : r ≤ 0 := hre
  have hdiv_eq : (v - z) / (u - z) = (r : ℂ) := Complex.ext rfl (by simp [him])
  have hr_ne : r ≠ 0 := by
    intro hr0
    have : (v - z) / (u - z) = 0 := by rw [hdiv_eq, hr0]; simp
    exact hv ((div_eq_zero_iff.mp this).resolve_right hu)
  have hr_neg : r < 0 := lt_of_le_of_ne hr_le hr_ne
  have hvz : v - z = (r : ℂ) * (u - z) := (div_eq_iff hu).mp hdiv_eq
  let t : ℝ := 1 / (1 - r)
  have h1mr : 0 < 1 - r := by linarith
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one h1mr).mpr (by linarith)
  refine hz ⟨t, ht0, ht1, ?_⟩
  have h1mt : 1 - t = -r / (1 - r) := by
    simp only [t]; field_simp [ne_of_gt h1mr]; ring
  have hlin : ((1 - t : ℝ) : ℂ) * (u - z) + (t : ℂ) * (v - z) = 0 := by
    rw [hvz, h1mt]; simp only [t]; push_cast
    field_simp [show (1 : ℂ) - (r : ℂ) ≠ 0 by
      intro h; have := congrArg Complex.re h; simp at this; linarith]
    ring
  have hsub : ((1 - t : ℝ) : ℂ) * u + (t : ℂ) * v - z =
      ((1 - t : ℝ) : ℂ) * (u - z) + (t : ℂ) * (v - z) := by push_cast; ring
  exact (sub_eq_zero.mp (by rw [hsub, hlin])).symm

lemma arg_div_eq_sub_of_pos_re {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Complex.arg (b / a) = Complex.arg b - Complex.arg a := by
  have ha_slit : a ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl ha)
  have hb_slit : b ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hb)
  have ha_bd : |Complex.arg a| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha)
  have hb_bd : |Complex.arg b| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb)
  have ha_ne : a ≠ 0 := Complex.slitPlane_ne_zero ha_slit
  have hb_ne : b ≠ 0 := Complex.slitPlane_ne_zero hb_slit
  have hdiff_lo : -Real.pi < Complex.arg b - Complex.arg a := by
    linarith [(abs_lt.mp ha_bd).2, (abs_lt.mp hb_bd).1]
  have hdiff_hi : Complex.arg b - Complex.arg a ≤ Real.pi := by
    linarith [(abs_lt.mp ha_bd).1, (abs_lt.mp hb_bd).2]
  have hexp : Complex.exp (((Complex.arg b - Complex.arg a : ℝ) : ℂ) * Complex.I) =
      (b / a) / ((‖b / a‖ : ℝ) : ℂ) := by
    have hnorm : (‖b / a‖ : ℂ) = (‖b‖ : ℂ) / (‖a‖ : ℂ) := by rw [norm_div]; push_cast; rfl
    have h1 : Complex.exp ((Complex.arg b : ℂ) * Complex.I) = b / (‖b‖ : ℂ) := by
      have := Complex.norm_mul_exp_arg_mul_I b
      exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb_ne))
        (by rw [mul_comm, this])
    have h2 : Complex.exp ((Complex.arg a : ℂ) * Complex.I) = a / (‖a‖ : ℂ) := by
      have := Complex.norm_mul_exp_arg_mul_I a
      exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha_ne))
        (by rw [mul_comm, this])
    rw [show (((Complex.arg b - Complex.arg a : ℝ) : ℂ) * Complex.I) =
          (Complex.arg b : ℂ) * Complex.I - (Complex.arg a : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_sub, h1, h2, hnorm]
    field_simp [ha_ne, hb_ne, Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha_ne),
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb_ne)]
  have harg_norm : Complex.arg ((b / a) / ((‖b / a‖ : ℝ) : ℂ)) = Complex.arg (b / a) := by
    rw [div_eq_inv_mul, ← Complex.ofReal_inv,
        Complex.arg_real_mul _ (inv_pos.mpr (norm_pos_iff.mpr (div_ne_zero hb_ne ha_ne)))]
  rw [← harg_norm, ← hexp, Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨hdiff_lo, hdiff_hi⟩

/-- Cyclic `+1` bijection on `Fin n` (`1 ≤ n`). -/
private def finShiftEquiv (n : ℕ) (hn : 1 ≤ n) : Fin n ≃ Fin n where
  toFun i := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  left_inv i := by
    ext; dsimp
    by_cases hlast : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlast, show i.val + 1 + n - 1 = i.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · have heq : i.val + 1 = n := by omega
      rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  right_inv i := by
    ext; dsimp
    by_cases h0 : i.val = 0
    · have hlt : n - 1 < n := by omega
      have h1 : n - 1 + 1 = n := by omega
      rw [h0, zero_add, Nat.mod_eq_of_lt hlt, h1, Nat.mod_self]
    · have hlt : i.val - 1 < n := by omega
      have h1 : i.val - 1 + 1 = i.val := by omega
      rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hlt, h1, Nat.mod_eq_of_lt i.isLt]

private lemma fin_sum_congr_len {n m : ℕ} (h : n = m) (f : Fin n → ℝ) (g : Fin m → ℝ)
    (hfg : ∀ (k : ℕ) (hk : k < n), f ⟨k, hk⟩ = g ⟨k, h ▸ hk⟩) :
    ∑ i : Fin n, f i = ∑ j : Fin m, g j := by
  subst h
  exact Finset.sum_congr rfl fun k _ => hfg k.val k.isLt

/-- `windingSum P z` is an integer multiple of `2 * π` whenever `z` avoids all edges of `P`. -/
lemma windingSum_exists_int (P : List ℂ) (hP : 1 ≤ P.length) (z : ℂ)
    (havoid : ∀ i : Fin P.length,
      z ∉ closedSeg P[i.val] (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)))) :
    ∃ k : ℤ, windingSum P z = (k : ℝ) * (2 * Real.pi) := by
  have hne : ∀ i : Fin P.length, P[i.val] - z ≠ 0 := by
    intro i h
    exact havoid i ⟨0, le_refl 0, zero_le_one, by simp [sub_eq_zero.mp h]⟩
  have hexp : Complex.exp ((windingSum P z : ℂ) * Complex.I) = 1 := by
    unfold windingSum
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    have hterm : ∀ i : Fin P.length,
        Complex.exp ((Complex.arg ((P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) - z) /
          (P[i.val] - z)) : ℂ) * Complex.I) =
        ((P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) - z) / (P[i.val] - z)) /
          ((‖(P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) - z) / (P[i.val] - z)‖ : ℝ) : ℂ) := by
      intro i
      set w := (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) - z) / (P[i.val] - z)
      have hw : w ≠ 0 := div_ne_zero (hne ⟨(i.val + 1) % P.length, Nat.mod_lt _ (by omega)⟩) (hne i)
      have := Complex.norm_mul_exp_arg_mul_I w
      exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))
        (by rw [mul_comm, this])
    simp_rw [hterm]
    -- Product of `((u_{i+1} / ‖u_{i+1}‖) / (u_i / ‖u_i‖))` over `Fin P.length` equals `1`!
    let f : Fin P.length → ℂ := fun i => (P[i.val] - z) / ((‖P[i.val] - z‖ : ℝ) : ℂ)
    have hfrac : ∀ i : Fin P.length,
        ((P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) - z) / (P[i.val] - z)) /
          ((‖(P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) - z) / (P[i.val] - z)‖ : ℝ) : ℂ) =
        f ⟨(i.val + 1) % P.length, Nat.mod_lt _ (by omega)⟩ / f i := by
      intro i
      simp only [f, norm_div, Complex.ofReal_div]
      have h1 : P[i.val] - z ≠ 0 := hne i
      have h2 : ((‖P[i.val] - z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h1)
      have h3 : P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) - z ≠ 0 :=
        hne ⟨(i.val + 1) % P.length, Nat.mod_lt _ (by omega)⟩
      have h4 : ((‖P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) - z‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h3)
      field_simp [h1, h2, h3, h4]
    simp_rw [hfrac, Finset.prod_div_distrib]
    let shift : Fin P.length ≃ Fin P.length := finShiftEquiv P.length hP
    have hprod_eq : ∏ i : Fin P.length, f (shift i) = ∏ i : Fin P.length, f i :=
      Equiv.prod_comp shift f
    have hprod_ne : ∏ i : Fin P.length, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ =>
        div_ne_zero (hne i) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne i)))
    have hnum_eq : ∏ i : Fin P.length, f ⟨(i.val + 1) % P.length, Nat.mod_lt _ (by omega)⟩ =
        ∏ i : Fin P.length, f (shift i) := rfl
    rw [hnum_eq, hprod_eq, div_self hprod_ne]
  rw [Complex.exp_eq_one_iff] at hexp
  rcases hexp with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have h1 : (windingSum P z : ℂ) = ((k : ℝ) * (2 * Real.pi) : ℂ) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hk]; push_cast; ring
  exact_mod_cast h1

/-- `windingSum P` is constant along any continuous curve `γ : [0, 1] → ℂ` avoiding all edges of `P`. -/
lemma windingSum_const_on_path (P : List ℂ) (hP : 1 ≤ P.length) {γ : ℝ → ℂ}
    (hγ : ContinuousOn γ (Set.Icc 0 1))
    (havoid : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin P.length,
      γ t ∉ closedSeg P[i.val] (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)))) :
    windingSum P (γ 0) = windingSum P (γ 1) := by
  have hcont : ContinuousOn (fun t => windingSum P (γ t)) (Set.Icc 0 1) := by
    unfold windingSum
    have hsum_cont : ∀ (I : Finset (Fin P.length)),
        ContinuousOn (fun t => ∑ i ∈ I, Complex.arg ((P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) - γ t) /
          (P[i.val] - γ t))) (Set.Icc 0 1) := by
      intro I
      induction I using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert i I hi ih =>
        simp_rw [Finset.sum_insert hi]
        refine ContinuousOn.add ?_ ih
        intro t ht
        have hne : P[i.val] - γ t ≠ 0 := by
          intro h; exact havoid t ht i ⟨0, le_refl 0, zero_le_one, by simp [sub_eq_zero.mp h]⟩
        have hslit := div_sub_mem_slitPlane_of_not_mem_closedSeg (havoid t ht i)
        have hdiv_cont : ContinuousWithinAt
            (fun s => (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) - γ s) / (P[i.val] - γ s))
            (Set.Icc 0 1) t :=
          (continuousWithinAt_const.sub (hγ t ht)).div (continuousWithinAt_const.sub (hγ t ht)) hne
        exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
          (Complex.continuousAt_arg hslit) hdiv_cont
    exact hsum_cont Finset.univ
  -- If `windingSum P (γ 0) ≠ windingSum P (γ 1)`, IVT gives a non-integer multiple of `2π`!
  by_contra hne
  obtain ⟨k₀, hk₀⟩ := windingSum_exists_int P hP (γ 0) (havoid 0 ⟨le_refl 0, zero_le_one⟩)
  obtain ⟨k₁, hk₁⟩ := windingSum_exists_int P hP (γ 1) (havoid 1 ⟨zero_le_one, le_refl 1⟩)
  have h2pi : 0 < 2 * Real.pi := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmid_in : (k₀ : ℝ) * (2 * Real.pi) + Real.pi ∈
        Set.Icc (windingSum P (γ 0)) (windingSum P (γ 1)) := by
      have hklt : k₀ < k₁ := by
        by_contra hge
        have : (k₁ : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (not_lt.mp hge)
        nlinarith
      have hkle : (k₀ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hklt)
      exact ⟨by linarith, by nlinarith⟩
    obtain ⟨t, ht, ht_eq⟩ := intermediate_value_Icc zero_le_one hcont hmid_in
    obtain ⟨k, hk⟩ := windingSum_exists_int P hP (γ t) (havoid t ht)
    have hdiff : ((k - k₀ : ℤ) : ℝ) * (2 * Real.pi) = Real.pi := by
      push_cast; linarith
    have h2 : (2 : ℝ) * ((k - k₀ : ℤ) : ℝ) = 1 := by nlinarith [Real.pi_pos]
    have h2int : (2 : ℤ) * (k - k₀) = 1 := by exact_mod_cast h2
    omega
  · have hmid_in : (k₁ : ℝ) * (2 * Real.pi) + Real.pi ∈
        Set.Icc (windingSum P (γ 1)) (windingSum P (γ 0)) := by
      have hklt : k₁ < k₀ := by
        by_contra hge
        have : (k₀ : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast (not_lt.mp hge)
        nlinarith
      have hkle : (k₁ : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hklt)
      exact ⟨by linarith, by nlinarith⟩
    obtain ⟨t, ht, ht_eq⟩ := intermediate_value_Icc' zero_le_one hcont hmid_in
    obtain ⟨k, hk⟩ := windingSum_exists_int P hP (γ t) (havoid t ht)
    have hdiff : ((k - k₁ : ℤ) : ℝ) * (2 * Real.pi) = Real.pi := by
      push_cast; linarith
    have h2 : (2 : ℝ) * ((k - k₁ : ℤ) : ℝ) = 1 := by nlinarith [Real.pi_pos]
    have h2int : (2 : ℤ) * (k - k₁) = 1 := by exact_mod_cast h2
    omega

/-- `windingSum P z = 0` whenever all vertices of `P` lie in `openDisk x R` and `z ∉ openDisk x R`. -/
lemma windingSum_eq_zero_of_outside_disk (P : List ℂ) (hP : 1 ≤ P.length)
    {x z : ℂ} {R : ℝ} (hPin : ∀ p ∈ P, ‖p - x‖ < R) (hz : R ≤ ‖z - x‖) :
    windingSum P z = 0 := by
  have hxz_ne : x - z ≠ 0 := by
    intro h
    have h0 : ‖z - x‖ = 0 := by rw [← norm_neg, neg_sub, h, norm_zero]
    have hRpos : 0 < R := lt_of_le_of_lt (norm_nonneg _) (hPin P[0] (List.getElem_mem _))
    linarith
  have hpos_re : ∀ i : Fin P.length, 0 < ((P[i.val] - z) / (x - z)).re := by
    intro i
    have hlt : ‖(P[i.val] - z) / (x - z) - 1‖ < 1 := by
      have heq : (P[i.val] - z) / (x - z) - 1 = (P[i.val] - x) / (x - z) := by
        field_simp [hxz_ne]; ring
      rw [heq, norm_div, div_lt_one (norm_pos_iff.mpr hxz_ne)]
      have h1 : ‖P[i.val] - x‖ < R := hPin P[i.val] (List.getElem_mem _)
      have h2 : ‖x - z‖ = ‖z - x‖ := norm_sub_rev x z
      linarith
    have hre_lt : |((P[i.val] - z) / (x - z)).re - 1| < 1 := by
      have := Complex.abs_re_le_norm ((P[i.val] - z) / (x - z) - 1)
      simp only [Complex.sub_re, Complex.one_re] at this
      linarith
    linarith [(abs_lt.mp hre_lt).1]
  unfold windingSum
  let g : Fin P.length → ℝ := fun i => Complex.arg ((P[i.val] - z) / (x - z))
  have hterm : ∀ i : Fin P.length,
      Complex.arg ((P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) - z) / (P[i.val] - z)) =
      g ⟨(i.val + 1) % P.length, Nat.mod_lt _ (by omega)⟩ - g i := by
    intro i
    have hdiv : (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) - z) / (P[i.val] - z) =
        ((P[(i.val + 1) % P.length]'(Nat.mod_lt _ (by omega)) - z) / (x - z)) /
        ((P[i.val] - z) / (x - z)) := by
      field_simp [hxz_ne]
    rw [hdiv]
    exact arg_div_eq_sub_of_pos_re (hpos_re i)
      (hpos_re ⟨(i.val + 1) % P.length, Nat.mod_lt _ (by omega)⟩)
  simp_rw [hterm, Finset.sum_sub_distrib]
  let shift : Fin P.length ≃ Fin P.length := finShiftEquiv P.length hP
  have hsum_eq : ∑ i : Fin P.length, g ⟨(i.val + 1) % P.length, Nat.mod_lt _ (by omega)⟩ =
      ∑ i : Fin P.length, g (shift i) := rfl
  rw [hsum_eq, Equiv.sum_comp shift g, sub_self]

/-- Helper: `arg (w⁻¹) = -arg w` for `w ∈ slitPlane`. -/
private lemma arg_inv_of_slitPlane {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    Complex.arg w⁻¹ = -Complex.arg w := by
  have him : Complex.arg w ≠ Real.pi := by
    intro h
    rw [Complex.arg_eq_pi_iff] at h
    rcases Complex.mem_slitPlane_iff.mp hw with hre | him'
    · linarith [h.1]
    · exact him' h.2
  rw [Complex.arg_inv, if_neg him]

/-- **Simple Cycle Extraction from a Closed Walk with Nonzero Winding Number**:
Any closed walk `W` in `T.G` avoiding `x` on all edges and having `windingSum (W.map T.pos) x ≠ 0`
contains a **simple cycle** `cyc` (`3 ≤ cyc.length`, `cyc.Nodup`, cyclic adjacency, subset of
vertices of `W`) with `windingSum (cyc.map T.pos) x ≠ 0`! -/
theorem extract_simple_cycle_nonzero_winding (T : PeriodicTriangulation) (x : ℂ) :
    ∀ (n : ℕ) (W : List T.V), W.length = n → 1 ≤ W.length →
      (∀ i : Fin W.length,
        T.G.Adj W[i.val]
          (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))) →
      (∀ i : Fin W.length,
        x ∉ closedSeg (T.pos W[i.val])
          (T.pos (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))))) →
      windingSum (W.map T.pos) x ≠ 0 →
      ∃ cyc : List T.V, 3 ≤ cyc.length ∧ cyc.Nodup ∧
        (∀ v ∈ cyc, v ∈ W) ∧
        (∀ i : Fin cyc.length,
          T.G.Adj cyc[i.val]
            (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))) ∧
        windingSum (cyc.map T.pos) x ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hWlen hW1 hWadj hWavoid hWwind
    -- First rule out `W.length = 1` (loopless) and `W.length = 2` (back-and-forth has winding 0)!
    have hW3 : 3 ≤ W.length := by
      by_contra hlt
      have hcases : W.length = 1 ∨ W.length = 2 := by omega
      rcases hcases with h1 | h2
      · have hadj0 := hWadj ⟨0, by omega⟩
        have heq0 : W[(0 + 1) % W.length]'(Nat.mod_lt _ (by omega)) = W[0]'(by omega) := by
          congr 1; simp [h1]
        rw [heq0] at hadj0
        exact T.G.loopless.irrefl _ hadj0
      · have h0 := hWavoid ⟨0, by omega⟩
        have hslit := div_sub_mem_slitPlane_of_not_mem_closedSeg h0
        have hwind0 : windingSum (W.map T.pos) x = 0 := by
          unfold windingSum
          have hlenm : (W.map T.pos).length = 2 := by simp [h2]
          have hsum2 : ∑ i : Fin (W.map T.pos).length,
              Complex.arg (((W.map T.pos)[(i.val + 1) % (W.map T.pos).length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)) - x) /
                ((W.map T.pos)[i.val] - x)) =
              ∑ i : Fin 2, Complex.arg ((T.pos (W[(i.val + 1) % 2]'(by omega)) - x) /
                (T.pos (W[i.val]'(by omega)) - x)) := by
            refine fin_sum_congr_len hlenm _ _ fun k hk => ?_
            simp only [List.getElem_map, List.length_map, h2]
          rw [hsum2, Fin.sum_univ_two]
          simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.one_mod, Nat.reduceAdd, Nat.mod_self]
          have hinv : ((T.pos (W[0]'(by omega)) - x) / (T.pos (W[1]'(by omega)) - x)) =
              ((T.pos (W[1]'(by omega)) - x) / (T.pos (W[0]'(by omega)) - x))⁻¹ := by
            rw [inv_div]
          rw [hinv]
          have hslit' : (T.pos (W[1]'(by omega)) - x) / (T.pos (W[0]'(by omega)) - x) ∈
              Complex.slitPlane := by
            simpa [h2] using hslit
          rw [arg_inv_of_slitPlane hslit']
          ring
        exact hWwind hwind0
    by_cases hnd : W.Nodup
    · exact ⟨W, hW3, hnd, fun _ h => h, hWadj, hWwind⟩
    · -- `W` has a repeated vertex `W[i] = W[j]` with `0 ≤ i < j < W.length`!
      have hdup : ∃ i j : Fin W.length, i.val < j.val ∧ W[i.val] = W[j.val] := by
        rw [List.nodup_iff_injective_getElem] at hnd
        unfold Function.Injective at hnd
        push Not at hnd
        rcases hnd with ⟨i, j, hij_eq, hij_ne⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
        · exact ⟨i, j, hlt, hij_eq⟩
        · exact ⟨j, i, hgt, hij_eq.symm⟩
      rcases hdup with ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, hWij⟩
      dsimp only at hij hWij
      -- Split `W` into `W₁ = W.extract i j` (length `j - i`) and
      -- `W₂ = W.drop j ++ W.take i` (length `W.length - (j - i)`)!
      let W₁ : List T.V := (W.drop i).take (j - i)
      let W₂ : List T.V := W.drop j ++ W.take i
      have hW₁_len : W₁.length = j - i := by simp [W₁]; omega
      have hW₂_len : W₂.length = W.length - (j - i) := by simp [W₂]; omega
      have hW₁_pos : 1 ≤ W₁.length := by omega
      have hW₂_pos : 1 ≤ W₂.length := by omega
      have hW₁_lt : W₁.length < n := by omega
      have hW₂_lt : W₂.length < n := by omega
      have hW₁_get : ∀ (k : ℕ) (hk : k < W₁.length), W₁[k] = W[i + k]'(by omega) := by
        intro k hk
        simp only [W₁, List.getElem_take, List.getElem_drop]
      have hW₂_get_lo : ∀ (k : ℕ) (hk : k < W.length - j),
          W₂[k]'(by omega) = W[j + k]'(by omega) := by
        intro k hk
        simp only [W₂]
        rw [List.getElem_append_left (by simp; omega), List.getElem_drop]
      have hW₂_get_hi : ∀ (k : ℕ) (hk1 : W.length - j ≤ k) (hk2 : k < W₂.length),
          W₂[k] = W[k - (W.length - j)]'(by omega) := by
        intro k hk1 hk2
        simp only [W₂]
        rw [List.getElem_append_right (by simp; omega), List.getElem_take]
        congr 1; simp only [List.length_drop]
      -- Edge correspondence: every edge of `W₁` is an edge of `W` at index `i + k`,
      -- and every edge of `W₂` is an edge of `W` at index `(j + k) % W.length`!
      have hW₁_edge : ∀ k : Fin W₁.length,
          W₁[k.val] = W[i + k.val]'(by omega) ∧
          W₁[(k.val + 1) % W₁.length]'(Nat.mod_lt _ (by omega)) =
            W[(i + k.val + 1) % W.length]'(Nat.mod_lt _ (by omega)) := by
        intro k
        refine ⟨hW₁_get k.val k.isLt, ?_⟩
        by_cases hlast : k.val + 1 < W₁.length
        · trans W₁[k.val + 1]'hlast
          · congr 1; exact Nat.mod_eq_of_lt hlast
          · rw [hW₁_get (k.val + 1) hlast]
            congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have heq : k.val + 1 = W₁.length := by omega
          trans W₁[0]'(by omega)
          · congr 1; rw [heq, Nat.mod_self]
          · rw [hW₁_get 0 (by omega)]
            have hi0 : W[i + 0]'(by omega) = W[i]'hi := by congr 1
            rw [hi0, hWij]
            congr 1; rw [show i + k.val + 1 = j by omega, Nat.mod_eq_of_lt hj]
      have hW₂_edge : ∀ k : Fin W₂.length,
          W₂[k.val] = W[(j + k.val) % W.length]'(Nat.mod_lt _ (by omega)) ∧
          W₂[(k.val + 1) % W₂.length]'(Nat.mod_lt _ (by omega)) =
            W[((j + k.val) % W.length + 1) % W.length]'(Nat.mod_lt _ (by omega)) := by
        intro k
        have hidx : ∀ m : ℕ, (hm : m < W₂.length) →
            W₂[m]'hm = W[(j + m) % W.length]'(Nat.mod_lt _ (by omega)) := by
          intro m hm
          by_cases hlo : m < W.length - j
          · rw [hW₂_get_lo m hlo]; congr 1; exact (Nat.mod_eq_of_lt (by omega)).symm
          · rw [hW₂_get_hi m (by omega) hm]
            congr 1
            rw [show j + m = (m - (W.length - j)) + W.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        refine ⟨hidx k.val k.isLt, ?_⟩
        by_cases hlast : k.val + 1 < W₂.length
        · trans W₂[k.val + 1]'hlast
          · congr 1; exact Nat.mod_eq_of_lt hlast
          · rw [hidx (k.val + 1) hlast]
            congr 1
            rw [show j + (k.val + 1) = (j + k.val) + 1 by omega,
                Nat.add_mod (j + k.val) 1, Nat.add_mod ((j + k.val) % W.length) 1, Nat.mod_mod]
        · have heq : k.val + 1 = W₂.length := by omega
          trans W₂[0]'(by omega)
          · congr 1; rw [heq, Nat.mod_self]
          · rw [hidx 0 (by omega)]
            have hj0 : W[(j + 0) % W.length]'(Nat.mod_lt _ (by omega)) = W[j]'hj := by
              congr 1; rw [add_zero, Nat.mod_eq_of_lt hj]
            rw [hj0, ← hWij]
            congr 1
            by_cases hi0 : i = 0
            · have hk_val : k.val = W.length - j - 1 := by omega
              have hlt1 : W.length - 1 < W.length := by omega
              rw [hk_val, show j + (W.length - j - 1) = W.length - 1 by omega,
                  Nat.mod_eq_of_lt hlt1, show W.length - 1 + 1 = W.length by omega,
                  Nat.mod_self, hi0]
            · have hmod1 : (j + k.val) % W.length = i - 1 := by
                have hlt1 : i - 1 < W.length := by omega
                rw [show j + k.val = (i - 1) + W.length by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt hlt1]
              rw [hmod1, show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]
      -- Winding sum splits additively: `windingSum W = windingSum W₁ + windingSum W₂`!
      have hwind_split : windingSum (W.map T.pos) x =
          windingSum (W₁.map T.pos) x + windingSum (W₂.map T.pos) x := by
        let f : Fin W.length → ℝ := fun m =>
          Complex.arg ((T.pos (W[(m.val + 1) % W.length]'(Nat.mod_lt _ (by omega))) - x) /
            (T.pos W[m.val] - x))
        have hW_eq : windingSum (W.map T.pos) x = ∑ m : Fin W.length, f m := by
          unfold windingSum
          refine fin_sum_congr_len (by simp) _ _ fun m hm => ?_
          simp only [f, List.getElem_map, List.length_map]
        have hW₁_eq : windingSum (W₁.map T.pos) x =
            ∑ k : Fin W₁.length, f ⟨i + k.val, by omega⟩ := by
          unfold windingSum
          refine fin_sum_congr_len (by simp) _ _ fun k hk => ?_
          have hk1 : k < W₁.length := by simpa using hk
          simp only [f, List.getElem_map, List.length_map]
          have he := hW₁_edge ⟨k, hk1⟩
          rw [he.1, he.2]
        have hW₂_eq : windingSum (W₂.map T.pos) x =
            ∑ k : Fin W₂.length, f ⟨(j + k.val) % W.length, Nat.mod_lt _ (by omega)⟩ := by
          unfold windingSum
          refine fin_sum_congr_len (by simp) _ _ fun k hk => ?_
          have hk2 : k < W₂.length := by simpa using hk
          simp only [f, List.getElem_map, List.length_map]
          have he := hW₂_edge ⟨k, hk2⟩
          rw [he.1, he.2]
        rw [hW_eq, hW₁_eq, hW₂_eq]
        -- Partition `Fin W.length` into `S₁ = {m | i ≤ m < j}` and `S₂ = S₁ᶜ`!
        let S₁ : Finset (Fin W.length) := Finset.univ.filter fun m => i ≤ m.val ∧ m.val < j
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin W.length => i ≤ m.val ∧ m.val < j) f]
        congr 1
        · symm
          refine Finset.sum_bij (fun (k : Fin W₁.length) _ => (⟨i + k.val, by omega⟩ : Fin W.length))
            (fun k _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
            (fun k₁ _ k₂ _ h => by ext; have := congrArg Fin.val h; dsimp at this; omega)
            (fun m hm => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
              exact ⟨⟨m.val - i, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩)
            (fun _ _ => rfl)
        · symm
          refine Finset.sum_bij
            (fun (k : Fin W₂.length) _ => (⟨(j + k.val) % W.length, Nat.mod_lt _ (by omega)⟩ : Fin W.length))
            (fun k _ => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le, not_lt]
              by_cases hlo : k.val < W.length - j
              · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
              · left
                rw [show j + k.val = (k.val - (W.length - j)) + W.length by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega)
            (fun k₁ _ k₂ _ h => by
              have hv := congrArg Fin.val h; dsimp at hv
              have hk1 := k₁.isLt; have hk2 := k₂.isLt
              ext
              by_cases h1 : k₁.val < W.length - j <;> by_cases h2 : k₂.val < W.length - j
              · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
              · have hlt2 : k₂.val - (W.length - j) < W.length := by omega
                have h2eq : (j + k₂.val) % W.length = k₂.val - (W.length - j) := by
                  rw [show j + k₂.val = (k₂.val - (W.length - j)) + W.length by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
                rw [Nat.mod_eq_of_lt (by omega), h2eq] at hv; omega
              · have hlt1 : k₁.val - (W.length - j) < W.length := by omega
                have h1eq : (j + k₁.val) % W.length = k₁.val - (W.length - j) := by
                  rw [show j + k₁.val = (k₁.val - (W.length - j)) + W.length by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
                rw [h1eq, Nat.mod_eq_of_lt (by omega)] at hv; omega
              · have hlt1 : k₁.val - (W.length - j) < W.length := by omega
                have hlt2 : k₂.val - (W.length - j) < W.length := by omega
                have h1eq : (j + k₁.val) % W.length = k₁.val - (W.length - j) := by
                  rw [show j + k₁.val = (k₁.val - (W.length - j)) + W.length by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
                have h2eq : (j + k₂.val) % W.length = k₂.val - (W.length - j) := by
                  rw [show j + k₂.val = (k₂.val - (W.length - j)) + W.length by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
                rw [h1eq, h2eq] at hv; omega)
            (fun m hm => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le, not_lt] at hm
              rcases hm with hlt | hge
              · have hlt2 : W.length - j + m.val < W₂.length := by omega
                refine ⟨⟨W.length - j + m.val, hlt2⟩, Finset.mem_univ _, ?_⟩
                ext; dsimp
                rw [show j + (W.length - j + m.val) = m.val + W.length by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt m.isLt]
              · have hlt2 : m.val - j < W₂.length := by omega
                refine ⟨⟨m.val - j, hlt2⟩, Finset.mem_univ _, ?_⟩
                ext; dsimp
                rw [show j + (m.val - j) = m.val by omega, Nat.mod_eq_of_lt m.isLt])
            (fun _ _ => rfl)
      have hsub₁ : ∀ v ∈ W₁, v ∈ W := fun v hv =>
        List.mem_of_mem_drop (List.mem_of_mem_take hv)
      have hsub₂ : ∀ v ∈ W₂, v ∈ W := fun v hv => by
        rcases List.mem_append.mp hv with h | h
        · exact List.mem_of_mem_drop h
        · exact List.mem_of_mem_take h
      by_cases hw1 : windingSum (W₁.map T.pos) x ≠ 0
      · obtain ⟨cyc, h3, hndc, hsubc, hadjc, hwindc⟩ := ih W₁.length hW₁_lt W₁ rfl hW₁_pos
          (fun k => by rw [(hW₁_edge k).1, (hW₁_edge k).2]; exact hWadj ⟨i + k.val, by omega⟩)
          (fun k => by rw [(hW₁_edge k).1, (hW₁_edge k).2]; exact hWavoid ⟨i + k.val, by omega⟩)
          hw1
        exact ⟨cyc, h3, hndc, fun v hv => hsub₁ v (hsubc v hv), hadjc, hwindc⟩
      · have hw2 : windingSum (W₂.map T.pos) x ≠ 0 := by
          intro h2; exact hWwind (by rw [hwind_split, not_not.mp hw1, h2, add_zero])
        obtain ⟨cyc, h3, hndc, hsubc, hadjc, hwindc⟩ := ih W₂.length hW₂_lt W₂ rfl hW₂_pos
          (fun k => by rw [(hW₂_edge k).1, (hW₂_edge k).2]; exact hWadj ⟨(j + k.val) % W.length, Nat.mod_lt _ (by omega)⟩)
          (fun k => by rw [(hW₂_edge k).1, (hW₂_edge k).2]; exact hWavoid ⟨(j + k.val) % W.length, Nat.mod_lt _ (by omega)⟩)
          hw2
        exact ⟨cyc, h3, hndc, fun v hv => hsub₂ v (hsubc v hv), hadjc, hwindc⟩

/-- Subwalk extraction between any two vertices `u, v` appearing in a vertex walk `l`. -/
private lemma subwalk_between {V : Type*} {G : SimpleGraph V} {l : List V}
    (hwalk : IsVertexWalk G l) {u v : V} (hu : u ∈ l) (hv : v ∈ l) :
    ∃ (s : List V) (hs : 1 ≤ s.length), IsVertexWalk G s ∧
      (∀ w ∈ s, w ∈ l) ∧ s[0]'(by omega) = u ∧ s[s.length - 1]'(by omega) = v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  rcases le_total i j with hij | hji
  · let s := (l.drop i).take (j - i + 1)
    have hslen : s.length = j - i + 1 := by simp [s]; omega
    have hsget : ∀ (k : ℕ) (hk : k < s.length), s[k] = l[i + k]'(by omega) := by
      intro k hk; simp [s]
    refine ⟨s, by omega, ?_, fun w hw => List.mem_of_mem_drop (List.mem_of_mem_take hw), ?_, ?_⟩
    · intro k hk
      rw [hsget k (by omega), hsget (k + 1) hk]
      have hstep := hwalk (i + k) (by omega)
      simpa [Nat.add_assoc] using hstep
    · rw [hsget 0 (by omega)]; simp
    · rw [hsget (s.length - 1) (by omega)]; congr 1; omega
  · let s := ((l.drop j).take (i - j + 1)).reverse
    have hslen : s.length = i - j + 1 := by simp [s]; omega
    have hsget : ∀ (k : ℕ) (hk : k < s.length), s[k] = l[i - k]'(by omega) := by
      intro k hk
      simp only [s, List.getElem_reverse, List.length_take, List.length_drop,
        List.getElem_take, List.getElem_drop]
      congr 1; omega
    refine ⟨s, by omega, ?_, fun w hw => List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hw)), ?_, ?_⟩
    · intro k hk
      rw [hsget k (by omega), hsget (k + 1) hk]
      have hidx : i - (k + 1) + 1 = i - k := by omega
      have hstep := (hwalk (i - (k + 1)) (by omega)).symm
      simpa [hidx] using hstep
    · rw [hsget 0 (by omega)]; simp
    · rw [hsget (s.length - 1) (by omega)]; congr 1; omega

/-- Helper: angle telescoping along a walk whose points lie in a rotated open right half-plane
`{p | 0 < (e * (p - x)).re}`! -/
private lemma walk_arg_telescope {e x : ℂ} (he : e ≠ 0) {pts : List ℂ} (hpts : 1 ≤ pts.length)
    (hpos : ∀ p ∈ pts, 0 < (e * (p - x)).re) :
    ∑ k : Fin (pts.length - 1),
      Complex.arg ((pts[k.val + 1]'(by omega) - x) / (pts[k.val]'(by omega) - x)) =
    Complex.arg (e * (pts[pts.length - 1]'(by omega) - x)) -
    Complex.arg (e * (pts[0]'(by omega) - x)) := by
  have hterm : ∀ k : Fin (pts.length - 1),
      Complex.arg ((pts[k.val + 1]'(by omega) - x) / (pts[k.val]'(by omega) - x)) =
      Complex.arg (e * (pts[k.val + 1]'(by omega) - x)) -
      Complex.arg (e * (pts[k.val]'(by omega) - x)) := by
    intro k
    have hdiv : (pts[k.val + 1]'(by omega) - x) / (pts[k.val]'(by omega) - x) =
        (e * (pts[k.val + 1]'(by omega) - x)) / (e * (pts[k.val]'(by omega) - x)) := by
      field_simp [he]
    rw [hdiv]
    exact arg_div_eq_sub_of_pos_re (hpos _ (List.getElem_mem _)) (hpos _ (List.getElem_mem _))
  simp_rw [hterm]
  have htel : ∀ n (hn : n < pts.length),
      ∑ k : Fin n,
        (Complex.arg (e * (pts[k.val + 1]'(by omega) - x)) -
         Complex.arg (e * (pts[k.val]'(by omega) - x))) =
      Complex.arg (e * (pts[n]'hn - x)) -
      Complex.arg (e * (pts[0]'(by omega) - x)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ m ihm =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ihm (by omega)]
      ring
  exact htel (pts.length - 1) (by omega)

/-- Quarter-turn argument identity: for `z` in Q4 (`re > 0, im < 0`), `arg(i z) - arg(z) = π/2`. -/
private lemma arg_I_mul_sub_arg_of_Q4 {z : ℂ} (hre : 0 < z.re) (him : z.im < 0) :
    Complex.arg (Complex.I * z) - Complex.arg z = Real.pi / 2 := by
  have h1 : 0 < (Complex.I * z).re := by simp; linarith
  have hdiv : (Complex.I * z) / z = Complex.I := by
    have hz : z ≠ 0 := fun h => by simp [h] at hre
    exact mul_div_cancel_right₀ Complex.I hz
  rw [← arg_div_eq_sub_of_pos_re hre h1, hdiv, Complex.arg_I]

/-- Quarter-turn argument identity: for `z` in Q1 (`re > 0, im > 0`), `arg(z) - arg(-i z) = π/2`. -/
private lemma arg_sub_arg_neg_I_mul_of_Q1 {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) :
    Complex.arg z - Complex.arg (-Complex.I * z) = Real.pi / 2 := by
  have h1 : 0 < (-Complex.I * z).re := by simp; linarith
  have hdiv : z / (-Complex.I * z) = Complex.I := by
    have hz : z ≠ 0 := fun h => by simp [h] at hre
    field_simp [hz, Complex.I_ne_zero]
    simp [Complex.I_sq]
  rw [← arg_div_eq_sub_of_pos_re h1 hre, hdiv, Complex.arg_I]

/-- Quarter-turn argument identity: for `z` in Q2 (`re < 0, im > 0`), `arg(-i z) - arg(-z) = π/2`. -/
private lemma arg_neg_I_mul_sub_arg_neg_of_Q2 {z : ℂ} (hre : z.re < 0) (him : 0 < z.im) :
    Complex.arg (-Complex.I * z) - Complex.arg (-z) = Real.pi / 2 := by
  have h1 : 0 < (-Complex.I * z).re := by simp; linarith
  have h2 : 0 < (-z).re := by simp; linarith
  have hdiv : (-Complex.I * z) / (-z) = Complex.I := by
    have hz : z ≠ 0 := fun h => by simp [h] at hre
    field_simp [hz]
  rw [← arg_div_eq_sub_of_pos_re h2 h1, hdiv, Complex.arg_I]

/-- Quarter-turn argument identity: for `z` in Q3 (`re < 0, im < 0`), `arg(-z) - arg(i z) = π/2`. -/
private lemma arg_neg_sub_arg_I_mul_of_Q3 {z : ℂ} (hre : z.re < 0) (him : z.im < 0) :
    Complex.arg (-z) - Complex.arg (Complex.I * z) = Real.pi / 2 := by
  have h1 : 0 < (-z).re := by simp; linarith
  have h2 : 0 < (Complex.I * z).re := by simp; linarith
  have hdiv : (-z) / (Complex.I * z) = Complex.I := by
    have hz : z ≠ 0 := fun h => by simp [h] at hre
    field_simp [hz, Complex.I_ne_zero]
    simp [Complex.I_sq]
  rw [← arg_div_eq_sub_of_pos_re h2 h1, hdiv, Complex.arg_I]

private lemma list_getElem_eq {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- Every vertex of a crossing of `rotatedRect 0 x₀ a b` lies within `T.dMax` of `rotatedRect 0 x₀ a b`. -/
private lemma crossing_verts_near_rect0 (T : PeriodicTriangulation) {x₀ : ℂ} {a b : ℝ} {S₁ S₂ : Set ℂ}
    (hS₁ : S₁ ⊆ rotatedRect 0 x₀ a b) (hS₂ : S₂ ⊆ rotatedRect 0 x₀ a b)
    {l : List T.V} (hlen : 2 ≤ l.length) (hwalk : IsVertexWalk T.G l)
    (hint : ∀ (i : ℕ) (h0 : 0 < i) (hi : i + 1 < l.length), T.pos l[i] ∈ rotatedRect 0 x₀ a b)
    (hz₁ : ∃ z ∈ closedSeg (T.pos (l[0]'(by omega))) (T.pos (l[1]'(by omega))), z ∈ S₁)
    (hz₂ : ∃ z ∈ closedSeg (T.pos (l[l.length - 2]'(by omega))) (T.pos (l[l.length - 1]'(by omega))),
      z ∈ S₂) :
    ∀ v ∈ l, |(T.pos v - x₀).re| ≤ a / 2 + T.dMax ∧ |(T.pos v - x₀).im| ≤ b / 2 + T.dMax := by
  intro v hv
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  have hnear : ∃ z ∈ rotatedRect 0 x₀ a b, ‖T.pos l[k] - z‖ ≤ T.dMax := by
    by_cases hk0 : k = 0
    · subst hk0
      rcases hz₁ with ⟨z, ⟨t, ht0, ht1, rfl⟩, hzS₁⟩
      refine ⟨_, hS₁ hzS₁, ?_⟩
      have hed := T.edge_dist_le_dMax (hwalk 0 (by omega))
      have hsub : T.pos l[0] - (((1 - t : ℝ) : ℂ) * T.pos l[0] + (t : ℂ) * T.pos l[1]) =
          (t : ℂ) * (T.pos l[0] - T.pos l[1]) := by push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
      nlinarith [T.dMax_nonneg]
    · by_cases hkl : k + 1 < l.length
      · exact ⟨T.pos l[k], hint k (by omega) hkl, by rw [sub_self, norm_zero]; exact T.dMax_nonneg⟩
      · have hkeq : k = l.length - 1 := by omega
        rcases hz₂ with ⟨z, ⟨t, ht0, ht1, rfl⟩, hzS₂⟩
        refine ⟨_, hS₂ hzS₂, ?_⟩
        have hwalk_last : T.G.Adj (l[l.length - 2]'(by omega)) (l[l.length - 1]'(by omega)) := by
          have hstep := hwalk (l.length - 2) (by omega)
          have hlast_eq : l[l.length - 2 + 1]'(by omega) = l[l.length - 1]'(by omega) := by congr 1; omega
          rwa [hlast_eq] at hstep
        have hed := T.edge_dist_le_dMax hwalk_last.symm
        have hsub : T.pos (l[l.length - 1]'(by omega)) -
            (((1 - t : ℝ) : ℂ) * T.pos (l[l.length - 2]'(by omega)) +
              (t : ℂ) * T.pos (l[l.length - 1]'(by omega))) =
            ((1 - t : ℝ) : ℂ) * (T.pos (l[l.length - 1]'(by omega)) -
              T.pos (l[l.length - 2]'(by omega))) := by push_cast; ring
        have hpos_eq : T.pos l[k] = T.pos (l[l.length - 1]'(by omega)) :=
          congrArg T.pos (list_getElem_eq hk (by omega) hkeq)
        rw [hpos_eq, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        nlinarith [T.dMax_nonneg]
  rcases hnear with ⟨z, hzR, hdist⟩
  have hzR' : |(z - x₀).re| ≤ a / 2 ∧ |(z - x₀).im| ≤ b / 2 := by
    simpa [rotatedRect] using hzR
  have hre : |(T.pos l[k] - z).re| ≤ T.dMax := le_trans (Complex.abs_re_le_norm _) hdist
  have him : |(T.pos l[k] - z).im| ≤ T.dMax := le_trans (Complex.abs_im_le_norm _) hdist
  constructor
  · have hEq : (T.pos l[k] - x₀).re = (T.pos l[k] - z).re + (z - x₀).re := by simp
    rw [hEq]; exact le_trans (abs_add_le _ _) (by linarith [hzR'.1])
  · have hEq : (T.pos l[k] - x₀).im = (T.pos l[k] - z).im + (z - x₀).im := by simp
    rw [hEq]; exact le_trans (abs_add_le _ _) (by linarith [hzR'.2])

set_option maxHeartbeats 800000 in
/-- **4-Rectangle Annulus Circuit Lemma**:
For `100 * T.dMax ≤ r`, the intersection of 4 overlapping aspect-ratio-10 (`2.7 r × 0.27 r`)
monochromatic crossings of color `b` framing `B(x, r)` inside `B(x, 2 r)` implies
`AnnulusCircuitEvent T b x r (2 * r)`! -/
theorem four_rects_subset_annulusCircuit (T : PeriodicTriangulation) (b : Bool) (x : ℂ) {r : ℝ}
    (hr : 100 * T.dMax ≤ r) :
    let w : ℝ := (27 / 100 : ℝ) * r
    let L : ℝ := 10 * w
    let off : ℝ := (1215 / 1000 : ℝ) * r
    let R_B := {ω | HasColorCrossing T b (rotatedRect 0 (x - (off : ℂ) * Complex.I) L w)
                      (rectLeftSide 0 (x - (off : ℂ) * Complex.I) L w)
                      (rectRightSide 0 (x - (off : ℂ) * Complex.I) L w) ω}
    let R_R := {ω | HasColorCrossing T b (rotatedRect 0 (x + (off : ℂ)) w L)
                      (rectBottomSide 0 (x + (off : ℂ)) w L)
                      (rectTopSide 0 (x + (off : ℂ)) w L) ω}
    let R_T := {ω | HasColorCrossing T b (rotatedRect 0 (x + (off : ℂ) * Complex.I) L w)
                      (rectLeftSide 0 (x + (off : ℂ) * Complex.I) L w)
                      (rectRightSide 0 (x + (off : ℂ) * Complex.I) L w) ω}
    let R_L := {ω | HasColorCrossing T b (rotatedRect 0 (x - (off : ℂ)) w L)
                      (rectBottomSide 0 (x - (off : ℂ)) w L)
                      (rectTopSide 0 (x - (off : ℂ)) w L) ω}
    (R_B ∩ R_R ∩ R_T ∩ R_L) ⊆ AnnulusCircuitEvent T b x r (2 * r) := by
  intro w L off R_B R_R R_T R_L ω ⟨⟨⟨hB, hR⟩, hT⟩, hL⟩
  have hd_pos : 0 < T.dMax := T.dMax_pos
  have hr_pos : 0 < r := by linarith
  have hw_nn : 0 ≤ w := by simp only [w]; positivity
  have hL_nn : 0 ≤ L := by simp only [L]; positivity
  rcases hB with ⟨lB, hlB, hwB, hcB, hiB, hsBL, hsBR⟩
  rcases hR with ⟨lR, hlR, hwR, hcR, hiR, hsRB, hsRT⟩
  rcases hT with ⟨lT, hlT, hwT, hcT, hiT, hsTL, hsTR⟩
  rcases hL with ⟨lL, hlL, hwL, hcL, hiL, hsLB, hsLT⟩
  -- Pairwise intersections of the 4 crossings!
  have hsubL : ∀ c a₁ b₁, 0 ≤ a₁ → rectLeftSide 0 c a₁ b₁ ⊆ rotatedRect 0 c a₁ b₁ :=
    fun _ _ _ ha _ hz => ⟨by rw [hz.1, abs_neg, abs_of_nonneg (by linarith)], hz.2⟩
  have hsubR : ∀ c a₁ b₁, 0 ≤ a₁ → rectRightSide 0 c a₁ b₁ ⊆ rotatedRect 0 c a₁ b₁ :=
    fun _ _ _ ha _ hz => ⟨by rw [hz.1, abs_of_nonneg (by linarith)], hz.2⟩
  have hsubB : ∀ c a₁ b₁, 0 ≤ b₁ → rectBottomSide 0 c a₁ b₁ ⊆ rotatedRect 0 c a₁ b₁ :=
    fun _ _ _ hb _ hz => ⟨hz.1, by rw [hz.2, abs_neg, abs_of_nonneg (by linarith)]⟩
  have hsubT : ∀ c a₁ b₁, 0 ≤ b₁ → rectTopSide 0 c a₁ b₁ ⊆ rotatedRect 0 c a₁ b₁ :=
    fun _ _ _ hb _ hz => ⟨hz.1, by rw [hz.2, abs_of_nonneg (by linarith)]⟩
  obtain ⟨vBR, hvBR_B, hvBR_R⟩ := overlapping_rect_crossings_share_vertex T 0
    (c₁ := b) (c₂ := b) (ω₁ := ω) (ω₂ := ω) hL_nn hw_nn hw_nn hL_nn
    (by simp [w, L, off]; linarith) (by simp [w, L, off]; linarith)
    (by simp [w, L, off]; linarith) (by simp [w, L, off]; linarith)
    hlB hwB hiB hsBL hsBR hlR hwR hiR hsRB hsRT
  obtain ⟨vTR, hvTR_T, hvTR_R⟩ := overlapping_rect_crossings_share_vertex T 0
    (c₁ := b) (c₂ := b) (ω₁ := ω) (ω₂ := ω) hL_nn hw_nn hw_nn hL_nn
    (by simp [w, L, off]; linarith) (by simp [w, L, off]; linarith)
    (by simp [w, L, off]; linarith) (by simp [w, L, off]; linarith)
    hlT hwT hiT hsTL hsTR hlR hwR hiR hsRB hsRT
  obtain ⟨vTL, hvTL_T, hvTL_L⟩ := overlapping_rect_crossings_share_vertex T 0
    (c₁ := b) (c₂ := b) (ω₁ := ω) (ω₂ := ω) hL_nn hw_nn hw_nn hL_nn
    (by simp [w, L, off]; linarith) (by simp [w, L, off]; linarith)
    (by simp [w, L, off]; linarith) (by simp [w, L, off]; linarith)
    hlT hwT hiT hsTL hsTR hlL hwL hiL hsLB hsLT
  obtain ⟨vBL, hvBL_B, hvBL_L⟩ := overlapping_rect_crossings_share_vertex T 0
    (c₁ := b) (c₂ := b) (ω₁ := ω) (ω₂ := ω) hL_nn hw_nn hw_nn hL_nn
    (by simp [w, L, off]; linarith) (by simp [w, L, off]; linarith)
    (by simp [w, L, off]; linarith) (by simp [w, L, off]; linarith)
    hlB hwB hiB hsBL hsBR hlL hwL hiL hsLB hsLT
  -- Coordinate bounds for every vertex in `lB, lR, lT, lL`!
  have hB_pos : ∀ v ∈ lB, |(T.pos v - x).re| ≤ 1.36 * r ∧
      -1.36 * r ≤ (T.pos v - x).im ∧ (T.pos v - x).im ≤ -1.07 * r := by
    intro v hv
    have h := crossing_verts_near_rect0 T (hsubL _ _ _ hL_nn) (hsubR _ _ _ hL_nn)
      hlB hwB hiB hsBL hsBR v hv
    have hre_eq : (T.pos v - (x - (off : ℂ) * Complex.I)).re = (T.pos v - x).re := by simp
    have him_eq : (T.pos v - (x - (off : ℂ) * Complex.I)).im = (T.pos v - x).im + off := by simp; ring
    rw [hre_eq] at h; rw [him_eq] at h
    have habs := abs_le.mp h.2
    simp only [w, L, off] at h habs
    exact ⟨by linarith, by linarith, by linarith⟩
  have hR_pos : ∀ v ∈ lR, 1.07 * r ≤ (T.pos v - x).re ∧ (T.pos v - x).re ≤ 1.36 * r ∧
      |(T.pos v - x).im| ≤ 1.36 * r := by
    intro v hv
    have h := crossing_verts_near_rect0 T (hsubB _ _ _ hL_nn) (hsubT _ _ _ hL_nn)
      hlR hwR hiR hsRB hsRT v hv
    have hre_eq : (T.pos v - (x + (off : ℂ))).re = (T.pos v - x).re - off := by simp; ring
    have him_eq : (T.pos v - (x + (off : ℂ))).im = (T.pos v - x).im := by simp
    rw [hre_eq] at h; rw [him_eq] at h
    have habs := abs_le.mp h.1
    simp only [w, L, off] at h habs
    exact ⟨by linarith, by linarith, by linarith⟩
  have hT_pos : ∀ v ∈ lT, |(T.pos v - x).re| ≤ 1.36 * r ∧
      1.07 * r ≤ (T.pos v - x).im ∧ (T.pos v - x).im ≤ 1.36 * r := by
    intro v hv
    have h := crossing_verts_near_rect0 T (hsubL _ _ _ hL_nn) (hsubR _ _ _ hL_nn)
      hlT hwT hiT hsTL hsTR v hv
    have hre_eq : (T.pos v - (x + (off : ℂ) * Complex.I)).re = (T.pos v - x).re := by simp
    have him_eq : (T.pos v - (x + (off : ℂ) * Complex.I)).im = (T.pos v - x).im - off := by simp; ring
    rw [hre_eq] at h; rw [him_eq] at h
    have habs := abs_le.mp h.2
    simp only [w, L, off] at h habs
    exact ⟨by linarith, by linarith, by linarith⟩
  have hL_pos : ∀ v ∈ lL, -1.36 * r ≤ (T.pos v - x).re ∧ (T.pos v - x).re ≤ -1.07 * r ∧
      |(T.pos v - x).im| ≤ 1.36 * r := by
    intro v hv
    have h := crossing_verts_near_rect0 T (hsubB _ _ _ hL_nn) (hsubT _ _ _ hL_nn)
      hlL hwL hiL hsLB hsLT v hv
    have hre_eq : (T.pos v - (x - (off : ℂ))).re = (T.pos v - x).re + off := by simp; ring
    have him_eq : (T.pos v - (x - (off : ℂ))).im = (T.pos v - x).im := by simp
    rw [hre_eq] at h; rw [him_eq] at h
    have habs := abs_le.mp h.1
    simp only [w, L, off] at h habs
    exact ⟨by linarith, by linarith, by linarith⟩
  -- Extract the 4 connecting subwalks `sB, sR, sT, sL`!
  obtain ⟨sB, hsB_len, hsB_w, hsB_sub, hsB_0, hsB_end⟩ := subwalk_between hwB hvBL_B hvBR_B
  obtain ⟨sR, hsR_len, hsR_w, hsR_sub, hsR_0, hsR_end⟩ := subwalk_between hwR hvBR_R hvTR_R
  obtain ⟨sT, hsT_len, hsT_w, hsT_sub, hsT_0, hsT_end⟩ := subwalk_between hwT hvTR_T hvTL_T
  obtain ⟨sL, hsL_len, hsL_w, hsL_sub, hsL_0, hsL_end⟩ := subwalk_between hwL hvTL_L hvBL_L
  -- Notice the 4 corners lie strictly in Q3, Q4, Q1, Q2 respectively, so each subwalk has length ≥ 2!
  have hQ3 : (T.pos vBL - x).re < 0 ∧ (T.pos vBL - x).im < 0 :=
    ⟨by linarith [(hL_pos vBL hvBL_L).2.1], by linarith [(hB_pos vBL hvBL_B).2.2]⟩
  have hQ4 : 0 < (T.pos vBR - x).re ∧ (T.pos vBR - x).im < 0 :=
    ⟨by linarith [(hR_pos vBR hvBR_R).1], by linarith [(hB_pos vBR hvBR_B).2.2]⟩
  have hQ1 : 0 < (T.pos vTR - x).re ∧ 0 < (T.pos vTR - x).im :=
    ⟨by linarith [(hR_pos vTR hvTR_R).1], by linarith [(hT_pos vTR hvTR_T).2.1]⟩
  have hQ2 : (T.pos vTL - x).re < 0 ∧ 0 < (T.pos vTL - x).im :=
    ⟨by linarith [(hL_pos vTL hvTL_L).2.1], by linarith [(hT_pos vTL hvTL_T).2.1]⟩
  have hsB_2 : 2 ≤ sB.length := by
    by_contra h; have h1 : sB.length = 1 := by omega
    have heq : vBL = vBR := by rw [← hsB_0, ← hsB_end]; congr 1; omega
    rw [heq] at hQ3; linarith [hQ3.1, hQ4.1]
  have hsR_2 : 2 ≤ sR.length := by
    by_contra h; have h1 : sR.length = 1 := by omega
    have heq : vBR = vTR := by rw [← hsR_0, ← hsR_end]; congr 1; omega
    rw [heq] at hQ4; linarith [hQ4.2, hQ1.2]
  have hsT_2 : 2 ≤ sT.length := by
    by_contra h; have h1 : sT.length = 1 := by omega
    have heq : vTR = vTL := by rw [← hsT_0, ← hsT_end]; congr 1; omega
    rw [heq] at hQ1; linarith [hQ1.1, hQ2.1]
  have hsL_2 : 2 ≤ sL.length := by
    by_contra h; have h1 : sL.length = 1 := by omega
    have heq : vTL = vBL := by rw [← hsL_0, ← hsL_end]; congr 1; omega
    rw [heq] at hQ2; linarith [hQ2.2, hQ3.2]
  -- Concatenate `sB.dropLast ++ sR.dropLast ++ sT.dropLast ++ sL.dropLast` into one closed walk `W`!
  let pB := sB.dropLast
  let pR := sR.dropLast
  let pT := sT.dropLast
  let pL := sL.dropLast
  let W : List T.V := pB ++ pR ++ pT ++ pL
  have hpB_len : pB.length = sB.length - 1 := List.length_dropLast
  have hpR_len : pR.length = sR.length - 1 := List.length_dropLast
  have hpT_len : pT.length = sT.length - 1 := List.length_dropLast
  have hpL_len : pL.length = sL.length - 1 := List.length_dropLast
  have hW_len : W.length = pB.length + pR.length + pT.length + pL.length := by
    simp [W, List.length_append, Nat.add_assoc]
  have hW_pos : 1 ≤ W.length := by omega
  -- Helper for cyclic edges of a 4-piece concatenation!
  have hW_mem_any : ∀ v ∈ W, v ∈ lB ∨ v ∈ lR ∨ v ∈ lT ∨ v ∈ lL := by
    intro v hv
    simp only [W, List.mem_append] at hv
    rcases hv with ((h | h) | h) | h
    · exact Or.inl (hsB_sub v (List.dropLast_subset _ h))
    · exact Or.inr (Or.inl (hsR_sub v (List.dropLast_subset _ h)))
    · exact Or.inr (Or.inr (Or.inl (hsT_sub v (List.dropLast_subset _ h))))
    · exact Or.inr (Or.inr (Or.inr (hsL_sub v (List.dropLast_subset _ h))))
  -- Distance bounds for EVERY vertex `v ∈ W`: `1.07 r ≤ ‖pos v - x‖ < 1.93 r`!
  have hW_annulus : ∀ v ∈ W, ω v = b ∧ 1.07 * r ≤ ‖T.pos v - x‖ ∧ ‖T.pos v - x‖ ≤ 1.93 * r := by
    intro v hv
    have hnorm_upper : ∀ z : ℂ, |z.re| ≤ 1.36 * r → |z.im| ≤ 1.36 * r → ‖z‖ ≤ 1.93 * r := by
      intro z hre him
      have hsq : ‖z‖ ^ 2 ≤ (1.93 * r) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h1 : z.re * z.re ≤ (1.36 * r) ^ 2 := by
          have hb := abs_le.mp hre; nlinarith
        have h2 : z.im * z.im ≤ (1.36 * r) ^ 2 := by
          have hb := abs_le.mp him; nlinarith
        nlinarith
      nlinarith [norm_nonneg z]
    rcases hW_mem_any v hv with h | h | h | h
    · have hp := hB_pos v h
      exact ⟨hcB v h,
        le_trans (by linarith [neg_le_abs (T.pos v - x).im]) (Complex.abs_im_le_norm _),
        hnorm_upper _ hp.1 (abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)⟩
    · have hp := hR_pos v h
      exact ⟨hcR v h,
        le_trans (by linarith [le_abs_self (T.pos v - x).re]) (Complex.abs_re_le_norm _),
        hnorm_upper _ (abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2.1]⟩) hp.2.2⟩
    · have hp := hT_pos v h
      exact ⟨hcT v h,
        le_trans (by linarith [le_abs_self (T.pos v - x).im]) (Complex.abs_im_le_norm _),
        hnorm_upper _ hp.1 (abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)⟩
    · have hp := hL_pos v h
      exact ⟨hcL v h,
        le_trans (by linarith [neg_le_abs (T.pos v - x).re]) (Complex.abs_re_le_norm _),
        hnorm_upper _ (abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2.1]⟩) hp.2.2⟩
  -- Describe EVERY cyclic edge `(W[i], W[(i+1)%W.length])` in terms of the 4 subwalks!
  have hgetW_B : ∀ (m : ℕ) (hm : m < pB.length), W[m]'(by omega) = sB[m]'(by omega) := by
    intro m hm
    simp only [W]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left hm, List.getElem_dropLast]
  have hgetW_R : ∀ (m : ℕ) (h1 : pB.length ≤ m) (h2 : m < pB.length + pR.length),
      W[m]'(by omega) = sR[m - pB.length]'(by omega) := by
    intro m h1 h2
    simp only [W]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right h1, List.getElem_dropLast]
  have hgetW_T : ∀ (m : ℕ) (h1 : pB.length + pR.length ≤ m) (h2 : m < pB.length + pR.length + pT.length),
      W[m]'(by omega) = sT[m - (pB.length + pR.length)]'(by omega) := by
    intro m h1 h2
    simp only [W]
    rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega), List.getElem_dropLast]
    simp only [List.length_append]
  have hgetW_L : ∀ (m : ℕ) (h1 : pB.length + pR.length + pT.length ≤ m) (h2 : m < W.length),
      W[m]'h2 = sL[m - (pB.length + pR.length + pT.length)]'(by omega) := by
    intro m h1 h2
    simp only [W]
    rw [List.getElem_append_right (by simp; omega), List.getElem_dropLast]
    simp only [List.length_append]
  have hW_edge_B : ∀ (k : ℕ) (hk : k < pB.length),
      W[k]'(by omega) = sB[k]'(by omega) ∧
      W[(k + 1) % W.length]'(Nat.mod_lt _ (by omega)) = sB[k + 1]'(by omega) := by
    intro k hk
    refine ⟨hgetW_B k hk, ?_⟩
    trans W[k + 1]'(by omega)
    · congr 1; exact Nat.mod_eq_of_lt (by omega)
    · by_cases h1' : k + 1 < pB.length
      · exact hgetW_B (k + 1) h1'
      · rw [hgetW_R (k + 1) (by omega) (by omega)]
        trans sR[0]'(by omega)
        · congr 1; omega
        · rw [hsR_0, ← hsB_end]; congr 1; omega
  have hW_edge_R : ∀ (k : ℕ) (hk : k < pR.length),
      W[pB.length + k]'(by omega) = sR[k]'(by omega) ∧
      W[(pB.length + k + 1) % W.length]'(Nat.mod_lt _ (by omega)) = sR[k + 1]'(by omega) := by
    intro k hk
    refine ⟨by rw [hgetW_R (pB.length + k) (by omega) (by omega)]; congr 1; omega, ?_⟩
    trans W[pB.length + k + 1]'(by omega)
    · congr 1; exact Nat.mod_eq_of_lt (by omega)
    · by_cases h2' : k + 1 < pR.length
      · rw [hgetW_R (pB.length + k + 1) (by omega) (by omega)]; congr 1; omega
      · rw [hgetW_T (pB.length + k + 1) (by omega) (by omega)]
        trans sT[0]'(by omega)
        · congr 1; omega
        · rw [hsT_0, ← hsR_end]; congr 1; omega
  have hW_edge_T : ∀ (k : ℕ) (hk : k < pT.length),
      W[pB.length + pR.length + k]'(by omega) = sT[k]'(by omega) ∧
      W[(pB.length + pR.length + k + 1) % W.length]'(Nat.mod_lt _ (by omega)) = sT[k + 1]'(by omega) := by
    intro k hk
    refine ⟨by rw [hgetW_T (pB.length + pR.length + k) (by omega) (by omega)]; congr 1; omega, ?_⟩
    trans W[pB.length + pR.length + k + 1]'(by omega)
    · congr 1; exact Nat.mod_eq_of_lt (by omega)
    · by_cases h3' : k + 1 < pT.length
      · rw [hgetW_T (pB.length + pR.length + k + 1) (by omega) (by omega)]; congr 1; omega
      · rw [hgetW_L (pB.length + pR.length + k + 1) (by omega) (by omega)]
        trans sL[0]'(by omega)
        · congr 1; omega
        · rw [hsL_0, ← hsT_end]; congr 1; omega
  have hW_edge_L : ∀ (k : ℕ) (hk : k < pL.length),
      W[pB.length + pR.length + pT.length + k]'(by omega) = sL[k]'(by omega) ∧
      W[(pB.length + pR.length + pT.length + k + 1) % W.length]'(Nat.mod_lt _ (by omega)) = sL[k + 1]'(by omega) := by
    intro k hk
    have hL1 : W[pB.length + pR.length + pT.length + k]'(by omega) = sL[k]'(by omega) := by
      rw [hgetW_L (pB.length + pR.length + pT.length + k) (by omega) (by omega)]
      exact list_getElem_eq _ _ (by omega)
    refine ⟨hL1, ?_⟩
    by_cases h4' : k + 1 < pL.length
    · have hidx : W[(pB.length + pR.length + pT.length + k + 1) % W.length]'(Nat.mod_lt _ (by omega)) =
          W[pB.length + pR.length + pT.length + k + 1]'(by omega) :=
        list_getElem_eq _ _ (Nat.mod_eq_of_lt (by omega))
      rw [hidx, hgetW_L (pB.length + pR.length + pT.length + k + 1) (by omega) (by omega)]
      exact list_getElem_eq _ _ (by omega)
    · have hmod0 : (pB.length + pR.length + pT.length + k + 1) % W.length = 0 := by
        rw [show pB.length + pR.length + pT.length + k + 1 = W.length by omega, Nat.mod_self]
      have hidx : W[(pB.length + pR.length + pT.length + k + 1) % W.length]'(Nat.mod_lt _ (by omega)) =
          W[0]'(by omega) := list_getElem_eq _ _ hmod0
      rw [hidx, hgetW_B 0 (by omega), hsB_0, ← hsL_end]
      exact list_getElem_eq _ _ (by omega)
  have hW_adj : ∀ i : Fin W.length,
      T.G.Adj W[i.val] (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (by omega))) := by
    intro i
    by_cases h1 : i.val < pB.length
    · have he := hW_edge_B i.val h1
      rw [he.1, he.2]; exact hsB_w i.val (by omega)
    · by_cases h2 : i.val < pB.length + pR.length
      · have he := hW_edge_R (i.val - pB.length) (by omega)
        have h1' : W[i.val] = sR[i.val - pB.length]'(by omega) := by
          trans W[pB.length + (i.val - pB.length)]'(by omega)
          · congr 1; omega
          · exact he.1
        have h2' : W[(i.val + 1) % W.length]'(Nat.mod_lt _ (by omega)) =
            sR[i.val - pB.length + 1]'(by omega) := by
          trans W[(pB.length + (i.val - pB.length) + 1) % W.length]'(Nat.mod_lt _ (by omega))
          · congr 1; congr 1; omega
          · exact he.2
        rw [h1', h2']; exact hsR_w (i.val - pB.length) (by omega)
      · by_cases h3 : i.val < pB.length + pR.length + pT.length
        · have he := hW_edge_T (i.val - (pB.length + pR.length)) (by omega)
          have h1' : W[i.val] = sT[i.val - (pB.length + pR.length)]'(by omega) := by
            trans W[pB.length + pR.length + (i.val - (pB.length + pR.length))]'(by omega)
            · congr 1; omega
            · exact he.1
          have h2' : W[(i.val + 1) % W.length]'(Nat.mod_lt _ (by omega)) =
              sT[i.val - (pB.length + pR.length) + 1]'(by omega) := by
            trans W[(pB.length + pR.length + (i.val - (pB.length + pR.length)) + 1) % W.length]'(Nat.mod_lt _ (by omega))
            · congr 1; congr 1; omega
            · exact he.2
          rw [h1', h2']; exact hsT_w (i.val - (pB.length + pR.length)) (by omega)
        · have he := hW_edge_L (i.val - (pB.length + pR.length + pT.length)) (by omega)
          have h1' : W[i.val] = sL[i.val - (pB.length + pR.length + pT.length)]'(by omega) := by
            trans W[pB.length + pR.length + pT.length + (i.val - (pB.length + pR.length + pT.length))]'(by omega)
            · congr 1; omega
            · exact he.1
          have h2' : W[(i.val + 1) % W.length]'(Nat.mod_lt _ (by omega)) =
              sL[i.val - (pB.length + pR.length + pT.length) + 1]'(by omega) := by
            trans W[(pB.length + pR.length + pT.length + (i.val - (pB.length + pR.length + pT.length)) + 1) % W.length]'(Nat.mod_lt _ (by omega))
            · congr 1; congr 1; omega
            · exact he.2
          rw [h1', h2']; exact hsL_w (i.val - (pB.length + pR.length + pT.length)) (by omega)
  -- Every segment of `W` stays outside `openDisk x r` (hence avoids `x`!)!
  have hW_seg_ge : ∀ (u v : T.V), u ∈ W → T.G.Adj u v →
      ∀ p ∈ closedSeg (T.pos u) (T.pos v), r < ‖p - x‖ := by
    rintro u v hu hadj p ⟨t, ht0, ht1, rfl⟩
    have hu_ge := (hW_annulus u hu).2.1
    have hed := T.edge_dist_le_dMax hadj
    have hdiff : (((1 - t : ℝ) : ℂ) * T.pos u + (t : ℂ) * T.pos v) - T.pos u =
        (t : ℂ) * (T.pos v - T.pos u) := by push_cast; ring
    have hnd : ‖(((1 - t : ℝ) : ℂ) * T.pos u + (t : ℂ) * T.pos v) - T.pos u‖ ≤ T.dMax := by
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0,
          norm_sub_rev (T.pos v) (T.pos u)]
      nlinarith [T.dMax_nonneg]
    have htri := norm_add_le
      (T.pos u - (((1 - t : ℝ) : ℂ) * T.pos u + (t : ℂ) * T.pos v))
      ((((1 - t : ℝ) : ℂ) * T.pos u + (t : ℂ) * T.pos v) - x)
    simp only [sub_add_sub_cancel] at htri
    rw [norm_sub_rev (T.pos u) (((1 - t : ℝ) : ℂ) * T.pos u + (t : ℂ) * T.pos v)] at htri
    linarith
  have hW_avoid_x : ∀ i : Fin W.length,
      x ∉ closedSeg (T.pos W[i.val]) (T.pos (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (by omega)))) := by
    intro i hmem
    have hgt := hW_seg_ge W[i.val] _ (List.getElem_mem _) (hW_adj i) x hmem
    simp at hgt
    linarith
  -- Compute `windingSum (W.map T.pos) x = 2 * Real.pi` by summing the 4 telescoping pieces!
  have hW_wind : windingSum (W.map T.pos) x = 2 * Real.pi := by
    let f : ℕ → ℝ := fun idx =>
      if h : idx < W.length then
        Complex.arg ((T.pos (W[(idx + 1) % W.length]'(Nat.mod_lt _ (by omega))) - x) /
          (T.pos (W[idx]'h) - x))
      else 0
    have hsum_range : windingSum (W.map T.pos) x = ∑ idx ∈ Finset.range W.length, f idx := by
      unfold windingSum
      rw [← Fin.sum_univ_eq_sum_range]
      refine fin_sum_congr_len (by simp) _ _ fun k hk => ?_
      have hkW : k < W.length := by simpa using hk
      simp only [f, hkW, ↓reduceDIte, List.getElem_map, List.length_map]
    rw [hsum_range, hW_len, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
    have hpieceB : ∑ k ∈ Finset.range pB.length, f k =
        Complex.arg (Complex.I * (T.pos vBR - x)) - Complex.arg (Complex.I * (T.pos vBL - x)) := by
      have hcongr : ∑ k ∈ Finset.range pB.length, f k =
          ∑ k : Fin ((sB.map T.pos).length - 1),
            Complex.arg (((sB.map T.pos)[k.val + 1]'(by have := k.isLt; simp at this ⊢; omega) - x) /
              ((sB.map T.pos)[k.val]'(by have := k.isLt; simp at this ⊢; omega) - x)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine fin_sum_congr_len (by simp [hpB_len]) _ _ fun k hk => ?_
        have hltW : k < W.length := by omega
        have he := hW_edge_B k hk
        dsimp only [f]
        rw [dif_pos hltW, List.getElem_map, List.getElem_map, he.1, he.2]
      rw [hcongr]
      have htel := walk_arg_telescope Complex.I_ne_zero (pts := sB.map T.pos) (x := x)
        (by simp; omega) (fun p hp => by
          rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
          simp only [Complex.I_mul_re]
          linarith [(hB_pos v (hsB_sub v hv)).2.2])
      simpa [List.getElem_map, hsB_0, hsB_end] using htel
    have hpieceR : ∑ k ∈ Finset.range pR.length, f (pB.length + k) =
        Complex.arg (T.pos vTR - x) - Complex.arg (T.pos vBR - x) := by
      have hcongr : ∑ k ∈ Finset.range pR.length, f (pB.length + k) =
          ∑ k : Fin ((sR.map T.pos).length - 1),
            Complex.arg (((sR.map T.pos)[k.val + 1]'(by have := k.isLt; simp at this ⊢; omega) - x) /
              ((sR.map T.pos)[k.val]'(by have := k.isLt; simp at this ⊢; omega) - x)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine fin_sum_congr_len (by simp [hpR_len]) _ _ fun k hk => ?_
        have hltW : pB.length + k < W.length := by omega
        have he := hW_edge_R k hk
        dsimp only [f]
        rw [dif_pos hltW, List.getElem_map, List.getElem_map, he.1, he.2]
      rw [hcongr]
      have htel := walk_arg_telescope one_ne_zero (pts := sR.map T.pos) (x := x)
        (by simp; omega) (fun p hp => by
          rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
          simp only [one_mul]
          linarith [(hR_pos v (hsR_sub v hv)).1])
      simpa [List.getElem_map, hsR_0, hsR_end] using htel
    have hpieceT : ∑ k ∈ Finset.range pT.length, f (pB.length + pR.length + k) =
        Complex.arg (-Complex.I * (T.pos vTL - x)) - Complex.arg (-Complex.I * (T.pos vTR - x)) := by
      have hcongr : ∑ k ∈ Finset.range pT.length, f (pB.length + pR.length + k) =
          ∑ k : Fin ((sT.map T.pos).length - 1),
            Complex.arg (((sT.map T.pos)[k.val + 1]'(by have := k.isLt; simp at this ⊢; omega) - x) /
              ((sT.map T.pos)[k.val]'(by have := k.isLt; simp at this ⊢; omega) - x)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine fin_sum_congr_len (by simp [hpT_len]) _ _ fun k hk => ?_
        have hltW : pB.length + pR.length + k < W.length := by omega
        have he := hW_edge_T k hk
        dsimp only [f]
        rw [dif_pos hltW, List.getElem_map, List.getElem_map, he.1, he.2]
      rw [hcongr]
      have htel := walk_arg_telescope (neg_ne_zero.mpr Complex.I_ne_zero) (pts := sT.map T.pos) (x := x)
        (by simp; omega) (fun p hp => by
          rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
          simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
          linarith [(hT_pos v (hsT_sub v hv)).2.1])
      simpa [List.getElem_map, hsT_0, hsT_end] using htel
    have hpieceL : ∑ k ∈ Finset.range pL.length, f (pB.length + pR.length + pT.length + k) =
        Complex.arg (-(T.pos vBL - x)) - Complex.arg (-(T.pos vTL - x)) := by
      have hcongr : ∑ k ∈ Finset.range pL.length, f (pB.length + pR.length + pT.length + k) =
          ∑ k : Fin ((sL.map T.pos).length - 1),
            Complex.arg (((sL.map T.pos)[k.val + 1]'(by have := k.isLt; simp at this ⊢; omega) - x) /
              ((sL.map T.pos)[k.val]'(by have := k.isLt; simp at this ⊢; omega) - x)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine fin_sum_congr_len (by simp [hpL_len]) _ _ fun k hk => ?_
        have hltW : pB.length + pR.length + pT.length + k < W.length := by omega
        have he := hW_edge_L k hk
        dsimp only [f]
        rw [dif_pos hltW, List.getElem_map, List.getElem_map, he.1, he.2]
      rw [hcongr]
      have htel := walk_arg_telescope (neg_ne_zero.mpr one_ne_zero) (pts := sL.map T.pos) (x := x)
        (by simp; omega) (fun p hp => by
          rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
          simp only [neg_mul, one_mul, Complex.neg_re]
          linarith [(hL_pos v (hsL_sub v hv)).2.1])
      simpa [List.getElem_map, hsL_0, hsL_end] using htel
    rw [hpieceB, hpieceR, hpieceT, hpieceL]
    have h1 := arg_I_mul_sub_arg_of_Q4 hQ4.1 hQ4.2
    have h2 := arg_sub_arg_neg_I_mul_of_Q1 hQ1.1 hQ1.2
    have h3 := arg_neg_I_mul_sub_arg_neg_of_Q2 hQ2.1 hQ2.2
    have h4 := arg_neg_sub_arg_I_mul_of_Q3 hQ3.1 hQ3.2
    linarith
  -- Extract a simple cycle `cyc` with nonzero winding number around `x`!
  obtain ⟨cyc, hclen, hcnd, hcsub, hcadj, hcwind⟩ :=
    extract_simple_cycle_nonzero_winding T x W.length W rfl hW_pos hW_adj hW_avoid_x
      (by rw [hW_wind]; positivity)
  refine ⟨cyc, hclen, hcnd, hcadj, ?_, ?_⟩
  · intro v hv
    have ha := hW_annulus v (hcsub v hv)
    exact ⟨ha.1, by linarith, by linarith⟩
  · intro γ hγ_cont hγ0 hγ1
    by_contra hnone
    push Not at hnone
    -- Along the straight line from `x` to `γ 0`, every point lies in `openDisk x r`, hence avoids `cyc`!
    let seg0 : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * x + (t : ℂ) * γ 0
    have hseg0_avoid : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin (cyc.map T.pos).length,
        seg0 t ∉ closedSeg ((cyc.map T.pos)[i.val])
          ((cyc.map T.pos)[(i.val + 1) % (cyc.map T.pos).length]'(Nat.mod_lt _ (by simp; omega))) := by
      intro t ht i hmem
      simp only [List.getElem_map, List.length_map] at hmem
      have hi : i.val < cyc.length := by simpa using i.isLt
      have hgt := hW_seg_ge cyc[i.val] _ (hcsub _ (List.getElem_mem _)) (hcadj ⟨i.val, hi⟩) (seg0 t) hmem
      have hlt : ‖seg0 t - x‖ < r := by
        have hEq : seg0 t - x = (t : ℂ) * (γ 0 - x) := by simp only [seg0]; push_cast; ring
        rw [hEq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        have h0lt : ‖γ 0 - x‖ < r := hγ0
        nlinarith [norm_nonneg (γ 0 - x), ht.2]
      linarith
    have hwind_0 : windingSum (cyc.map T.pos) (γ 0) = windingSum (cyc.map T.pos) x := by
      have hc := windingSum_const_on_path (cyc.map T.pos) (by simp; omega)
        (γ := seg0) (by fun_prop) hseg0_avoid
      simpa [seg0] using hc.symm
    have hγ_avoid : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin (cyc.map T.pos).length,
        γ t ∉ closedSeg ((cyc.map T.pos)[i.val])
          ((cyc.map T.pos)[(i.val + 1) % (cyc.map T.pos).length]'(Nat.mod_lt _ (by simp; omega))) := by
      intro t ht i hmem
      simp only [List.getElem_map, List.length_map] at hmem
      exact hnone t ht ⟨i.val, by simpa using i.isLt⟩ hmem
    have hwind_1 : windingSum (cyc.map T.pos) (γ 0) = windingSum (cyc.map T.pos) (γ 1) :=
      windingSum_const_on_path (cyc.map T.pos) (by simp; omega) hγ_cont hγ_avoid
    have hwind_out : windingSum (cyc.map T.pos) (γ 1) = 0 := by
      apply windingSum_eq_zero_of_outside_disk (cyc.map T.pos) (by simp; omega) (x := x) (R := 2 * r)
      · intro p hp
        rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
        linarith [(hW_annulus v (hcsub v hv)).2.2]
      · exact not_lt.mp hγ1
    exact hcwind (by rw [← hwind_0, hwind_1, hwind_out])

/-! ### 5. Arbitrary-Angle Staircase Gluing & Theorem 2.13 (`AllScalesRSWStatement`) -/

/-- Helper: given a vertex walk `W` of color `c` in `rotatedRect φ x _ r` whose endpoints satisfy
`re_φ(W[0]) < -a/2` and `re_φ(W[last]) > a/2` and every vertex has `|im_φ| ≤ b/2`, extract a
subwalk witnessing `HasColorCrossing T c (rotatedRect φ x a b) (rectLeftSide ...) (rectRightSide ...)`. -/
private lemma walk_crossing_rect_of_endpoints (T : PeriodicTriangulation) (c : Bool)
    (φ : ℝ) (x : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {ω : T.V → Bool}
    {W : List T.V} (hW : 2 ≤ W.length) (hwalk : IsVertexWalk T.G W)
    (hcol : ∀ v ∈ W, ω v = c)
    (hstrip : ∀ v ∈ W, |(Complex.exp (-(φ * Complex.I)) * (T.pos v - x)).im| ≤ b / 2)
    (hstart : (Complex.exp (-(φ * Complex.I)) * (T.pos (W[0]'(by omega)) - x)).re < -(a / 2))
    (hend : a / 2 < (Complex.exp (-(φ * Complex.I)) * (T.pos (W[W.length - 1]'(by omega)) - x)).re) :
    HasColorCrossing T c (rotatedRect φ x a b)
      (rectLeftSide φ x a b) (rectRightSide φ x a b) ω := by
  set e : ℂ := Complex.exp (-(φ * Complex.I))
  let rx : ℕ → ℝ := fun k => if h : k < W.length then (e * (T.pos (W[k]'h) - x)).re else 0
  -- Find the FIRST index `i₁` with `a / 2 < rx i₁`!
  have hex1 : ∃ k : ℕ, k < W.length ∧ a / 2 < rx k :=
    ⟨W.length - 1, by omega, by simp only [rx, show W.length - 1 < W.length by omega, ↓reduceDIte]; exact hend⟩
  let i₁ : ℕ := Nat.find hex1
  have hi₁_spec := Nat.find_spec hex1
  have hi₁_lt : i₁ < W.length := hi₁_spec.1
  have hi₁_gt : a / 2 < rx i₁ := hi₁_spec.2
  have hi₁_min : ∀ k < i₁, rx k ≤ a / 2 := fun k hk => by
    by_contra hgt
    exact Nat.find_min hex1 hk ⟨by omega, not_le.mp hgt⟩
  have hi₁_pos : 0 < i₁ := by
    by_contra h0
    have heq : i₁ = 0 := by omega
    rw [heq] at hi₁_gt
    simp only [rx, show 0 < W.length by omega, ↓reduceDIte] at hi₁_gt
    linarith
  -- Find the LAST index `i₀ < i₁` with `rx i₀ < -(a / 2)`!
  let leftSet : Finset ℕ := (Finset.range i₁).filter (fun k => rx k < -(a / 2))
  have hleft_ne : leftSet.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₁_pos, ?_⟩⟩
    simp only [rx, show 0 < W.length by omega, ↓reduceDIte]; exact hstart
  let i₀ : ℕ := leftSet.max' hleft_ne
  have hi₀_mem := Finset.max'_mem leftSet hleft_ne
  have hi₀_lt1 : i₀ < i₁ := Finset.mem_range.mp (Finset.mem_filter.mp hi₀_mem).1
  have hi₀_ltL : rx i₀ < -(a / 2) := (Finset.mem_filter.mp hi₀_mem).2
  have hi₀_max : ∀ k, i₀ < k → k < i₁ → -(a / 2) ≤ rx k := by
    intro k hk0 hk1
    by_contra hlt
    have hmem : k ∈ leftSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, not_le.mp hlt⟩
    exact not_lt.mpr (Finset.le_max' leftSet k hmem) hk0
  -- Subwalk `l = (W.drop i₀).take (i₁ - i₀ + 1)`!
  let l : List T.V := (W.drop i₀).take (i₁ - i₀ + 1)
  have hllen : l.length = i₁ - i₀ + 1 := by simp [l]; omega
  have hl2 : 2 ≤ l.length := by omega
  have hlget : ∀ (k : ℕ) (hk : k < l.length), l[k] = W[i₀ + k]'(by omega) := by
    intro k hk; simp [l]
  have hinterp : ∀ (u v : T.V) (c₀ : ℝ),
      (e * (T.pos u - x)).re ≤ c₀ → c₀ ≤ (e * (T.pos v - x)).re →
      (e * (T.pos u - x)).re < (e * (T.pos v - x)).re →
      |(e * (T.pos u - x)).im| ≤ b / 2 → |(e * (T.pos v - x)).im| ≤ b / 2 →
      ∃ z ∈ closedSeg (T.pos u) (T.pos v),
        (e * (z - x)).re = c₀ ∧ |(e * (z - x)).im| ≤ b / 2 := by
    intro u v c₀ hle1 hle2 hlt huim hvil
    set x₁ := (e * (T.pos u - x)).re
    set x₂ := (e * (T.pos v - x)).re
    let t : ℝ := (c₀ - x₁) / (x₂ - x₁)
    have hden : 0 < x₂ - x₁ := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hden)
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    refine ⟨((1 - t : ℝ) : ℂ) * T.pos u + (t : ℂ) * T.pos v, ⟨t, ht0, ht1, rfl⟩, ?_, ?_⟩
    · have hw : e * ((((1 - t : ℝ) : ℂ) * T.pos u + (t : ℂ) * T.pos v) - x) =
          ((1 - t : ℝ) : ℂ) * (e * (T.pos u - x)) + (t : ℂ) * (e * (T.pos v - x)) := by push_cast; ring
      rw [hw]
      simp only [Complex.add_re, Complex.re_ofReal_mul]
      change (1 - t) * x₁ + t * x₂ = c₀
      simp only [t]; field_simp [ne_of_gt hden]; ring
    · have hw : e * ((((1 - t : ℝ) : ℂ) * T.pos u + (t : ℂ) * T.pos v) - x) =
          ((1 - t : ℝ) : ℂ) * (e * (T.pos u - x)) + (t : ℂ) * (e * (T.pos v - x)) := by push_cast; ring
      rw [hw]
      simp only [Complex.add_im, Complex.im_ofReal_mul]
      calc |(1 - t) * (e * (T.pos u - x)).im + t * (e * (T.pos v - x)).im|
          ≤ |(1 - t) * (e * (T.pos u - x)).im| + |t * (e * (T.pos v - x)).im| := abs_add_le _ _
        _ = (1 - t) * |(e * (T.pos u - x)).im| + t * |(e * (T.pos v - x)).im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
        _ ≤ (1 - t) * (b / 2) + t * (b / 2) := by nlinarith
        _ = b / 2 := by ring
  refine ⟨l, hl2, ?_, fun v hv => hcol v (List.mem_of_mem_drop (List.mem_of_mem_take hv)), ?_, ?_, ?_⟩
  · intro k hk
    rw [hlget k (by omega), hlget (k + 1) hk]
    have hstep := hwalk (i₀ + k) (by omega)
    simpa [Nat.add_assoc] using hstep
  · intro k h0 hk
    rw [hlget k (by omega)]
    have hk_hi : i₀ + k < i₁ := by omega
    have hlo := hi₀_max (i₀ + k) (by omega) hk_hi
    have hhi := hi₁_min (i₀ + k) hk_hi
    simp only [rx, show i₀ + k < W.length by omega, ↓reduceDIte] at hlo hhi
    exact ⟨abs_le.mpr ⟨hlo, hhi⟩, hstrip _ (List.getElem_mem _)⟩
  · rw [hlget 0 (by omega), hlget 1 (by omega)]
    have h0eq : W[i₀ + 0]'(by omega) = W[i₀]'(by omega) := by congr 1
    have h0_lt : (e * (T.pos (W[i₀ + 0]'(by omega)) - x)).re < -(a / 2) := by
      rw [h0eq]; simpa [rx, show i₀ < W.length by omega] using hi₀_ltL
    have h1_ge : -(a / 2) ≤ (e * (T.pos (W[i₀ + 1]'(by omega)) - x)).re := by
      by_cases heq : i₀ + 1 = i₁
      · have h1eq : W[i₀ + 1]'(by omega) = W[i₁]'hi₁_lt := by congr 1
        rw [h1eq]
        have := hi₁_gt
        simp only [rx, hi₁_lt, ↓reduceDIte] at this
        linarith
      · have := hi₀_max (i₀ + 1) (by omega) (by omega)
        simpa [rx, show i₀ + 1 < W.length by omega] using this
    exact hinterp _ _ (-(a / 2)) (le_of_lt h0_lt) h1_ge (by linarith)
      (hstrip _ (List.getElem_mem _)) (hstrip _ (List.getElem_mem _))
  · rw [hlget (l.length - 2) (by omega), hlget (l.length - 1) (by omega)]
    have hprev_eq : i₀ + (l.length - 2) = i₁ - 1 := by omega
    have hlast_eq : i₀ + (l.length - 1) = i₁ := by omega
    have hprev_le : (e * (T.pos (W[i₀ + (l.length - 2)]'(by omega)) - x)).re ≤ a / 2 := by
      have := hi₁_min (i₁ - 1) (by omega)
      simp only [rx, show i₁ - 1 < W.length by omega, ↓reduceDIte] at this
      simpa [hprev_eq] using this
    have hlast_gt : a / 2 < (e * (T.pos (W[i₀ + (l.length - 1)]'(by omega)) - x)).re := by
      have := hi₁_gt
      simp only [rx, hi₁_lt, ↓reduceDIte] at this
      simpa [hlast_eq] using this
    exact hinterp _ _ (a / 2) hprev_le (le_of_lt hlast_gt) (by linarith)
      (hstrip _ (List.getElem_mem _)) (hstrip _ (List.getElem_mem _))

/-- **Arbitrary-Angle Staircase Gluing**:
Given scales `m, n` with `100 * (T.dMax + T.dLambda) ≤ n ≤ m ≤ r / 100`, any orientation `θ`,
and any target rectangle `rotatedRect φ x (ρ * r) r` (`ρ > 0`), there exist `M ≤ ⌈(ρ r + 30 m) / n⌉ + 1`
lattice shifts `a : Fin (M + 1) → ℤ × ℤ` such that the intersection of the `2 * (M + 1)`
lattice-shifted `θ`-aligned crossings (`20 m × n` horizontal and `m × 20 n` vertical at each
lattice point `a k`) implies `horizBlackCross T φ x (ρ * r) r`! -/
theorem staircase_crossings_subset_horizBlackCross (T : PeriodicTriangulation)
    {ρ φ θ r m n : ℝ} (hρ : 0 < ρ)
    (hn : 100 * (T.dMax + T.dLambda) ≤ n) (hnm : n ≤ m) (hmr : m ≤ r / 100) (x : ℂ) :
    let M : ℕ := Nat.ceil ((ρ * r + 30 * m) / n) + 1
    ∃ a : Fin (M + 1) → ℤ × ℤ,
      ((⋂ k : Fin (M + 1),
          horizBlackCross T θ ((a k).1 * T.v₁ + (a k).2 * T.v₂) (20 * m) n) ∩
       (⋂ k : Fin (M + 1),
          vertBlackCross T θ ((a k).1 * T.v₁ + (a k).2 * T.v₂) m (20 * n))) ⊆
      horizBlackCross T φ x (ρ * r) r := by
  intro M
  have hd_pos : 0 < T.dMax := T.dMax_pos
  have hdL_nn : 0 ≤ T.dLambda := by unfold PeriodicTriangulation.dLambda; positivity
  have hn_pos : 0 < n := by linarith
  have hm_pos : 0 < m := by linarith
  have hr_pos : 0 < r := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  -- Target centerline endpoints in `ℂ`:
  let uφ : ℂ := Complex.exp (φ * Complex.I)
  have huφ_norm : ‖uφ‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  let Lhalf : ℝ := ρ * r / 2 + 15 * m
  let p_target : Fin (M + 1) → ℂ := fun k =>
    x + (((-Lhalf + ((k.val : ℝ) / (M : ℝ)) * (2 * Lhalf) : ℝ) : ℂ) * uφ)
  have hex_a : ∀ k : Fin (M + 1),
      ∃ a : ℤ × ℤ, ‖(a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂ - p_target k‖ ≤ T.dLambda :=
    fun k => exists_lattice_approx T (p_target k)
  choose a ha using hex_a
  refine ⟨a, ?_⟩
  intro ω ⟨hH_all, hV_all⟩
  simp only [Set.mem_iInter] at hH_all hV_all
  let q : Fin (M + 1) → ℂ := fun k => (a k).1 * T.v₁ + (a k).2 * T.v₂
  -- Step length bound: `‖p_target (k+1) - p_target k‖ ≤ n`!
  have hstep_le : 2 * Lhalf / (M : ℝ) ≤ n := by
    have hceil : (ρ * r + 30 * m) / n ≤ (M : ℝ) := by
      have := Nat.le_ceil ((ρ * r + 30 * m) / n)
      simp only [M]; push_cast; linarith
    have h2L : 2 * Lhalf = ρ * r + 30 * m := by simp only [Lhalf]; ring
    rw [h2L, div_le_iff₀ hM_pos]
    have := (div_le_iff₀ hn_pos).mp hceil
    linarith
  have hq_step : ∀ (k : ℕ) (hk : k + 1 < M + 1),
      ‖q ⟨k + 1, hk⟩ - q ⟨k, by omega⟩‖ ≤ 1.02 * n := by
    intro k hk
    have hp_diff : p_target ⟨k + 1, hk⟩ - p_target ⟨k, by omega⟩ =
        (((2 * Lhalf / (M : ℝ)) : ℝ) : ℂ) * uφ := by
      simp only [p_target]; push_cast; field_simp [ne_of_gt hM_pos]; ring
    have hp_norm : ‖p_target ⟨k + 1, hk⟩ - p_target ⟨k, by omega⟩‖ ≤ n := by
      rw [hp_diff, norm_mul, huφ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
      exact hstep_le
    have htri : q ⟨k + 1, hk⟩ - q ⟨k, by omega⟩ =
        (q ⟨k + 1, hk⟩ - p_target ⟨k + 1, hk⟩) +
        (p_target ⟨k + 1, hk⟩ - p_target ⟨k, by omega⟩) -
        (q ⟨k, by omega⟩ - p_target ⟨k, by omega⟩) := by ring
    rw [htri]
    have h1 := ha ⟨k + 1, hk⟩
    have h2 := ha ⟨k, by omega⟩
    have hle1 := norm_sub_le
      ((q ⟨k + 1, hk⟩ - p_target ⟨k + 1, hk⟩) + (p_target ⟨k + 1, hk⟩ - p_target ⟨k, by omega⟩))
      (q ⟨k, by omega⟩ - p_target ⟨k, by omega⟩)
    have hle2 := norm_add_le
      (q ⟨k + 1, hk⟩ - p_target ⟨k + 1, hk⟩)
      (p_target ⟨k + 1, hk⟩ - p_target ⟨k, by omega⟩)
    linarith
  -- Extract witness walks `lH k` and `lV k` for every `k : Fin (M + 1)`!
  have hH_wit : ∀ k : Fin (M + 1),
      ∃ (l : List T.V) (hl : 2 ≤ l.length), IsVertexWalk T.G l ∧ (∀ v ∈ l, ω v = true) ∧
        (∀ (i : ℕ) (h0 : 0 < i) (hi : i + 1 < l.length),
          T.pos l[i] ∈ rotatedRect θ (q k) (20 * m) n) ∧
        (∃ z ∈ closedSeg (T.pos (l[0]'(by omega))) (T.pos (l[1]'(by omega))),
          z ∈ rectLeftSide θ (q k) (20 * m) n) ∧
        (∃ z ∈ closedSeg (T.pos (l[l.length - 2]'(by omega))) (T.pos (l[l.length - 1]'(by omega))),
          z ∈ rectRightSide θ (q k) (20 * m) n) := fun k => by
    rcases hH_all k with ⟨l, hl, hw, hc, hi, hs1, hs2⟩
    exact ⟨l, hl, hw, hc, hi, hs1, hs2⟩
  have hV_wit : ∀ k : Fin (M + 1),
      ∃ (l : List T.V) (hl : 2 ≤ l.length), IsVertexWalk T.G l ∧ (∀ v ∈ l, ω v = true) ∧
        (∀ (i : ℕ) (h0 : 0 < i) (hi : i + 1 < l.length),
          T.pos l[i] ∈ rotatedRect θ (q k) m (20 * n)) ∧
        (∃ z ∈ closedSeg (T.pos (l[0]'(by omega))) (T.pos (l[1]'(by omega))),
          z ∈ rectBottomSide θ (q k) m (20 * n)) ∧
        (∃ z ∈ closedSeg (T.pos (l[l.length - 2]'(by omega))) (T.pos (l[l.length - 1]'(by omega))),
          z ∈ rectTopSide θ (q k) m (20 * n)) := fun k => by
    rcases hV_all k with ⟨l, hl, hw, hc, hi, hs1, hs2⟩
    exact ⟨l, hl, hw, hc, hi, hs1, hs2⟩
  choose lH hlH hwH hcH hiH hsHL hsHR using hH_wit
  choose lV hlV hwV hcV hiV hsVB hsVT using hV_wit
  -- Every vertex of `lH k` or `lV k` lies within `13 m` of `p_target k`!
  have hvert_near : ∀ (k : Fin (M + 1)) (v : T.V), (v ∈ lH k ∨ v ∈ lV k) →
      ‖T.pos v - p_target k‖ ≤ 13 * m := by
    have hdist_rect : ∀ (a₁ b₁ : ℝ) (S₁ S₂ : Set ℂ) (k : Fin (M + 1)) (l : List T.V),
        S₁ ⊆ rotatedRect θ (q k) a₁ b₁ → S₂ ⊆ rotatedRect θ (q k) a₁ b₁ →
        (hl : 2 ≤ l.length) → IsVertexWalk T.G l →
        (∀ (i : ℕ) (h0 : 0 < i) (hi : i + 1 < l.length), T.pos l[i] ∈ rotatedRect θ (q k) a₁ b₁) →
        (∃ z ∈ closedSeg (T.pos (l[0]'(by omega))) (T.pos (l[1]'(by omega))), z ∈ S₁) →
        (∃ z ∈ closedSeg (T.pos (l[l.length - 2]'(by omega))) (T.pos (l[l.length - 1]'(by omega))), z ∈ S₂) →
        ∀ v ∈ l, ‖T.pos v - q k‖ ≤ a₁ / 2 + b₁ / 2 + T.dMax := by
      intro a₁ b₁ S₁ S₂ k l hS₁ hS₂ hl hw hi hz₁ hz₂ v hv
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
      by_cases h0 : idx = 0
      · subst h0
        rcases hz₁ with ⟨z, ⟨t, ht0, ht1, rfl⟩, hzS₁⟩
        have hzR := rotatedRect_norm_le (hS₁ hzS₁)
        have hed := T.edge_dist_le_dMax (hw 0 (by omega))
        have hsub : T.pos l[0] - (((1 - t : ℝ) : ℂ) * T.pos l[0] + (t : ℂ) * T.pos l[1]) =
            (t : ℂ) * (T.pos l[0] - T.pos l[1]) := by push_cast; ring
        have hnd : ‖T.pos l[0] - (((1 - t : ℝ) : ℂ) * T.pos l[0] + (t : ℂ) * T.pos l[1])‖ ≤ T.dMax := by
          rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]; nlinarith
        have htri := norm_add_le
          (T.pos l[0] - (((1 - t : ℝ) : ℂ) * T.pos l[0] + (t : ℂ) * T.pos l[1]))
          ((((1 - t : ℝ) : ℂ) * T.pos l[0] + (t : ℂ) * T.pos l[1]) - q k)
        simp only [sub_add_sub_cancel] at htri; linarith
      · by_cases hkl : idx + 1 < l.length
        · linarith [rotatedRect_norm_le (hi idx (by omega) hkl), T.dMax_nonneg]
        · have hkeq : idx = l.length - 1 := by omega
          rcases hz₂ with ⟨z, ⟨t, ht0, ht1, rfl⟩, hzS₂⟩
          have hzR := rotatedRect_norm_le (hS₂ hzS₂)
          have hwalk_last : T.G.Adj (l[l.length - 2]'(by omega)) (l[l.length - 1]'(by omega)) := by
            have hidx2 : l.length - 2 + 1 = l.length - 1 := by omega
            simpa [hidx2] using hw (l.length - 2) (by omega)
          have hed := T.edge_dist_le_dMax hwalk_last.symm
          have hsub : T.pos (l[l.length - 1]'(by omega)) -
              (((1 - t : ℝ) : ℂ) * T.pos (l[l.length - 2]'(by omega)) +
                (t : ℂ) * T.pos (l[l.length - 1]'(by omega))) =
              ((1 - t : ℝ) : ℂ) * (T.pos (l[l.length - 1]'(by omega)) -
                T.pos (l[l.length - 2]'(by omega))) := by push_cast; ring
          have hnd : ‖T.pos (l[l.length - 1]'(by omega)) -
              (((1 - t : ℝ) : ℂ) * T.pos (l[l.length - 2]'(by omega)) +
                (t : ℂ) * T.pos (l[l.length - 1]'(by omega)))‖ ≤ T.dMax := by
            rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
            nlinarith
          have htri := norm_add_le
            (T.pos (l[l.length - 1]'(by omega)) -
              (((1 - t : ℝ) : ℂ) * T.pos (l[l.length - 2]'(by omega)) +
                (t : ℂ) * T.pos (l[l.length - 1]'(by omega))))
            ((((1 - t : ℝ) : ℂ) * T.pos (l[l.length - 2]'(by omega)) +
                (t : ℂ) * T.pos (l[l.length - 1]'(by omega))) - q k)
          simp only [sub_add_sub_cancel] at htri
          have hpos_eq : T.pos l[idx] = T.pos (l[l.length - 1]'(by omega)) :=
            congrArg T.pos (list_getElem_eq hidx (by omega) hkeq)
          rw [hpos_eq]; linarith
    intro k v hv
    have hq_near : ‖T.pos v - q k‖ ≤ 10.5 * m + T.dMax := by
      rcases hv with h | h
      · have := hdist_rect (20 * m) n (rectLeftSide θ (q k) (20 * m) n) (rectRightSide θ (q k) (20 * m) n) k (lH k)
          (fun _ hz => ⟨by rw [hz.1, abs_neg, abs_of_nonneg (by linarith [hm_pos])], hz.2⟩)
          (fun _ hz => ⟨by rw [hz.1, abs_of_nonneg (by linarith [hm_pos])], hz.2⟩)
          (hlH k) (hwH k) (hiH k) (hsHL k) (hsHR k) v h
        linarith
      · have := hdist_rect m (20 * n) (rectBottomSide θ (q k) m (20 * n)) (rectTopSide θ (q k) m (20 * n)) k (lV k)
          (fun _ hz => ⟨hz.1, by rw [hz.2, abs_neg, abs_of_nonneg (by linarith [hn_pos])]⟩)
          (fun _ hz => ⟨hz.1, by rw [hz.2, abs_of_nonneg (by linarith [hn_pos])]⟩)
          (hlV k) (hwV k) (hiV k) (hsVB k) (hsVT k) v h
        linarith
    have htri := norm_add_le (T.pos v - q k) (q k - p_target k)
    simp only [sub_add_sub_cancel] at htri
    linarith [ha k]
  -- Every vertex in any `lH k` or `lV k` satisfies `|im_φ(pos v - x)| ≤ r / 2`!
  have hstrip_all : ∀ (k : Fin (M + 1)) (v : T.V), (v ∈ lH k ∨ v ∈ lV k) →
      |(Complex.exp (-(φ * Complex.I)) * (T.pos v - x)).im| ≤ r / 2 := by
    intro k v hv
    have hnear := hvert_near k v hv
    set eφ := Complex.exp (-(φ * Complex.I))
    have heφ_norm : ‖eφ‖ = 1 := by
      have : -(φ * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [show eφ = Complex.exp (-(φ * Complex.I)) from rfl, this, Complex.norm_exp_ofReal_mul_I]
    have hpt_im : (eφ * (p_target k - x)).im = 0 := by
      have hmul : eφ * uφ = 1 := by
        simp only [eφ, uφ, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      have hEq : eφ * (p_target k - x) =
          ((-Lhalf + ((k.val : ℝ) / (M : ℝ)) * (2 * Lhalf) : ℝ) : ℂ) := by
        simp only [p_target, add_sub_cancel_left]
        calc eφ * (((-Lhalf + ((k.val : ℝ) / (M : ℝ)) * (2 * Lhalf) : ℝ) : ℂ) * uφ)
            = ((-Lhalf + ((k.val : ℝ) / (M : ℝ)) * (2 * Lhalf) : ℝ) : ℂ) * (eφ * uφ) := by ring
          _ = _ := by rw [hmul, mul_one]
      rw [hEq, Complex.ofReal_im]
    have hEq : (eφ * (T.pos v - x)).im = (eφ * (T.pos v - p_target k)).im := by
      have h1 : eφ * (T.pos v - x) = eφ * (T.pos v - p_target k) + eφ * (p_target k - x) := by ring
      rw [h1, Complex.add_im, hpt_im, add_zero]
    rw [hEq]
    calc |(eφ * (T.pos v - p_target k)).im|
        ≤ ‖eφ * (T.pos v - p_target k)‖ := Complex.abs_im_le_norm _
      _ = ‖T.pos v - p_target k‖ := by rw [norm_mul, heφ_norm, one_mul]
      _ ≤ 13 * m := hnear
      _ ≤ r / 2 := by linarith
  -- Connect step `k` to step `k + 1` by induction on `k ≤ M`:
  -- there exists a black vertex walk inside `⋃_{j ≤ k} (lH j ∪ lV j)` from `(lH 0)[0]` to some vertex of `lH k`!
  have hchain : ∀ (k : ℕ) (hk : k < M + 1),
      ∃ (W : List T.V) (hW : 1 ≤ W.length), IsVertexWalk T.G W ∧
        (∀ v ∈ W, ω v = true ∧ |(Complex.exp (-(φ * Complex.I)) * (T.pos v - x)).im| ≤ r / 2) ∧
        W[0]'(by omega) = (lH ⟨0, by omega⟩)[0]'(by have := hlH ⟨0, by omega⟩; omega) ∧
        W[W.length - 1]'(by omega) ∈ lH ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨[(lH ⟨0, hk⟩)[0]'(by have := hlH ⟨0, hk⟩; omega)], by simp,
        fun i hi => by simp at hi,
        fun v hv => by
          simp only [List.mem_singleton] at hv; subst hv
          exact ⟨hcH _ _ (List.getElem_mem _), hstrip_all _ _ (Or.inl (List.getElem_mem _))⟩,
        by simp, by simp [List.getElem_mem]⟩
    | succ k ih =>
      intro hk
      obtain ⟨W, hW_len, hW_walk, hW_prop, hW_0, hW_end⟩ := ih (by omega)
      -- `lH k` intersects `lV (k+1)` AND `lH (k+1)` intersects `lV (k+1)`!
      set eθ := Complex.exp (-(θ * Complex.I))
      have heθ_norm : ‖eθ‖ = 1 := by
        have : -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [show eθ = Complex.exp (-(θ * Complex.I)) from rfl, this, Complex.norm_exp_ofReal_mul_I]
      let k0 : Fin (M + 1) := ⟨k, by omega⟩
      let k1 : Fin (M + 1) := ⟨k + 1, hk⟩
      have hdiff_re : |(eθ * q k1).re - (eθ * q k0).re| ≤ 1.02 * n := by
        have hEq : (eθ * q k1).re - (eθ * q k0).re = (eθ * (q k1 - q k0)).re := by rw [mul_sub, Complex.sub_re]
        rw [hEq]
        exact le_trans (Complex.abs_re_le_norm _)
          (by rw [norm_mul, heθ_norm, one_mul]; exact hq_step k hk)
      have hdiff_im : |(eθ * q k1).im - (eθ * q k0).im| ≤ 1.02 * n := by
        have hEq : (eθ * q k1).im - (eθ * q k0).im = (eθ * (q k1 - q k0)).im := by rw [mul_sub, Complex.sub_im]
        rw [hEq]
        exact le_trans (Complex.abs_im_le_norm _)
          (by rw [norm_mul, heθ_norm, one_mul]; exact hq_step k hk)
      have hre_bd := abs_le.mp hdiff_re
      have him_bd := abs_le.mp hdiff_im
      dsimp only [eθ] at hre_bd him_bd
      obtain ⟨v1, hv1_H, hv1_V⟩ := overlapping_rect_crossings_share_vertex T θ
        (x₁ := q k0) (x₂ := q k1)
        (c₁ := true) (c₂ := true) (ω₁ := ω) (ω₂ := ω)
        (by positivity) (by positivity) (by positivity) (by positivity)
        (by linarith [hre_bd.1, hre_bd.2]) (by linarith [hre_bd.1, hre_bd.2])
        (by linarith [him_bd.1, him_bd.2]) (by linarith [him_bd.1, him_bd.2])
        (hlH k0) (hwH k0) (hiH k0) (hsHL k0) (hsHR k0)
        (hlV k1) (hwV k1) (hiV k1) (hsVB k1) (hsVT k1)
      obtain ⟨v2, hv2_H, hv2_V⟩ := overlapping_rect_crossings_share_vertex T θ
        (x₁ := q k1) (x₂ := q k1)
        (c₁ := true) (c₂ := true) (ω₁ := ω) (ω₂ := ω)
        (by positivity) (by positivity) (by positivity) (by positivity)
        (by linarith) (by linarith) (by linarith) (by linarith)
        (hlH k1) (hwH k1) (hiH k1) (hsHL k1) (hsHR k1)
        (hlV k1) (hwV k1) (hiV k1) (hsVB k1) (hsVT k1)
      obtain ⟨s1, hs1_len, hs1_w, hs1_sub, hs1_0, hs1_end⟩ := subwalk_between (hwH ⟨k, by omega⟩) hW_end hv1_H
      obtain ⟨s2, hs2_len, hs2_w, hs2_sub, hs2_0, hs2_end⟩ := subwalk_between (hwV ⟨k + 1, hk⟩) hv1_V hv2_V
      -- Concatenate `W ++ s1.tail ++ s2.tail`!
      have hconcat : ∀ (A B : List T.V) (hA : 1 ≤ A.length) (hB : 1 ≤ B.length),
          IsVertexWalk T.G A → IsVertexWalk T.G B →
          A[A.length - 1]'(by omega) = B[0]'(by omega) →
          ∃ (C : List T.V) (hC : 1 ≤ C.length), IsVertexWalk T.G C ∧
            (∀ v ∈ C, v ∈ A ∨ v ∈ B) ∧
            C[0]'(by omega) = A[0]'(by omega) ∧
            C[C.length - 1]'(by omega) = B[B.length - 1]'(by omega) := by
        intro A B hA hB hwA hwB hjoin
        let C := A ++ B.tail
        have hClen : C.length = A.length + (B.length - 1) := by simp [C]
        refine ⟨C, by omega, ?_, fun v hv => by
            rcases List.mem_append.mp hv with h | h
            · exact Or.inl h
            · exact Or.inr (List.mem_of_mem_tail h), ?_, ?_⟩
        · intro idx hidx
          by_cases h1 : idx + 1 < A.length
          · simp only [C]
            rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
            exact hwA idx h1
          · by_cases h2 : idx < A.length
            · simp only [C]
              rw [List.getElem_append_left h2, List.getElem_append_right (by omega),
                  List.getElem_tail]
              have hA_eq : A[idx]'h2 = B[0]'(by omega) := by
                rw [← hjoin]; congr 1; omega
              have hB_eq : B[idx + 1 - A.length + 1]'(by omega) = B[1]'(by omega) := by
                congr 1; omega
              rw [hA_eq, hB_eq]
              exact hwB 0 (by omega)
            · simp only [C]
              rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                  List.getElem_tail, List.getElem_tail]
              have hstep := hwB (idx - A.length + 1) (by omega)
              have hB_eq : B[idx + 1 - A.length + 1]'(by omega) =
                  B[idx - A.length + 1 + 1]'(by omega) := by congr 1; omega
              rw [hB_eq]; exact hstep
        · simp only [C]; rw [List.getElem_append_left (by omega)]
        · by_cases hB1 : B.length = 1
          · have htail : B.tail = [] := List.eq_nil_of_length_eq_zero (by simp [hB1])
            have hC_eq : C = A := by simp [C, htail]
            have hC_last : C[C.length - 1]'(by omega) = A[A.length - 1]'(by omega) := by
              simp [hC_eq]
            rw [hC_last, hjoin]; congr 1; omega
          · simp only [C]
            rw [List.getElem_append_right (by simp only [List.length_append, List.length_tail]; omega),
                List.getElem_tail]
            congr 1; simp only [List.length_append, List.length_tail]; omega
      obtain ⟨W1, hW1_len, hW1_w, hW1_sub, hW1_0, hW1_end⟩ := hconcat W s1 hW_len hs1_len hW_walk hs1_w hs1_0.symm
      obtain ⟨W2, hW2_len, hW2_w, hW2_sub, hW2_0, hW2_end⟩ := hconcat W1 s2 hW1_len hs2_len hW1_w hs2_w (by rw [hW1_end, hs1_end, hs2_0])
      refine ⟨W2, hW2_len, hW2_w, ?_, by rw [hW2_0, hW1_0, hW_0], by rw [hW2_end, hs2_end]; exact hv2_H⟩
      intro v hv
      rcases hW2_sub v hv with h | h
      · rcases hW1_sub v h with h' | h'
        · exact hW_prop v h'
        · exact ⟨hcH _ v (hs1_sub v h'), hstrip_all _ v (Or.inl (hs1_sub v h'))⟩
      · exact ⟨hcV _ v (hs2_sub v h), hstrip_all _ v (Or.inr (hs2_sub v h))⟩
  obtain ⟨W, hW_len, hW_walk, hW_prop, hW_0, hW_end⟩ := hchain M (Nat.lt_succ_self M)
  -- Check start (`re_φ < -ρ r / 2`) and end (`re_φ > ρ r / 2`)!
  set eφ := Complex.exp (-(φ * Complex.I))
  have heφ_norm : ‖eφ‖ = 1 := by
    have : -(φ * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [show eφ = Complex.exp (-(φ * Complex.I)) from rfl, this, Complex.norm_exp_ofReal_mul_I]
  have hmul1 : eφ * uφ = 1 := by
    simp only [eφ, uφ, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hstart_lt : (eφ * (T.pos (W[0]'(by omega)) - x)).re < -(ρ * r / 2) := by
    have hnear := hvert_near ⟨0, by omega⟩ (W[0]'(by omega)) (Or.inl (by rw [hW_0]; exact List.getElem_mem _))
    have hpt0 : eφ * (p_target ⟨0, by omega⟩ - x) = ((-Lhalf : ℝ) : ℂ) := by
      simp only [p_target, Nat.cast_zero, zero_div, zero_mul, add_zero, add_sub_cancel_left]
      calc eφ * (((-Lhalf : ℝ) : ℂ) * uφ) = ((-Lhalf : ℝ) : ℂ) * (eφ * uφ) := by ring
        _ = _ := by rw [hmul1, mul_one]
    have hEq : (eφ * (T.pos (W[0]'(by omega)) - x)).re =
        (eφ * (T.pos (W[0]'(by omega)) - p_target ⟨0, by omega⟩)).re - Lhalf := by
      have h1 : eφ * (T.pos (W[0]'(by omega)) - x) =
          eφ * (T.pos (W[0]'(by omega)) - p_target ⟨0, by omega⟩) + eφ * (p_target ⟨0, by omega⟩ - x) := by ring
      rw [h1, Complex.add_re, hpt0, Complex.ofReal_re]; ring
    have hre_le : |(eφ * (T.pos (W[0]'(by omega)) - p_target ⟨0, by omega⟩)).re| ≤ 13 * m :=
      le_trans (Complex.abs_re_le_norm _) (by rw [norm_mul, heφ_norm, one_mul]; exact hnear)
    have h1 := (abs_le.mp hre_le).2
    simp only [Lhalf] at hEq
    linarith
  have hend_gt : ρ * r / 2 < (eφ * (T.pos (W[W.length - 1]'(by omega)) - x)).re := by
    have hnear := hvert_near ⟨M, Nat.lt_succ_self M⟩ (W[W.length - 1]'(by omega)) (Or.inl hW_end)
    have hptM : eφ * (p_target ⟨M, Nat.lt_succ_self M⟩ - x) = ((Lhalf : ℝ) : ℂ) := by
      simp only [p_target, div_self (ne_of_gt hM_pos), one_mul, add_sub_cancel_left]
      calc eφ * (((-Lhalf + 2 * Lhalf : ℝ) : ℂ) * uφ)
          = ((Lhalf : ℝ) : ℂ) * (eφ * uφ) := by push_cast; ring
        _ = _ := by rw [hmul1, mul_one]
    have hEq : (eφ * (T.pos (W[W.length - 1]'(by omega)) - x)).re =
        (eφ * (T.pos (W[W.length - 1]'(by omega)) - p_target ⟨M, Nat.lt_succ_self M⟩)).re + Lhalf := by
      have h1 : eφ * (T.pos (W[W.length - 1]'(by omega)) - x) =
          eφ * (T.pos (W[W.length - 1]'(by omega)) - p_target ⟨M, Nat.lt_succ_self M⟩) +
            eφ * (p_target ⟨M, Nat.lt_succ_self M⟩ - x) := by ring
      rw [h1, Complex.add_re, hptM, Complex.ofReal_re]
    have hre_le : |(eφ * (T.pos (W[W.length - 1]'(by omega)) - p_target ⟨M, Nat.lt_succ_self M⟩)).re| ≤ 13 * m :=
      le_trans (Complex.abs_re_le_norm _) (by rw [norm_mul, heφ_norm, one_mul]; exact hnear)
    have h1 := (abs_le.mp hre_le).1
    simp only [Lhalf] at hEq
    linarith
  have hW_2 : 2 ≤ W.length := by
    by_contra hlt
    have h1 : W.length = 1 := by omega
    have heq : W[W.length - 1]'(by omega) = W[0]'(by omega) := by congr 1; omega
    rw [heq] at hend_gt
    linarith [mul_pos hρ hr_pos]
  exact walk_crossing_rect_of_endpoints T true φ x (by positivity) (by positivity)
    hW_2 hW_walk (fun v hv => (hW_prop v hv).1) (fun v hv => (hW_prop v hv).2) hstart_lt hend_gt

/-- **Theorem 2.13 (`AllScalesRSWStatement`) from Lemma 2.12 (Bounded Aspect Ratio)**!
Once we know that `BollobasRiordanLR T` yields large rectangles with bounded aspect ratio
`1 / C₀ ≤ m / n ≤ C₀` (Lemma 2.12), `PlanarCrossings` closes `AllScalesRSWStatement T`
completely (all 8 horizontal/vertical/black/white bounds AND the annulus-circuit lower bound)! -/
theorem all_scales_rsw_with_base (T : PeriodicTriangulation)
    (hBAR : ∃ (c C₀ A₀ : ℝ), 0 < c ∧ c ≤ 1 ∧ 1 ≤ C₀ ∧ 0 < A₀ ∧
      ∀ A : ℝ, A₀ ≤ A →
        ∃ m n θ : ℝ,
          100 * (T.dMax + T.dLambda) ≤ n ∧ n ≤ m ∧ m / n ≤ C₀ ∧ m * n = A ∧
          0 ≤ θ ∧ θ < Real.pi ∧
          c ≤ hProb T PeriodicTriangulation.halfParam θ (20 * m) n ∧
          c ≤ vProb T PeriodicTriangulation.halfParam θ m (20 * n)) :
    ∃ (cRSW r₀ : ℝ → ℝ) (c_circ : ℝ),
      (∃ s : ℝ, 10 * (T.dMax + T.dLambda) ≤ s ∧ ∀ ρ, r₀ ρ = max s (s / ρ)) ∧
      (∀ ρ : ℝ, 0 < ρ → 0 < cRSW ρ ∧ cRSW ρ ≤ 1 / 2) ∧
      (∀ ρ : ℝ, 0 < ρ → 10 * (T.dMax + T.dLambda) ≤ r₀ ρ) ∧
      (∀ (ρ θ r : ℝ) (x : ℂ), 0 < ρ → r₀ ρ ≤ r →
        cRSW ρ ≤ (T.critMeasure).real (horizBlackCross T θ x (ρ * r) r) ∧
        (T.critMeasure).real (horizBlackCross T θ x (ρ * r) r) ≤ 1 - cRSW (1 / ρ) ∧
        cRSW ρ ≤ (T.critMeasure).real (horizWhiteCross T θ x (ρ * r) r) ∧
        (T.critMeasure).real (horizWhiteCross T θ x (ρ * r) r) ≤ 1 - cRSW (1 / ρ) ∧
        cRSW ρ ≤ (T.critMeasure).real (vertBlackCross T θ x r (ρ * r)) ∧
        (T.critMeasure).real (vertBlackCross T θ x r (ρ * r)) ≤ 1 - cRSW (1 / ρ) ∧
        cRSW ρ ≤ (T.critMeasure).real (vertWhiteCross T θ x r (ρ * r)) ∧
        (T.critMeasure).real (vertWhiteCross T θ x r (ρ * r)) ≤ 1 - cRSW (1 / ρ)) ∧
      0 < c_circ ∧ c_circ < 1 ∧
      ∀ (b : Bool) (x : ℂ) (r : ℝ), 3 * r₀ 7 ≤ r →
        c_circ ≤ (T.critMeasure).real (AnnulusCircuitEvent T b x r (2 * r)) := by
  rcases hBAR with ⟨c, C₀, A₀, hc0, hc1, hC₀, hA₀, hA⟩
  have hd_pos : 0 < T.dMax := T.dMax_pos
  have hdL_nn : 0 ≤ T.dLambda := by unfold PeriodicTriangulation.dLambda; positivity
  let L : ℝ := 100 * (T.dMax + T.dLambda)
  have hL_pos : 0 < L := by simp only [L]; linarith
  -- Uniform base scale `rBase` large enough for eq. (2.10) AND `100 * dMax ≤ 0.27 * rBase`!
  let rBase : ℝ := max (100 * Real.sqrt (C₀ * max A₀ (L ^ 2 * C₀))) (1000 * (T.dMax + T.dLambda))
  have hrBase_ge : 10 * (T.dMax + T.dLambda) ≤ rBase :=
    le_trans (by linarith) (le_max_right _ _)
  -- Step count bound `K(ρ) = ⌈100 * ρ * C₀^(3/2) + 30 * C₀⌉ + 2`!
  let K : ℝ → ℕ := fun ρ => Nat.ceil (100 * ρ * C₀ ^ (3 / 2 : ℝ) + 30 * C₀) + 2
  let cRSW : ℝ → ℝ := fun ρ => min (c ^ (2 * K ρ)) (1 / 2)
  let r₀ : ℝ → ℝ := fun ρ => max (2 * rBase) (2 * rBase / ρ)
  -- First prove the lower bound `cRSW ρ ≤ ℙ(horizBlackCross T φ x (ρ * r) r)` for all `ρ > 0, r ≥ rBase`!
  have hlower_HB : ∀ (ρ φ r : ℝ) (x : ℂ), 0 < ρ → rBase ≤ r →
      cRSW ρ ≤ (T.critMeasure).real (horizBlackCross T φ x (ρ * r) r) := by
    intro ρ φ r x hρ hr
    have hr_win : 100 * Real.sqrt (C₀ * max A₀ (L ^ 2 * C₀)) ≤ r :=
      le_trans (le_max_left _ _) hr
    let A : ℝ := r ^ 2 / (10000 * C₀)
    have hC₀_pos : 0 < C₀ := by linarith
    have hA_ge : A₀ ≤ A := by
      have hsq : 10000 * (C₀ * max A₀ (L ^ 2 * C₀)) ≤ r ^ 2 := by
        have h1 : (100 * Real.sqrt (C₀ * max A₀ (L ^ 2 * C₀))) ^ 2 ≤ r ^ 2 := by
          nlinarith [Real.sqrt_nonneg (C₀ * max A₀ (L ^ 2 * C₀))]
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h1; linarith
      rw [show A = r ^ 2 / (10000 * C₀) from rfl, le_div_iff₀ (by positivity)]
      nlinarith [le_max_left A₀ (L ^ 2 * C₀)]
    obtain ⟨m, n, θ, hnL, hnm, haspect, hprod, _, _, hH_prob, hV_prob⟩ := hA A hA_ge
    have hn_pos : 0 < n := by linarith
    obtain ⟨_, hn_ge, hm_le, _⟩ := rsw_scale_window hC₀ hA₀ hL_pos hr_win hnm hn_pos hprod haspect
    obtain ⟨a, hsub⟩ := staircase_crossings_subset_horizBlackCross T hρ hnL hnm hm_le x
    let M : ℕ := Nat.ceil ((ρ * r + 30 * m) / n) + 1
    have hM_le_K : M + 1 ≤ K ρ := by
      have hratio : (ρ * r + 30 * m) / n ≤ 100 * ρ * C₀ ^ (3 / 2 : ℝ) + 30 * C₀ := by
        have h1 : r / n ≤ 100 * C₀ ^ (3 / 2 : ℝ) := by
          rw [div_le_iff₀ hn_pos]
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 100 * C₀ ^ (3 / 2 : ℝ))).mp hn_ge
          linarith
        have h2 : (ρ * r + 30 * m) / n = ρ * (r / n) + 30 * (m / n) := by ring
        rw [h2]; nlinarith
      have hceil : Nat.ceil ((ρ * r + 30 * m) / n) ≤ Nat.ceil (100 * ρ * C₀ ^ (3 / 2 : ℝ) + 30 * C₀) :=
        Nat.ceil_mono hratio
      simp only [M, K]; omega
    -- Assemble all `2 * (M + 1)` events into a single `Fin (2 * (M + 1))` family on a common finite support `S`!
    let N : ℕ := 2 * (M + 1)
    let E : Fin N → Set (T.V → Bool) := fun i =>
      if h : i.val < M + 1 then
        horizBlackCross T θ ((a ⟨i.val, h⟩).1 * T.v₁ + (a ⟨i.val, h⟩).2 * T.v₂) (20 * m) n
      else
        vertBlackCross T θ ((a ⟨i.val - (M + 1), by omega⟩).1 * T.v₁ +
          (a ⟨i.val - (M + 1), by omega⟩).2 * T.v₂) m (20 * n)
    let S_i : Fin N → Finset T.V := fun i =>
      if h : i.val < M + 1 then
        T.ballVertsFinset ((a ⟨i.val, h⟩).1 * T.v₁ + (a ⟨i.val, h⟩).2 * T.v₂)
          (|20 * m| / 2 + |n| / 2 + 2 * T.dMax)
      else
        T.ballVertsFinset ((a ⟨i.val - (M + 1), by omega⟩).1 * T.v₁ +
          (a ⟨i.val - (M + 1), by omega⟩).2 * T.v₂)
          (|m| / 2 + |20 * n| / 2 + 2 * T.dMax)
    let S : Finset T.V := Finset.univ.biUnion S_i
    have hE_up : ∀ i, IsUpperSet (E i) := fun i => by
      simp only [E]; split_ifs
      · exact isUpperSet_horizBlackCross T _ _ _ _
      · exact isUpperSet_vertBlackCross T _ _ _ _
    have hE_dep : ∀ i, DependsOnFinset (E i) S := fun i => by
      have hdep_i : DependsOnFinset (E i) (S_i i) := by
        simp only [E, S_i]; split_ifs
        · exact dependsOnFinset_horizBlackCross T _ _ _ _
        · exact dependsOnFinset_vertBlackCross T _ _ _ _
      intro ω₁ ω₂ hEq
      exact hdep_i ω₁ ω₂ fun v hv => hEq v (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩)
    have hE_prob : ∀ i, c ≤ (T.critMeasure).real (E i) := fun i => by
      simp only [E]; split_ifs
      · rw [critMeasure_horizBlackCross_lattice]; exact hH_prob
      · rw [critMeasure_vertBlackCross_lattice]; exact hV_prob
    have hE_imp : (⋂ i : Fin N, E i) ⊆ horizBlackCross T φ x (ρ * r) r := by
      intro ω hω
      simp only [Set.mem_iInter] at hω
      apply hsub
      refine ⟨Set.mem_iInter.mpr fun k => ?_, Set.mem_iInter.mpr fun k => ?_⟩
      · have h := hω ⟨k.val, by omega⟩
        dsimp only [E] at h
        rw [dif_pos k.isLt] at h
        exact h
      · have h := hω ⟨M + 1 + k.val, by omega⟩
        have hnot : ¬ (M + 1 + k.val < M + 1) := by omega
        dsimp only [E] at h
        rw [dif_neg hnot] at h
        have hsubk : (⟨M + 1 + k.val - (M + 1), by omega⟩ : Fin (M + 1)) = k := by
          ext; dsimp; omega
        rwa [hsubk] at h
    have : IsProbabilityMeasure (T.percMeasure PeriodicTriangulation.halfParam) := by
      unfold PeriodicTriangulation.percMeasure; infer_instance
    have : IsProbabilityMeasure T.critMeasure := this
    have hfkg := harris_fkg_finset T PeriodicTriangulation.halfParam Finset.univ E S
      (fun i _ => hE_up i) (fun i _ => hE_dep i)
    have hInter : (⋂ i ∈ (Finset.univ : Finset (Fin N)), E i) = ⋂ i : Fin N, E i := by ext; simp
    rw [hInter] at hfkg
    have hprod : c ^ N ≤ ∏ i : Fin N, (T.critMeasure).real (E i) := by
      have hfin : ∀ (I : Finset (Fin N)), c ^ I.card ≤ ∏ i ∈ I, (T.critMeasure).real (E i) := by
        intro I
        induction I using Finset.induction_on with
        | empty => simp
        | @insert a I ha ih =>
          rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
          exact mul_le_mul (hE_prob a) ih (by positivity) (le_trans (le_of_lt hc0) (hE_prob a))
      simpa using hfin Finset.univ
    have hpow : c ^ (2 * K ρ) ≤ c ^ N := pow_le_pow_of_le_one (le_of_lt hc0) hc1 (by omega)
    exact le_trans (min_le_left _ _) (le_trans hpow (le_trans hprod (le_trans hfkg (measureReal_mono hE_imp))))
  -- Now package all 8 rectangle bounds + annulus-circuit bound!
  let c_circ : ℝ := (cRSW 10) ^ 4
  have hcRSW_pos : ∀ ρ : ℝ, 0 < ρ → 0 < cRSW ρ ∧ cRSW ρ ≤ 1 / 2 := fun ρ _ =>
    ⟨lt_min (pow_pos hc0 _) (by norm_num), min_le_right _ _⟩
  refine ⟨cRSW, r₀, c_circ, ⟨2 * rBase, by linarith, fun _ => rfl⟩,
    hcRSW_pos, fun ρ _ => le_trans (by linarith) (le_max_left _ _), ?_, ?_, ?_, ?_⟩
  · intro ρ θ r x hρ hr
    have hrBase_le : rBase ≤ r := le_trans (by linarith) (le_trans (le_max_left _ _) hr)
    have hr_inv : rBase ≤ ρ * r := by
      have h := le_trans (le_max_right _ _) hr
      have h2 := (div_le_iff₀ hρ).mp h
      linarith
    have hr_pos : 0 < r := lt_of_lt_of_le (by linarith) hrBase_le
    -- Lower bounds for `H_B(ρ r, r)` and `V_B(ρ r, r)` (the dual rectangle has aspect ratio `1/ρ` and height `ρ r ≥ rBase`!)
    have hHB_lo : cRSW ρ ≤ (T.critMeasure).real (horizBlackCross T θ x (ρ * r) r) :=
      hlower_HB ρ θ r x hρ hrBase_le
    have hVB_dual : cRSW (1 / ρ) ≤ (T.critMeasure).real (vertBlackCross T θ x (ρ * r) r) := by
      rw [vertBlackCross_eq_horizBlackCross_rot]
      have h := hlower_HB (1 / ρ) (θ + Real.pi / 2) (ρ * r) x (by positivity) hr_inv
      have heq : (1 / ρ) * (ρ * r) = r := by field_simp [ne_of_gt hρ]
      rwa [heq] at h
    have hVB_lo : cRSW ρ ≤ (T.critMeasure).real (vertBlackCross T θ x r (ρ * r)) := by
      rw [vertBlackCross_eq_horizBlackCross_rot]
      exact hlower_HB ρ (θ + Real.pi / 2) r x hρ hrBase_le
    have hHB_dual : cRSW (1 / ρ) ≤ (T.critMeasure).real (horizBlackCross T θ x r (ρ * r)) := by
      have h := hlower_HB (1 / ρ) θ (ρ * r) x (by positivity) hr_inv
      have heq : (1 / ρ) * (ρ * r) = r := by field_simp [ne_of_gt hρ]
      rwa [heq] at h
    -- Flip symmetry: `ℙ(H_W) = ℙ(H_B)` and `ℙ(V_W) = ℙ(V_B)`!
    have hHW_eq : (T.critMeasure).real (horizWhiteCross T θ x (ρ * r) r) =
        (T.critMeasure).real (horizBlackCross T θ x (ρ * r) r) := by
      rw [← flipConfig_preimage_horizBlackCross,
          critMeasure_flip_eq T (dependsOnFinset_horizBlackCross T θ x (ρ * r) r)]
    have hVW_eq : (T.critMeasure).real (vertWhiteCross T θ x r (ρ * r)) =
        (T.critMeasure).real (vertBlackCross T θ x r (ρ * r)) := by
      rw [← flipConfig_preimage_vertBlackCross,
          critMeasure_flip_eq T (dependsOnFinset_vertBlackCross T θ x r (ρ * r))]
    -- Upper bounds via complementarity `H_B ∩ V_W = ∅` and `V_B ∩ H_W = ∅`!
    have hupper : ∀ {A B : Set (T.V → Bool)} {S : Finset T.V} {c_d : ℝ},
        DependsOnFinset B S → Disjoint A (flipConfig ⁻¹' B) → c_d ≤ (T.critMeasure).real B →
        (T.critMeasure).real A ≤ 1 - c_d := by
      intro A B S c_d hBdep hdisj hBprob
      have : IsProbabilityMeasure (T.percMeasure PeriodicTriangulation.halfParam) := by
        unfold PeriodicTriangulation.percMeasure; infer_instance
      have : IsProbabilityMeasure T.critMeasure := this
      have hflip_dep : DependsOnFinset (flipConfig ⁻¹' B) S := fun ω₁ ω₂ hEq =>
        hBdep (flipConfig ω₁) (flipConfig ω₂) fun v hv => by simp [flipConfig, hEq v hv]
      have hmeas : MeasurableSet (flipConfig ⁻¹' B) := by
        have hpre : flipConfig ⁻¹' B = S.restrict ⁻¹' {f : S → Bool | extendFalse S f ∈ flipConfig ⁻¹' B} := by
          ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          exact hflip_dep ω _ fun v hv => by simp [extendFalse, hv, Finset.restrict]
        rw [hpre]; exact (Finset.measurable_restrict S) MeasurableSet.of_discrete
      have hle := measureReal_mono (μ := T.critMeasure) (Set.subset_compl_iff_disjoint_right.mpr hdisj)
      rw [measureReal_compl hmeas, probReal_univ, critMeasure_flip_eq T hBdep] at hle
      linarith
    have hHB_hi : (T.critMeasure).real (horizBlackCross T θ x (ρ * r) r) ≤ 1 - cRSW (1 / ρ) :=
      hupper (dependsOnFinset_vertBlackCross T θ x (ρ * r) r)
        (by rw [flipConfig_preimage_vertBlackCross]; exact disjoint_horizBlackCross_vertWhiteCross T θ x (by positivity) (by positivity))
        hVB_dual
    have hVB_hi : (T.critMeasure).real (vertBlackCross T θ x r (ρ * r)) ≤ 1 - cRSW (1 / ρ) :=
      hupper (dependsOnFinset_horizBlackCross T θ x r (ρ * r))
        (by rw [flipConfig_preimage_horizBlackCross]; exact (disjoint_horizWhiteCross_vertBlackCross T θ x (by positivity) (by positivity)).symm)
        hHB_dual
    exact ⟨hHB_lo, hHB_hi, by rwa [hHW_eq], by rwa [hHW_eq], hVB_lo, hVB_hi, by rwa [hVW_eq], by rwa [hVW_eq]⟩
  · exact pow_pos (hcRSW_pos 10 (by norm_num)).1 4
  · have hle := (hcRSW_pos 10 (by norm_num)).2
    have hpos := (hcRSW_pos 10 (by norm_num)).1
    have : cRSW 10 ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt hpos) hle 4
    linarith
  · intro b x r hr
    have hr_ge_6 : 6 * rBase ≤ r := by
      have h7 : 2 * rBase ≤ r₀ 7 := le_max_left _ _
      linarith
    have hr_dmax : 100 * T.dMax ≤ r := by
      have hrb : 1000 * (T.dMax + T.dLambda) ≤ rBase := le_max_right _ _
      linarith
    let w : ℝ := (27 / 100 : ℝ) * r
    let L10 : ℝ := 10 * w
    let off : ℝ := (1215 / 1000 : ℝ) * r
    have hw_ge : rBase ≤ w := by
      have hrb_pos : 0 < rBase := by linarith
      simp only [w]; linarith
    have hw_nn : 0 ≤ w := by simp only [w]; linarith
    have hL10_nn : 0 ≤ L10 := by simp only [L10]; linarith
    -- First prove the `b = true` case via 4-rectangle FKG, then get `b = false` by `critMeasure_flip_eq`!
    have htrue : c_circ ≤ (T.critMeasure).real (AnnulusCircuitEvent T true x r (2 * r)) := by
      let E : Fin 4 → Set (T.V → Bool) := fun i =>
        match i with
        | 0 => horizBlackCross T 0 (x - (off : ℂ) * Complex.I) L10 w
        | 1 => vertBlackCross T 0 (x + (off : ℂ)) w L10
        | 2 => horizBlackCross T 0 (x + (off : ℂ) * Complex.I) L10 w
        | 3 => vertBlackCross T 0 (x - (off : ℂ)) w L10
      let S : Finset T.V :=
        T.ballVertsFinset (x - (off : ℂ) * Complex.I) (|L10| / 2 + |w| / 2 + 2 * T.dMax) ∪
        T.ballVertsFinset (x + (off : ℂ)) (|w| / 2 + |L10| / 2 + 2 * T.dMax) ∪
        T.ballVertsFinset (x + (off : ℂ) * Complex.I) (|L10| / 2 + |w| / 2 + 2 * T.dMax) ∪
        T.ballVertsFinset (x - (off : ℂ)) (|w| / 2 + |L10| / 2 + 2 * T.dMax)
      refine rsw_annulus_circuit_of_four_rects T x r (le_of_lt (hcRSW_pos 10 (by norm_num)).1) (S := S) E
        (fun i => by fin_cases i <;> simp only [E]
                     · exact isUpperSet_horizBlackCross T _ _ _ _
                     · exact isUpperSet_vertBlackCross T _ _ _ _
                     · exact isUpperSet_horizBlackCross T _ _ _ _
                     · exact isUpperSet_vertBlackCross T _ _ _ _)
        (fun i => by
          fin_cases i <;> intro ω₁ ω₂ hEq
          · exact dependsOnFinset_horizBlackCross T 0 _ L10 w ω₁ ω₂ fun v hv =>
              hEq v (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv)))
          · exact dependsOnFinset_vertBlackCross T 0 _ w L10 ω₁ ω₂ fun v hv =>
              hEq v (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv)))
          · exact dependsOnFinset_horizBlackCross T 0 _ L10 w ω₁ ω₂ fun v hv =>
              hEq v (Finset.mem_union_left _ (Finset.mem_union_right _ hv))
          · exact dependsOnFinset_vertBlackCross T 0 _ w L10 ω₁ ω₂ fun v hv =>
              hEq v (Finset.mem_union_right _ hv))
        (fun i => by
          fin_cases i <;> simp only [E]
          · exact hlower_HB 10 0 w _ (by norm_num) hw_ge
          · rw [vertBlackCross_eq_horizBlackCross_rot]; exact hlower_HB 10 (0 + Real.pi / 2) w _ (by norm_num) hw_ge
          · exact hlower_HB 10 0 w _ (by norm_num) hw_ge
          · rw [vertBlackCross_eq_horizBlackCross_rot]; exact hlower_HB 10 (0 + Real.pi / 2) w _ (by norm_num) hw_ge)
        (fun ω hω => by
          simp only [Set.mem_iInter] at hω
          exact four_rects_subset_annulusCircuit T true x hr_dmax ⟨⟨⟨hω 0, hω 1⟩, hω 2⟩, hω 3⟩)
    cases b
    · have hflip : flipConfig ⁻¹' AnnulusCircuitEvent T true x r (2 * r) =
          AnnulusCircuitEvent T false x r (2 * r) := by
        ext ω
        simp only [Set.mem_preimage, AnnulusCircuitEvent, Set.mem_setOf_eq, flipConfig]
        refine exists_congr fun cyc => exists_congr fun _ => and_congr_right fun _ =>
          and_congr_right fun _ => and_congr_left fun _ =>
          forall_congr' fun v => forall_congr' fun _ => and_congr_left fun _ => ?_
        cases ω v <;> simp
      rw [← hflip, critMeasure_flip_eq T (dependsOnFinset_annulusCircuit T true x r (2 * r))]
      exact htrue
    · exact htrue

/-- The crossing and circuit estimates of Theorem 2.13 with the original interface. -/
theorem all_scales_rsw_of_bounded_aspect_ratio (T : PeriodicTriangulation)
    (hBAR : ∃ (c C₀ A₀ : ℝ), 0 < c ∧ c ≤ 1 ∧ 1 ≤ C₀ ∧ 0 < A₀ ∧
      ∀ A : ℝ, A₀ ≤ A →
        ∃ m n θ : ℝ,
          100 * (T.dMax + T.dLambda) ≤ n ∧ n ≤ m ∧ m / n ≤ C₀ ∧ m * n = A ∧
          0 ≤ θ ∧ θ < Real.pi ∧
          c ≤ hProb T PeriodicTriangulation.halfParam θ (20 * m) n ∧
          c ≤ vProb T PeriodicTriangulation.halfParam θ m (20 * n)) :
    ∃ (cRSW r₀ : ℝ → ℝ) (c_circ : ℝ),
      (∀ ρ : ℝ, 0 < ρ → 0 < cRSW ρ ∧ cRSW ρ ≤ 1 / 2) ∧
      (∀ ρ : ℝ, 0 < ρ → 10 * (T.dMax + T.dLambda) ≤ r₀ ρ) ∧
      (∀ (ρ θ r : ℝ) (x : ℂ), 0 < ρ → r₀ ρ ≤ r →
        cRSW ρ ≤ (T.critMeasure).real (horizBlackCross T θ x (ρ * r) r) ∧
        (T.critMeasure).real (horizBlackCross T θ x (ρ * r) r) ≤ 1 - cRSW (1 / ρ) ∧
        cRSW ρ ≤ (T.critMeasure).real (horizWhiteCross T θ x (ρ * r) r) ∧
        (T.critMeasure).real (horizWhiteCross T θ x (ρ * r) r) ≤ 1 - cRSW (1 / ρ) ∧
        cRSW ρ ≤ (T.critMeasure).real (vertBlackCross T θ x r (ρ * r)) ∧
        (T.critMeasure).real (vertBlackCross T θ x r (ρ * r)) ≤ 1 - cRSW (1 / ρ) ∧
        cRSW ρ ≤ (T.critMeasure).real (vertWhiteCross T θ x r (ρ * r)) ∧
        (T.critMeasure).real (vertWhiteCross T θ x r (ρ * r)) ≤ 1 - cRSW (1 / ρ)) ∧
      0 < c_circ ∧ c_circ < 1 ∧
      ∀ (b : Bool) (x : ℂ) (r : ℝ), 3 * r₀ 7 ≤ r →
        c_circ ≤ (T.critMeasure).real (AnnulusCircuitEvent T b x r (2 * r)) := by
  obtain ⟨c, r, b, _, h⟩ := all_scales_rsw_with_base T hBAR
  exact ⟨c, r, b, h⟩

end PercolationRSW
