-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import PercolationRSW.TriangleArea
public import PercolationRSW.EvenSubgraph
public import PercolationRSW.FiniteBessel

@[expose] public section

/-!
# Section 2.1 (Part 3): Component Rims, No-Right-Bypass, Sandwich, and Spherical Completion

Proves the algebraic and combinatorial core of Lemmas 2.7–2.10.
- **Closed polygon cancellation (`V_P(1) = 0`)**: For any closed primal cycle `v : Fin k → ℂ` of
  length `k ≥ 1`, the sum of directed edge vectors `∑ i : Fin k, (v ((i+1)%k) - v i) = 0`.
- **Lemma 2.7(2) (`lem:component-rims`)**: For an isolated open dual edge `C = {d, oppSpoke d}`
  joining two planar faces `t, u ∈ P.Fpl` of a `PlanarPatch P`, `T.Vfield P g ω (L, C) =
  (g t - g u) * clockwiseSide (fun j => P.embed (T.verts t j)) d.2` and
  `T.Vfield P (fun _ => 1) ω (L, C) = 0`.
-/

namespace PercolationRSW

open scoped BigOperators ComplexConjugate Classical
open FiniteSphericalTriangulation

/-- **Telescoping sum around a closed polygon (`V_P(1) = 0`)**:
For any nonempty list of planar vertices `v : Fin k → ℂ` (`k ≥ 1`), the sum of directed edge
vectors around the closed polygon is `0`. -/
theorem closed_polygon_edge_sum_zero {k : ℕ} (hk : 0 < k) (v : Fin k → ℂ) :
    ∑ i : Fin k, (v ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩ - v i) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hbij : ∑ i : Fin k, v ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩ = ∑ i : Fin k, v i := by
    refine Finset.sum_bij (fun (i : Fin k) _ => (⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩ : Fin k))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a _ b _ h
      have hval : (a.val + 1) % k = (b.val + 1) % k := congrArg Fin.val h
      have ha : a.val < k := a.isLt
      have hb : b.val < k := b.isLt
      by_cases ha1 : a.val + 1 = k <;> by_cases hb1 : b.val + 1 = k
      · exact Fin.ext (by omega)
      · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
        exact Fin.ext (by omega)
    · intro b _
      by_cases hb0 : b.val = 0
      · refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext; simp [hb0, show k - 1 + 1 = k by omega]
      · refine ⟨⟨b.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        have h1 : b.val - 1 + 1 = b.val := by omega
        simp [h1, Nat.mod_eq_of_lt b.isLt]
  rw [hbij, sub_self]

/-- Across any shared primal edge of a `PlanarPatch`, the clockwise side vectors of the two
incident faces `d.1` and `(T.oppSpoke d).1` are negatives of each other. -/
theorem oppSpoke_clockwiseSide_neg (T : FiniteSphericalTriangulation) (P : T.PlanarPatch)
    (d : T.F × Fin 3) :
    clockwiseSide (fun j => P.embed (T.verts (T.oppSpoke d).1 j)) (T.oppSpoke d).2 =
      -clockwiseSide (fun j => P.embed (T.verts d.1 j)) d.2 := by
  rcases d with ⟨t, j₀⟩
  unfold clockwiseSide
  dsimp only
  rw [T.oppSpoke_verts_1 t j₀, T.oppSpoke_verts_2 t j₀]
  ring

/-- **Lemma 2.7(2) (`lem:component-rims`), isolated open dual edge**:
When a component `C = {d, T.oppSpoke d}` is an isolated open dual edge between two planar faces
`t = d.1` and `u = (T.oppSpoke d).1` in `P.Fpl`, the displacement field `V_λ(g)` equals
`(g t - g u) * d_{t, j}`, and in particular `V_λ(1) = 0`. -/
theorem isolated_edge_Vfield (T : FiniteSphericalTriangulation) (P : T.PlanarPatch)
    (ω : T.V → Bool) (L : Finset (Sym2 T.F)) (d : T.F × Fin 3)
    (hL_circ : T.IsSimpleDualCircuit L) (hL_occ : L ⊆ T.occupiedDualEdges ω)
    (ht_pl : d.1 ∈ P.Fpl) (hu_pl : (T.oppSpoke d).1 ∈ P.Fpl)
    (hd_notL : T.dualEdgeOfSpoke d ∉ L)
    (g : T.F → ℂ) :
    let C : Finset (T.F × Fin 3) := {d, T.oppSpoke d}
    T.Vfield P g ω (L, C) =
      (g d.1 - g (T.oppSpoke d).1) * clockwiseSide (fun j => P.embed (T.verts d.1 j)) d.2 := by
  intro C
  have hne_tu : (T.oppSpoke d).1 ≠ d.1 := T.oppSpoke_ne_face d
  have hZ_other : ∀ f : T.F, f ≠ d.1 → f ≠ (T.oppSpoke d).1 →
      T.Zval ω L (C : Set (T.F × Fin 3)) f = 0 := by
    intro f hf1 hf2
    unfold FiniteSphericalTriangulation.Zval
    apply Finset.sum_eq_zero
    intro j _
    have hnotC : (f, j) ∉ (C : Set (T.F × Fin 3)) := by
      simp only [C, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hf1 (Prod.mk.inj h).1, fun h => hf2 (Prod.mk.inj h).1⟩
    simp [hnotC]
  have hZ_t : T.Zval ω L (C : Set (T.F × Fin 3)) d.1 = omega3 ^ d.2.val := by
    unfold FiniteSphericalTriangulation.Zval
    have hpt : ∀ j : Fin 3,
        omega3 ^ j.val * (if T.dualEdgeOfSpoke (d.1, j) ∉ L ∧
            (d.1, j) ∈ (C : Set (T.F × Fin 3)) ∧
            T.IsSimpleDualCircuit L ∧ L ⊆ T.occupiedDualEdges ω then (1 : ℂ) else 0) =
          if j = d.2 then omega3 ^ j.val else 0 := by
      intro j
      by_cases hj : j = d.2
      · subst hj
        have hpair : (d.1, d.2) = d := Prod.ext rfl rfl
        have hmem : (d.1, d.2) ∈ (C : Set (T.F × Fin 3)) := by rw [hpair]; simp [C]
        have hnotL : T.dualEdgeOfSpoke (d.1, d.2) ∉ L := by rw [hpair]; exact hd_notL
        simp [hnotL, hmem, hL_circ, hL_occ]
      · have hnotC : (d.1, j) ∉ (C : Set (T.F × Fin 3)) := by
          simp only [C, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff, not_or]
          exact ⟨fun h => hj (Prod.mk.inj h).2,
                 fun h => hne_tu (Prod.mk.inj h).1.symm⟩
        simp [hj, hnotC]
    trans (∑ j : Fin 3, if j = d.2 then omega3 ^ j.val else 0)
    · refine Finset.sum_congr rfl fun j _ => ?_
      convert hpt j
    · simp
  have hZ_u : T.Zval ω L (C : Set (T.F × Fin 3)) (T.oppSpoke d).1 =
      omega3 ^ (T.oppSpoke d).2.val := by
    unfold FiniteSphericalTriangulation.Zval
    have hpt : ∀ j : Fin 3,
        omega3 ^ j.val * (if T.dualEdgeOfSpoke ((T.oppSpoke d).1, j) ∉ L ∧
            ((T.oppSpoke d).1, j) ∈ (C : Set (T.F × Fin 3)) ∧
            T.IsSimpleDualCircuit L ∧ L ⊆ T.occupiedDualEdges ω then (1 : ℂ) else 0) =
          if j = (T.oppSpoke d).2 then omega3 ^ j.val else 0 := by
      intro j
      by_cases hj : j = (T.oppSpoke d).2
      · subst hj
        have hpair : ((T.oppSpoke d).1, (T.oppSpoke d).2) = T.oppSpoke d := Prod.ext rfl rfl
        have hmem : ((T.oppSpoke d).1, (T.oppSpoke d).2) ∈ (C : Set (T.F × Fin 3)) := by
          rw [hpair]; simp [C]
        have hnotL : T.dualEdgeOfSpoke ((T.oppSpoke d).1, (T.oppSpoke d).2) ∉ L := by
          rw [hpair, dualEdgeOfSpoke_opp]; exact hd_notL
        simp [hnotL, hmem, hL_circ, hL_occ]
      · have hnotC : ((T.oppSpoke d).1, j) ∉ (C : Set (T.F × Fin 3)) := by
          simp only [C, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff, not_or]
          exact ⟨fun h => hne_tu (Prod.mk.inj h).1,
                 fun h => hj (Prod.mk.inj h).2⟩
        simp [hj, hnotC]
    trans (∑ j : Fin 3, if j = (T.oppSpoke d).2 then omega3 ^ j.val else 0)
    · refine Finset.sum_congr rfl fun j _ => ?_
      convert hpt j
    · simp
  unfold FiniteSphericalTriangulation.Vfield FiniteSphericalTriangulation.Ufield
    FiniteSphericalTriangulation.Qfield
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ f ∈ P.Fpl,
      g f * pCoeff (fun j => P.embed (T.verts f j)) * T.Zval ω L (C : Set (T.F × Fin 3)) f +
        g f * qCoeff (fun j => P.embed (T.verts f j)) *
          starRingEnd ℂ (T.Zval ω L (C : Set (T.F × Fin 3)) f) =
      if f = d.1 then g d.1 * clockwiseSide (fun j => P.embed (T.verts d.1 j)) d.2
      else if f = (T.oppSpoke d).1 then
        g (T.oppSpoke d).1 *
          clockwiseSide (fun j => P.embed (T.verts (T.oppSpoke d).1 j)) (T.oppSpoke d).2
      else 0 := by
    intro f _
    by_cases hf1 : f = d.1
    · subst hf1
      simp only [↓reduceIte, hZ_t, map_pow]
      rw [clockwiseSide_eq_fourier]
      ring
    · by_cases hf2 : f = (T.oppSpoke d).1
      · subst hf2
        simp only [hf1, ↓reduceIte, hZ_u, map_pow]
        rw [clockwiseSide_eq_fourier]
        ring
      · simp only [hf1, hf2, ↓reduceIte, hZ_other f hf1 hf2, map_zero, mul_zero, add_zero]
  rw [Finset.sum_congr rfl hterm]
  have hpair_sub : ({d.1, (T.oppSpoke d).1} : Finset T.F) ⊆ P.Fpl := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact ht_pl
    · exact hu_pl
  rw [← Finset.sum_subset hpair_sub]
  · rw [Finset.sum_pair hne_tu.symm]
    simp only [↓reduceIte, hne_tu, oppSpoke_clockwiseSide_neg]
    ring
  · intro f _ hf
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf
    simp [hf.1, hf.2]

/-- Immediate corollary of Lemma 2.7(2): for an isolated open dual edge `C = {d, oppSpoke d}`
between two planar faces `t, u ∈ P.Fpl`, `V_λ(1) = 0`. -/
theorem isolated_edge_Vfield_const_one (T : FiniteSphericalTriangulation) (P : T.PlanarPatch)
    (ω : T.V → Bool) (L : Finset (Sym2 T.F)) (d : T.F × Fin 3)
    (hL_circ : T.IsSimpleDualCircuit L) (hL_occ : L ⊆ T.occupiedDualEdges ω)
    (ht_pl : d.1 ∈ P.Fpl) (hu_pl : (T.oppSpoke d).1 ∈ P.Fpl)
    (hd_notL : T.dualEdgeOfSpoke d ∉ L) :
    T.Vfield P (fun _ => 1) ω (L, {d, T.oppSpoke d}) = 0 := by
  rw [isolated_edge_Vfield T P ω L d hL_circ hL_occ ht_pl hu_pl hd_notL]
  ring

end PercolationRSW
