-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import PercolationRSW.HarrisFKG
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

/-!
# Lemmas 2.2 and 2.3: Even-Subgraph Law and Two-Defect Representation

The two identities hold on any `FiniteSphericalTriangulation`.
- **Lemma 2.2 (`lem:even-subgraph`)**: `occupiedDualEdges : (T.V → Bool) → T.evenDualSubgraphs`
  is a 2-to-1 surjection onto `T.evenDualSubgraphs`, proved directly from Euler's formula
  `|V| + |F| = |E| + 2` and `ZMod 2` rank-nullity.
- **Lemma 2.3 (`lem:two-defect`)**: For any two distinct spokes `d₁, d₂ : T.F × Fin 3`,
  `K(d₁, d₂)` equals the expected number of circuits in a uniform `(d₁, d₂)`-defect subgraph of
  the subdivided dual graph.
-/

namespace PercolationRSW

open scoped BigOperators Classical
open FiniteSphericalTriangulation

/-! ### Helper Combinatorics of Spokes and Dual/Primal Edges -/

lemma oppSpoke_ne_self (T : FiniteSphericalTriangulation) (d : T.F × Fin 3) :
    T.oppSpoke d ≠ d := fun h => T.oppSpoke_ne_face d (congrArg Prod.fst h)

lemma dualEdgeOfSpoke_opp (T : FiniteSphericalTriangulation) (d : T.F × Fin 3) :
    T.dualEdgeOfSpoke (T.oppSpoke d) = T.dualEdgeOfSpoke d := by
  unfold dualEdgeOfSpoke
  rw [T.oppSpoke_invol, Sym2.eq_swap]

lemma dualEdgeOfSpoke_mem_edgeFinset (T : FiniteSphericalTriangulation) (d : T.F × Fin 3) :
    T.dualEdgeOfSpoke d ∈ T.dualGraph.edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset]
  exact ⟨d.2, rfl⟩

lemma dualEdgeOfSpoke_eq_iff (T : FiniteSphericalTriangulation) (d₁ d₂ : T.F × Fin 3) :
    T.dualEdgeOfSpoke d₁ = T.dualEdgeOfSpoke d₂ ↔ d₁ = d₂ ∨ d₁ = T.oppSpoke d₂ := by
  constructor
  · intro h
    unfold dualEdgeOfSpoke at h
    rcases Sym2.eq_iff.mp h with ⟨hf, ho⟩ | ⟨hf, ho⟩
    · rcases d₁ with ⟨f₁, j₁⟩; rcases d₂ with ⟨f₂, j₂⟩
      dsimp only at hf ho; subst hf
      left; exact Prod.ext rfl (T.spoke_injective f₁ ho)
    · right
      have hfst : d₁.1 = (T.oppSpoke d₂).1 := hf
      have hsnd : (T.oppSpoke d₁).1 = (T.oppSpoke (T.oppSpoke d₂)).1 := by
        rw [T.oppSpoke_invol]; exact ho
      rcases d₁ with ⟨f₁, j₁⟩
      rcases hopp : T.oppSpoke d₂ with ⟨f₂', j₂'⟩
      dsimp only at hfst hsnd
      rw [hopp] at hfst hsnd
      dsimp only at hfst hsnd
      subst hfst
      exact Prod.ext rfl (T.spoke_injective f₁ (by simpa [hopp] using hsnd))
  · rintro (rfl | rfl)
    · rfl
    · exact dualEdgeOfSpoke_opp T d₂

lemma primalEdgeOfSpoke_opp (T : FiniteSphericalTriangulation) (d : T.F × Fin 3) :
    T.primalEdgeOfSpoke (T.oppSpoke d) = T.primalEdgeOfSpoke d := by
  unfold primalEdgeOfSpoke
  rw [T.oppSpoke_verts_1, T.oppSpoke_verts_2, Sym2.eq_swap]

lemma primalEdgeOfSpoke_mem_edgeFinset (T : FiniteSphericalTriangulation) (d : T.F × Fin 3) :
    T.primalEdgeOfSpoke d ∈ T.G.edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset]
  rcases d with ⟨f, j⟩
  exact T.verts_adj f (j + 1) (j + 2) (by fin_cases j <;> decide)

lemma primalEdgeOfSpoke_eq_iff (T : FiniteSphericalTriangulation) (d₁ d₂ : T.F × Fin 3) :
    T.primalEdgeOfSpoke d₁ = T.primalEdgeOfSpoke d₂ ↔ d₁ = d₂ ∨ d₁ = T.oppSpoke d₂ := by
  constructor
  · intro h
    unfold primalEdgeOfSpoke at h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      obtain ⟨hf, hj⟩ := T.oriented_edge_unique h1 h2
      exact Prod.ext hf hj
    · right
      have h1' : T.verts d₁.1 (d₁.2 + 1) = T.verts (T.oppSpoke d₂).1 ((T.oppSpoke d₂).2 + 1) := by
        rw [T.oppSpoke_verts_1]; exact h1
      have h2' : T.verts d₁.1 (d₁.2 + 2) = T.verts (T.oppSpoke d₂).1 ((T.oppSpoke d₂).2 + 2) := by
        rw [T.oppSpoke_verts_2]; exact h2
      obtain ⟨hf, hj⟩ := T.oriented_edge_unique h1' h2'
      exact Prod.ext hf hj
  · rintro (rfl | rfl)
    · rfl
    · exact primalEdgeOfSpoke_opp T d₂

/-- Exact 2-to-1 counting on `F × Fin 3`: `2 * |E(Γ_sph)| = 3 * |F| = 2 * |E(G)|`, hence
`|E(Γ_sph)| = |E(G)|`. -/
lemma dualGraph_edgeFinset_card (T : FiniteSphericalTriangulation) :
    T.dualGraph.edgeFinset.card = T.G.edgeFinset.card := by
  have hdual : 2 * T.dualGraph.edgeFinset.card = Fintype.card (T.F × Fin 3) := by
    have hfib : ∀ e ∈ T.dualGraph.edgeFinset,
        (Finset.univ.filter (fun d : T.F × Fin 3 => T.dualEdgeOfSpoke d = e)).card = 2 := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      rcases e with ⟨t, u⟩
      rcases he with ⟨j, hj⟩
      have he_eq : (s(t, u) : Sym2 T.F) = T.dualEdgeOfSpoke (t, j) := by
        unfold dualEdgeOfSpoke; dsimp only; rw [hj]
      have hset : Finset.univ.filter (fun d : T.F × Fin 3 => T.dualEdgeOfSpoke d =
          T.dualEdgeOfSpoke (t, j)) = {(t, j), T.oppSpoke (t, j)} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, dualEdgeOfSpoke_eq_iff]
      change (Finset.univ.filter (fun d : T.F × Fin 3 => T.dualEdgeOfSpoke d = s(t, u))).card = 2
      rw [he_eq, hset, Finset.card_pair (oppSpoke_ne_self T (t, j)).symm]
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := T.dualEdgeOfSpoke) (s := Finset.univ) (t := T.dualGraph.edgeFinset)
      (fun d _ => dualEdgeOfSpoke_mem_edgeFinset T d)
    rw [Finset.card_univ] at hsum
    rw [hsum, Finset.sum_congr rfl hfib]
    simp [mul_comm]
  have hprim : 2 * T.G.edgeFinset.card = Fintype.card (T.F × Fin 3) := by
    have hfib : ∀ e ∈ T.G.edgeFinset,
        (Finset.univ.filter (fun d : T.F × Fin 3 => T.primalEdgeOfSpoke d = e)).card = 2 := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      rcases e with ⟨u, v⟩
      rcases T.edge_covered he with ⟨t, j, rfl, rfl⟩
      have hset : Finset.univ.filter (fun d : T.F × Fin 3 => T.primalEdgeOfSpoke d =
          T.primalEdgeOfSpoke (t, j)) = {(t, j), T.oppSpoke (t, j)} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, primalEdgeOfSpoke_eq_iff]
      change (Finset.univ.filter (fun d : T.F × Fin 3 => T.primalEdgeOfSpoke d =
          T.primalEdgeOfSpoke (t, j))).card = 2
      rw [hset, Finset.card_pair (oppSpoke_ne_self T (t, j)).symm]
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := T.primalEdgeOfSpoke) (s := Finset.univ) (t := T.G.edgeFinset)
      (fun d _ => primalEdgeOfSpoke_mem_edgeFinset T d)
    rw [Finset.card_univ] at hsum
    rw [hsum, Finset.sum_congr rfl hfib]
    simp [mul_comm]
  omega

lemma dualEdgeOfSpoke_mem_occupiedDualEdges (T : FiniteSphericalTriangulation)
    (ω : T.V → Bool) (d : T.F × Fin 3) :
    T.dualEdgeOfSpoke d ∈ T.occupiedDualEdges ω ↔
      ω (T.verts d.1 (d.2 + 1)) ≠ ω (T.verts d.1 (d.2 + 2)) := by
  unfold occupiedDualEdges
  simp only [Finset.mem_filter, dualEdgeOfSpoke_mem_edgeFinset, true_and]
  constructor
  · rintro ⟨d', hd', hne⟩
    rcases (dualEdgeOfSpoke_eq_iff T d' d).mp hd' with rfl | rfl
    · exact hne
    · rw [T.oppSpoke_verts_1, T.oppSpoke_verts_2] at hne
      exact Ne.symm hne
  · intro hne
    exact ⟨d, rfl, hne⟩

/-! ### Part 1: Lemma 2.2 (`lem:even-subgraph`) -/

/-- Every occupied dual edge set `E_occ(ω)` is an even-degree subgraph of `Γ_sph`. -/
theorem occupiedDualEdges_mem_evenDualSubgraphs (T : FiniteSphericalTriangulation)
    (ω : T.V → Bool) : T.occupiedDualEdges ω ∈ T.evenDualSubgraphs := by
  unfold evenDualSubgraphs IsEvenDualSubgraph
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
    Finset.filter_subset _ _, fun t => ?_⟩
  simp_rw [dualEdgeOfSpoke_mem_occupiedDualEdges]
  have hcard :
      (Finset.univ.filter fun j : Fin 3 =>
        ω (T.verts t (j + 1)) ≠ ω (T.verts t (j + 2))).card =
      (if ω (T.verts t 1) ≠ ω (T.verts t 2) then 1 else 0) +
      (if ω (T.verts t 2) ≠ ω (T.verts t 0) then 1 else 0) +
      (if ω (T.verts t 0) ≠ ω (T.verts t 1) then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_three]
    rfl
  rw [hcard]
  cases ω (T.verts t 0) <;> cases ω (T.verts t 1) <;> cases ω (T.verts t 2) <;> decide

/-- Two 2-colorings produce the exact same occupied dual edge set iff they are equal or
global color flips of each other (by connectedness of `T.G`). -/
theorem occupiedDualEdges_eq_iff (T : FiniteSphericalTriangulation) (ω₁ ω₂ : T.V → Bool) :
    T.occupiedDualEdges ω₁ = T.occupiedDualEdges ω₂ ↔ ω₁ = ω₂ ∨ ω₁ = flipConfig ω₂ := by
  constructor
  · intro hEq
    have hadj : ∀ {u v : T.V}, T.G.Adj u v → (ω₁ u == ω₂ u) = (ω₁ v == ω₂ v) := by
      intro u v huv
      rcases T.edge_covered huv with ⟨t, j, rfl, rfl⟩
      have hmem : (T.dualEdgeOfSpoke (t, j) ∈ T.occupiedDualEdges ω₁) ↔
          (T.dualEdgeOfSpoke (t, j) ∈ T.occupiedDualEdges ω₂) := by rw [hEq]
      rw [dualEdgeOfSpoke_mem_occupiedDualEdges, dualEdgeOfSpoke_mem_occupiedDualEdges] at hmem
      cases h1u : ω₁ (T.verts t (j + 1)) <;> cases h1v : ω₁ (T.verts t (j + 2)) <;>
        cases h2u : ω₂ (T.verts t (j + 1)) <;> cases h2v : ω₂ (T.verts t (j + 2)) <;>
        simp_all
    have hwalk : ∀ {u v : T.V}, T.G.Walk u v → (ω₁ u == ω₂ u) = (ω₁ v == ω₂ v) := by
      intro u v p
      induction p with
      | nil => rfl
      | cons h _ ih => exact (hadj h).trans ih
    obtain ⟨v₀⟩ := T.nonemptyV
    cases h0 : (ω₁ v₀ == ω₂ v₀)
    · right; ext v
      have hreach := T.connectedG v₀ v
      obtain ⟨p⟩ := hreach
      have hv := (hwalk p).symm.trans h0
      cases h1 : ω₁ v <;> cases h2 : ω₂ v <;> simp_all [flipConfig]
    · left; ext v
      obtain ⟨p⟩ := T.connectedG v₀ v
      have hv := (hwalk p).symm.trans h0
      cases h1 : ω₁ v <;> cases h2 : ω₂ v <;> simp_all
  · rintro (rfl | rfl)
    · rfl
    · ext e
      simp only [occupiedDualEdges, Finset.mem_filter]
      refine and_congr_right fun _ => exists_congr fun d => and_congr_right fun _ => ?_
      simp [flipConfig]

/-- The `ZMod 2`-linear boundary map `∂ : (E(Γ_sph) → ZMod 2) →ₗ[ZMod 2] (F → ZMod 2)`. -/
def dualBdryMap (T : FiniteSphericalTriangulation) :
    (↥T.dualGraph.edgeFinset → ZMod 2) →ₗ[ZMod 2] (T.F → ZMod 2) where
  toFun x t := ∑ j : Fin 3, x ⟨T.dualEdgeOfSpoke (t, j), dualEdgeOfSpoke_mem_edgeFinset T (t, j)⟩
  map_add' x y := by ext t; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext t; simp [Finset.mul_sum]

/-- The total-sum map `∑ : (F → ZMod 2) →ₗ[ZMod 2] ZMod 2`. -/
private def faceSumMap (T : FiniteSphericalTriangulation) : (T.F → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun y := ∑ t : T.F, y t
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

/-- For every edge `e = s(t, u)` in `T.dualGraph.edgeFinset`, `dualBdryMap` maps `Pi.single e 1`
to `Pi.single t 1 + Pi.single u 1`. -/
private lemma dualBdryMap_single (T : FiniteSphericalTriangulation) (d : T.F × Fin 3) :
    dualBdryMap T (Pi.single ⟨T.dualEdgeOfSpoke d, dualEdgeOfSpoke_mem_edgeFinset T d⟩ 1) =
      Pi.single d.1 (1 : ZMod 2) + Pi.single (T.oppSpoke d).1 (1 : ZMod 2) := by
  ext f
  simp only [dualBdryMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
  have hterm : ∀ j : Fin 3,
      Pi.single (M := fun _ => ZMod 2)
        (⟨T.dualEdgeOfSpoke d, dualEdgeOfSpoke_mem_edgeFinset T d⟩ : ↥T.dualGraph.edgeFinset)
        (1 : ZMod 2) ⟨T.dualEdgeOfSpoke (f, j), dualEdgeOfSpoke_mem_edgeFinset T (f, j)⟩ =
      if (f, j) = d ∨ (f, j) = T.oppSpoke d then (1 : ZMod 2) else 0 := by
    intro j
    by_cases h : (f, j) = d ∨ (f, j) = T.oppSpoke d
    · have heq : (⟨T.dualEdgeOfSpoke (f, j), dualEdgeOfSpoke_mem_edgeFinset T (f, j)⟩ :
          ↥T.dualGraph.edgeFinset) =
          ⟨T.dualEdgeOfSpoke d, dualEdgeOfSpoke_mem_edgeFinset T d⟩ :=
        Subtype.ext ((dualEdgeOfSpoke_eq_iff T (f, j) d).mpr h)
      rw [heq, Pi.single_eq_same]; simp [h]
    · have hne : (⟨T.dualEdgeOfSpoke (f, j), dualEdgeOfSpoke_mem_edgeFinset T (f, j)⟩ :
          ↥T.dualGraph.edgeFinset) ≠
          ⟨T.dualEdgeOfSpoke d, dualEdgeOfSpoke_mem_edgeFinset T d⟩ := by
        intro heq; exact h ((dualEdgeOfSpoke_eq_iff T (f, j) d).mp (congrArg Subtype.val heq))
      rw [Pi.single_eq_of_ne hne]; simp [h]
  simp_rw [hterm]
  have hne_face : (T.oppSpoke d).1 ≠ d.1 := T.oppSpoke_ne_face d
  by_cases hf1 : f = d.1
  · subst hf1
    have hf2 : d.1 ≠ (T.oppSpoke d).1 := hne_face.symm
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hf2, add_zero]
    have hcond : ∀ j : Fin 3, ((d.1, j) = d ∨ (d.1, j) = T.oppSpoke d) ↔ j = d.2 := by
      intro j; constructor
      · rintro (h | h)
        · exact congrArg Prod.snd h
        · exact (hf2 (by simpa using congrArg Prod.fst h)).elim
      · intro h; left; exact Prod.ext rfl h
    simp_rw [hcond]
    simp
  · by_cases hf2 : f = (T.oppSpoke d).1
    · subst hf2
      rw [Pi.single_eq_of_ne hf1, Pi.single_eq_same, zero_add]
      have hcond : ∀ j : Fin 3,
          (((T.oppSpoke d).1, j) = d ∨ ((T.oppSpoke d).1, j) = T.oppSpoke d) ↔ j = (T.oppSpoke d).2 := by
        intro j; constructor
        · rintro (h | h)
          · exact (hf1 (by simpa using congrArg Prod.fst h)).elim
          · exact congrArg Prod.snd h
        · intro h; right; exact Prod.ext rfl h
      simp_rw [hcond]
      simp
    · rw [Pi.single_eq_of_ne hf1, Pi.single_eq_of_ne hf2, add_zero]
      have hcond : ∀ j : Fin 3, ¬ ((f, j) = d ∨ (f, j) = T.oppSpoke d) := by
        intro j h; rcases h with h | h
        · exact hf1 (congrArg Prod.fst h)
        · exact hf2 (congrArg Prod.fst h)
      simp [hcond]

/-- `range (dualBdryMap T) = ker (faceSumMap T)` (by connectedness of `T.dualGraph`). -/
private lemma range_dualBdryMap_eq_ker (T : FiniteSphericalTriangulation) :
    LinearMap.range (dualBdryMap T) = LinearMap.ker (faceSumMap T) := by
  ext y
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    -- Expand `x = ∑ e, x e • Pi.single e 1` and apply `dualBdryMap_single`!
    have hx : x = ∑ e : ↥T.dualGraph.edgeFinset, x e • Pi.single e (1 : ZMod 2) := by
      ext e; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro e _
    rw [map_smul, map_smul]
    rcases e with ⟨e, he⟩
    rw [SimpleGraph.mem_edgeFinset] at he
    rcases e with ⟨t, u⟩
    rcases he with ⟨j, hj⟩
    have he_eq : (⟨s(t, u), by rw [SimpleGraph.mem_edgeFinset]; exact ⟨j, hj⟩⟩ : ↥T.dualGraph.edgeFinset) =
        ⟨T.dualEdgeOfSpoke (t, j), dualEdgeOfSpoke_mem_edgeFinset T (t, j)⟩ :=
      Subtype.ext (by unfold dualEdgeOfSpoke; dsimp only; rw [hj])
    have hsingle := dualBdryMap_single T (t, j)
    change x ⟨s(t, u), _⟩ • faceSumMap T (dualBdryMap T (Pi.single ⟨s(t, u), _⟩ 1)) = 0
    rw [he_eq, hsingle, map_add]
    have hfs : ∀ f : T.F, faceSumMap T (Pi.single f (1 : ZMod 2)) = 1 := by
      intro f; simp [faceSumMap]
    rw [hfs, hfs]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h2, smul_zero]
  · intro hy
    have hpair : ∀ t u : T.F, ∃ x, dualBdryMap T x = Pi.single t 1 + Pi.single u 1 := by
      intro t u
      have hconn : T.dualGraph.Reachable t u := by
        have hrel := T.dual_connected t u
        obtain ⟨p⟩ := hrel
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b c hab _ ih =>
          have hstep : T.dualGraph.Adj a b := by
            rw [SimpleGraph.fromRel_adj] at hab
            rcases hab.2 with ⟨j, rfl⟩ | ⟨j, rfl⟩
            · exact ⟨j, rfl⟩
            · exact T.dualGraph.symm.symm _ _ ⟨j, rfl⟩
          exact hstep.reachable.trans ih
      obtain ⟨p⟩ := hconn
      induction p with
      | nil =>
        refine ⟨0, ?_⟩
        ext f; simp
        have : ∀ c : ZMod 2, c + c = 0 := by decide
        exact (this _).symm
      | @cons a b c hab _ ih =>
        rcases hab with ⟨j, rfl⟩
        rcases ih with ⟨x, hx⟩
        refine ⟨Pi.single ⟨T.dualEdgeOfSpoke (a, j), dualEdgeOfSpoke_mem_edgeFinset T (a, j)⟩ 1 + x, ?_⟩
        rw [map_add, dualBdryMap_single T (a, j), hx]
        ext f
        simp only [Pi.add_apply]
        have hself : ∀ r : ZMod 2, r + r = 0 := by decide
        have hcomm : Pi.single (M := fun _ => ZMod 2) a 1 f +
            Pi.single (M := fun _ => ZMod 2) (T.oppSpoke (a, j)).1 1 f +
            (Pi.single (M := fun _ => ZMod 2) (T.oppSpoke (a, j)).1 1 f +
             Pi.single (M := fun _ => ZMod 2) c 1 f) =
            Pi.single (M := fun _ => ZMod 2) a 1 f + Pi.single (M := fun _ => ZMod 2) c 1 f +
            (Pi.single (M := fun _ => ZMod 2) (T.oppSpoke (a, j)).1 1 f +
             Pi.single (M := fun _ => ZMod 2) (T.oppSpoke (a, j)).1 1 f) := by ring
        rw [hcomm, hself, add_zero]
    obtain ⟨t₀⟩ := T.nonemptyF
    have hy_sum : ∑ t : T.F, y t = 0 := hy
    have hy_eq : y = ∑ t : T.F, y t • (Pi.single t (1 : ZMod 2) + Pi.single t₀ 1) := by
      ext f
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib]
      have h1 : (∑ t : T.F, y t * Pi.single (M := fun _ => ZMod 2) t 1 f) = y f := by
        simp [Pi.single_apply]
      have h2 : (∑ t : T.F, y t * Pi.single (M := fun _ => ZMod 2) t₀ 1 f) = 0 := by
        rw [← Finset.sum_mul, hy_sum, zero_mul]
      rw [h1, h2, add_zero]
    have hmem : ∀ t : T.F, y t • (Pi.single t (1 : ZMod 2) + Pi.single t₀ 1) ∈
        LinearMap.range (dualBdryMap T) := by
      intro t
      rcases hpair t t₀ with ⟨x, hx⟩
      exact ⟨y t • x, by rw [map_smul, hx]⟩
    have hsum_mem : (∑ t : T.F, y t • (Pi.single t (1 : ZMod 2) + Pi.single t₀ 1)) ∈
        LinearMap.range (dualBdryMap T) :=
      Submodule.sum_mem (LinearMap.range (dualBdryMap T)) (fun t _ => hmem t)
    rw [← hy_eq] at hsum_mem
    exact hsum_mem

/-- Every even dual subgraph of a finite simple spherical triangulation has cardinality
`2 ^ (|V| - 1)` in total. -/
theorem evenDualSubgraphs_card (T : FiniteSphericalTriangulation) :
    T.evenDualSubgraphs.card = 2 ^ (Fintype.card T.V - 1) := by
  -- 1. Biject `T.evenDualSubgraphs` with `LinearMap.ker (dualBdryMap T)`.
  have hcard_ker : T.evenDualSubgraphs.card = Fintype.card (LinearMap.ker (dualBdryMap T)) := by
    let toKer : ↥T.evenDualSubgraphs → ↥(LinearMap.ker (dualBdryMap T)) := fun ⟨S, hS⟩ =>
      ⟨fun e => if e.1 ∈ S then 1 else 0, by
        rw [LinearMap.mem_ker]
        ext t
        have hS' : T.IsEvenDualSubgraph S := (Finset.mem_filter.mp hS).2
        simp only [dualBdryMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        have hsum : (∑ j : Fin 3, if T.dualEdgeOfSpoke (t, j) ∈ S then (1 : ZMod 2) else 0) =
            ((Finset.univ.filter fun j : Fin 3 => T.dualEdgeOfSpoke (t, j) ∈ S).card : ZMod 2) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
        rw [hsum]
        rcases hS'.2 t with ⟨k, hk⟩
        rw [hk]
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        have : (k : ZMod 2) + (k : ZMod 2) = 2 * (k : ZMod 2) := by ring
        rw [this, h2, zero_mul]⟩
    let ofKer : ↥(LinearMap.ker (dualBdryMap T)) → ↥T.evenDualSubgraphs := fun ⟨x, hx⟩ =>
      ⟨T.dualGraph.edgeFinset.filter (fun e => ∃ h : e ∈ T.dualGraph.edgeFinset, x ⟨e, h⟩ = 1), by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
          Finset.filter_subset _ _, fun t => ?_⟩
        rw [LinearMap.mem_ker] at hx
        have ht := congrFun hx t
        simp only [dualBdryMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at ht
        have hfilt : (Finset.univ.filter fun j : Fin 3 =>
            T.dualEdgeOfSpoke (t, j) ∈
              T.dualGraph.edgeFinset.filter (fun e => ∃ h : e ∈ T.dualGraph.edgeFinset, x ⟨e, h⟩ = 1)) =
            Finset.univ.filter (fun j : Fin 3 =>
              x ⟨T.dualEdgeOfSpoke (t, j), dualEdgeOfSpoke_mem_edgeFinset T (t, j)⟩ = 1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨dualEdgeOfSpoke_mem_edgeFinset T (t, j),
            dualEdgeOfSpoke_mem_edgeFinset T (t, j), h⟩⟩
        rw [hfilt]
        have hcast : ((Finset.univ.filter fun j : Fin 3 =>
            x ⟨T.dualEdgeOfSpoke (t, j), dualEdgeOfSpoke_mem_edgeFinset T (t, j)⟩ = 1).card : ZMod 2) = 0 := by
          rw [Finset.card_filter, Nat.cast_sum]
          have hpt : ∀ j : Fin 3,
              ((if x ⟨T.dualEdgeOfSpoke (t, j), dualEdgeOfSpoke_mem_edgeFinset T (t, j)⟩ = 1 then 1 else 0 : ℕ) : ZMod 2) =
              x ⟨T.dualEdgeOfSpoke (t, j), dualEdgeOfSpoke_mem_edgeFinset T (t, j)⟩ := by
            intro j
            generalize x ⟨T.dualEdgeOfSpoke (t, j), dualEdgeOfSpoke_mem_edgeFinset T (t, j)⟩ = xv
            by_cases h1 : xv = 1
            · simp [h1]
            · have h0 : xv = 0 := by fin_cases xv <;> first | rfl | exact (h1 rfl).elim
              simp [h1, h0]
          simp_rw [hpt]
          exact ht
        have hmod : (Finset.univ.filter fun j : Fin 3 =>
            x ⟨T.dualEdgeOfSpoke (t, j), dualEdgeOfSpoke_mem_edgeFinset T (t, j)⟩ = 1).card % 2 = 0 := by
          have := (ZMod.natCast_eq_zero_iff _ 2).mp hcast
          omega
        exact Nat.even_iff.mpr hmod⟩
    have hbij : Function.Bijective toKer := by
      refine ⟨fun ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ h => ?_, fun ⟨x, hx⟩ => ⟨ofKer ⟨x, hx⟩, ?_⟩⟩
      · apply Subtype.ext
        have hsub₁ : S₁ ⊆ T.dualGraph.edgeFinset := (Finset.mem_filter.mp hS₁).2.1
        have hsub₂ : S₂ ⊆ T.dualGraph.edgeFinset := (Finset.mem_filter.mp hS₂).2.1
        ext e
        by_cases he : e ∈ T.dualGraph.edgeFinset
        · have hfun := congrFun (congrArg Subtype.val h) ⟨e, he⟩
          dsimp only [toKer] at hfun
          by_cases h1 : e ∈ S₁ <;> by_cases h2 : e ∈ S₂ <;> simp [h1, h2] at hfun ⊢
        · exact ⟨fun h1 => (he (hsub₁ h1)).elim, fun h2 => (he (hsub₂ h2)).elim⟩
      · apply Subtype.ext
        ext ⟨e, he⟩
        dsimp only [toKer, ofKer]
        have hiff : (e ∈ T.dualGraph.edgeFinset.filter (fun e => ∃ h : e ∈ T.dualGraph.edgeFinset, x ⟨e, h⟩ = 1)) ↔
            x ⟨e, he⟩ = 1 :=
          ⟨fun h => (Finset.mem_filter.mp h).2.2, fun h => Finset.mem_filter.mpr ⟨he, he, h⟩⟩
        rw [if_congr hiff rfl rfl]
        generalize x ⟨e, he⟩ = xv
        by_cases h1 : xv = 1
        · simp [h1]
        · have h0 : xv = 0 := by fin_cases xv <;> first | rfl | exact (h1 rfl).elim
          simp [h1, h0]
    rw [← Fintype.card_coe]
    exact Fintype.card_of_bijective hbij
  -- 2. Fiberwise rank-nullity for any `LinearMap` between finite `ZMod 2`-modules:
  have hcard_mul : ∀ {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module (ZMod 2) A]
      [Module (ZMod 2) B] [Fintype A] [Fintype B] (f : A →ₗ[ZMod 2] B),
      Fintype.card (LinearMap.ker f) * Fintype.card (LinearMap.range f) = Fintype.card A := by
    intro A B _ _ _ _ _ _ f
    classical
    let img : Finset B := Finset.univ.image f
    have himg_card : Fintype.card (LinearMap.range f) = img.card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_of_bijective (f := fun b : LinearMap.range f =>
        (⟨b.1, by rcases b.2 with ⟨a, ha⟩; exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩⟩ : img)) ?_
      constructor
      · intro x y h; exact Subtype.ext (Subtype.mk.inj h)
      · rintro ⟨b, hb⟩
        rcases Finset.mem_image.mp hb with ⟨a, _, rfl⟩
        exact ⟨⟨f a, a, rfl⟩, rfl⟩
    have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset A))
      (t := img) (fun a _ => Finset.mem_image_of_mem f (Finset.mem_univ a))
    have hfib : ∀ b ∈ img,
        (Finset.univ.filter (fun a : A => f a = b)).card = Fintype.card (LinearMap.ker f) := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨a₀, _, rfl⟩
      rw [← Fintype.card_coe]
      refine (Fintype.card_of_bijective
        (f := fun k : LinearMap.ker f => (⟨a₀ + k.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [map_add, k.2, add_zero]⟩⟩ :
          ↥(Finset.univ.filter (fun a : A => f a = f a₀)))) ?_).symm
      constructor
      · intro x y h
        have hval : a₀ + x.1 = a₀ + y.1 := congrArg Subtype.val h
        exact Subtype.ext (add_left_cancel hval)
      · rintro ⟨a, ha⟩
        have hfa : f a = f a₀ := (Finset.mem_filter.mp ha).2
        refine ⟨⟨a - a₀, by rw [LinearMap.mem_ker, map_sub, hfa, sub_self]⟩, ?_⟩
        apply Subtype.ext
        exact add_sub_cancel a₀ a
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ] at hsum
    rw [himg_card, mul_comm, ← hsum]
  -- 3. `faceSumMap T` is surjective onto `ZMod 2`, so `|ker (faceSumMap T)| = 2 ^ (|F| - 1)`.
  have hface_range : Fintype.card (LinearMap.range (faceSumMap T)) = 2 := by
    obtain ⟨f₀⟩ := T.nonemptyF
    have hsurj : Function.Surjective (faceSumMap T) := by
      intro c
      fin_cases c
      · exact ⟨0, map_zero _⟩
      · refine ⟨Pi.single f₀ 1, ?_⟩
        simp [faceSumMap]
        rfl
    have hcard_eq : Fintype.card (LinearMap.range (faceSumMap T)) = Fintype.card (ZMod 2) :=
      Fintype.card_of_bijective (f := Subtype.val)
        ⟨Subtype.val_injective, fun c => by rcases hsurj c with ⟨a, ha⟩; exact ⟨⟨c, a, ha⟩, rfl⟩⟩
    rw [hcard_eq, ZMod.card]
  have hface_mul := hcard_mul (faceSumMap T)
  have hface_eq : Fintype.card (LinearMap.ker (faceSumMap T)) * 2 = 2 ^ Fintype.card T.F := by
    calc Fintype.card (LinearMap.ker (faceSumMap T)) * 2
        = Fintype.card (LinearMap.ker (faceSumMap T)) * Fintype.card (LinearMap.range (faceSumMap T)) := by
            rw [hface_range]
      _ = Fintype.card (T.F → ZMod 2) := by convert hface_mul
      _ = 2 ^ Fintype.card T.F := by rw [Fintype.card_fun, ZMod.card]
  have hFpos : 1 ≤ Fintype.card T.F := Fintype.card_pos
  have hVpos : 1 ≤ Fintype.card T.V := Fintype.card_pos
  have hpowF : 2 ^ Fintype.card T.F = 2 ^ (Fintype.card T.F - 1) * 2 := by
    conv_lhs => rw [show Fintype.card T.F = (Fintype.card T.F - 1) + 1 by omega]
    rw [pow_succ]
  have hker_face : Fintype.card (LinearMap.ker (faceSumMap T)) = 2 ^ (Fintype.card T.F - 1) := by
    omega
  -- 4. Apply `hcard_mul` to `dualBdryMap T` and Euler's formula `|V| + |F| = |E| + 2`!
  have hbdry_mul := hcard_mul (dualBdryMap T)
  have hrange_card : Fintype.card (LinearMap.range (dualBdryMap T)) = 2 ^ (Fintype.card T.F - 1) := by
    have heq_sub : LinearMap.range (dualBdryMap T) = LinearMap.ker (faceSumMap T) :=
      range_dualBdryMap_eq_ker T
    have hbij_rk : Fintype.card (LinearMap.range (dualBdryMap T)) =
        Fintype.card (LinearMap.ker (faceSumMap T)) :=
      Fintype.card_of_bijective
        (f := fun y : LinearMap.range (dualBdryMap T) =>
          (⟨y.1, heq_sub ▸ y.2⟩ : LinearMap.ker (faceSumMap T)))
        ⟨fun a b h => Subtype.ext (Subtype.mk.inj h),
         fun y => ⟨⟨y.1, heq_sub.symm ▸ y.2⟩, rfl⟩⟩
    rw [hbij_rk, hker_face]
  have hbdry_eq : Fintype.card (LinearMap.ker (dualBdryMap T)) * 2 ^ (Fintype.card T.F - 1) =
      2 ^ T.dualGraph.edgeFinset.card := by
    calc Fintype.card (LinearMap.ker (dualBdryMap T)) * 2 ^ (Fintype.card T.F - 1)
        = Fintype.card (LinearMap.ker (dualBdryMap T)) * Fintype.card (LinearMap.range (dualBdryMap T)) := by
            rw [hrange_card]
      _ = Fintype.card (↥T.dualGraph.edgeFinset → ZMod 2) := by convert hbdry_mul
      _ = 2 ^ T.dualGraph.edgeFinset.card := by rw [Fintype.card_fun, ZMod.card, Fintype.card_coe]
  -- Dual edges biject 1-to-1 with primal edges (both are 2-to-1 quotients of `T.F × Fin 3` by `oppSpoke`).
  have hedge_eq : T.dualGraph.edgeFinset.card = T.G.edgeFinset.card := by
    have hdual_fib : ∀ e ∈ T.dualGraph.edgeFinset,
        (Finset.univ.filter (fun d : T.F × Fin 3 => T.dualEdgeOfSpoke d = e)).card = 2 := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ t u =>
        rw [SimpleGraph.mem_edgeSet] at he
        rcases he with ⟨j, rfl⟩
        have hset : Finset.univ.filter (fun d : T.F × Fin 3 =>
            T.dualEdgeOfSpoke d = s(t, (T.oppSpoke (t, j)).1)) = {(t, j), T.oppSpoke (t, j)} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          exact dualEdgeOfSpoke_eq_iff T d (t, j)
        rw [hset, Finset.card_pair (oppSpoke_ne_self T (t, j)).symm]
    have hdual_sum := Finset.card_eq_sum_card_fiberwise
      (f := T.dualEdgeOfSpoke) (s := (Finset.univ : Finset (T.F × Fin 3)))
      (t := T.dualGraph.edgeFinset) (fun d _ => dualEdgeOfSpoke_mem_edgeFinset T d)
    rw [Finset.sum_congr rfl hdual_fib, Finset.sum_const, smul_eq_mul] at hdual_sum
    have hprim_mem : ∀ d : T.F × Fin 3, T.primalEdgeOfSpoke d ∈ T.G.edgeFinset := by
      intro ⟨t, j⟩
      rw [SimpleGraph.mem_edgeFinset, FiniteSphericalTriangulation.primalEdgeOfSpoke, SimpleGraph.mem_edgeSet]
      exact T.verts_adj t (j + 1) (j + 2) (by fin_cases j <;> decide)
    have hprim_iff : ∀ d₁ d₂ : T.F × Fin 3,
        T.primalEdgeOfSpoke d₁ = T.primalEdgeOfSpoke d₂ ↔ d₁ = d₂ ∨ d₁ = T.oppSpoke d₂ := by
      intro ⟨t₁, j₁⟩ ⟨t₂, j₂⟩
      simp only [FiniteSphericalTriangulation.primalEdgeOfSpoke, Sym2.eq_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left
          rcases T.oriented_edge_unique h1 h2 with ⟨rfl, rfl⟩; rfl
        · right
          have h1' : T.verts t₁ (j₁ + 1) = T.verts (T.oppSpoke (t₂, j₂)).1 ((T.oppSpoke (t₂, j₂)).2 + 1) := by
            rw [T.oppSpoke_verts_1]; exact h1
          have h2' : T.verts t₁ (j₁ + 2) = T.verts (T.oppSpoke (t₂, j₂)).1 ((T.oppSpoke (t₂, j₂)).2 + 2) := by
            rw [T.oppSpoke_verts_2]; exact h2
          rcases T.oriented_edge_unique h1' h2' with ⟨ht, hj⟩
          exact Prod.ext ht hj
      · rintro (h | h)
        · left; cases h; exact ⟨rfl, rfl⟩
        · right
          have ht := congrArg Prod.fst h
          have hj := congrArg Prod.snd h
          dsimp only at ht hj
          rw [ht, hj, T.oppSpoke_verts_1, T.oppSpoke_verts_2]
          exact ⟨rfl, rfl⟩
    have hprim_fib : ∀ e ∈ T.G.edgeFinset,
        (Finset.univ.filter (fun d : T.F × Fin 3 => T.primalEdgeOfSpoke d = e)).card = 2 := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at he
        rcases T.edge_covered he with ⟨t, j, hu, hv⟩
        have hset : Finset.univ.filter (fun d : T.F × Fin 3 =>
            T.primalEdgeOfSpoke d = s(u, v)) = {(t, j), T.oppSpoke (t, j)} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          rw [← hu, ← hv]
          exact hprim_iff d (t, j)
        rw [hset, Finset.card_pair (oppSpoke_ne_self T (t, j)).symm]
    have hprim_sum := Finset.card_eq_sum_card_fiberwise
      (f := T.primalEdgeOfSpoke) (s := (Finset.univ : Finset (T.F × Fin 3)))
      (t := T.G.edgeFinset) (fun d _ => hprim_mem d)
    rw [Finset.sum_congr rfl hprim_fib, Finset.sum_const, smul_eq_mul] at hprim_sum
    omega
  have heuler : T.dualGraph.edgeFinset.card =
      (Fintype.card T.V - 1) + (Fintype.card T.F - 1) := by
    have := T.euler_sphere; omega
  rw [heuler, pow_add] at hbdry_eq
  have hposF : 0 < 2 ^ (Fintype.card T.F - 1) := by positivity
  have hker_bdry : Fintype.card (LinearMap.ker (dualBdryMap T)) = 2 ^ (Fintype.card T.V - 1) :=
    Nat.eq_of_mul_eq_mul_right hposF hbdry_eq
  rw [hcard_ker, hker_bdry]

/-- **Lemma 2.2 (`lem:even-subgraph`), fiber count**: each even dual subgraph `S` corresponds
to exactly two 2-colorings of `T.V` (related by global color swap). -/
theorem even_subgraph_fiber_card (T : FiniteSphericalTriangulation)
    (S : Finset (Sym2 T.F)) (hS : S ∈ T.evenDualSubgraphs) :
    (Finset.univ.filter (fun ω : T.V → Bool => T.occupiedDualEdges ω = S)).card = 2 := by
  have hne_flip : ∀ ω : T.V → Bool, ω ≠ flipConfig ω := by
    intro ω h
    obtain ⟨v₀⟩ := T.nonemptyV
    have hv := congrFun h v₀
    cases h1 : ω v₀ <;> simp [flipConfig, h1] at hv
  have hfib_img : ∀ ω₀ : T.V → Bool,
      (Finset.univ.filter (fun ω : T.V → Bool => T.occupiedDualEdges ω = T.occupiedDualEdges ω₀)).card = 2 := by
    intro ω₀
    have hset : Finset.univ.filter (fun ω : T.V → Bool =>
        T.occupiedDualEdges ω = T.occupiedDualEdges ω₀) = {ω₀, flipConfig ω₀} := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, occupiedDualEdges_eq_iff]
    rw [hset, Finset.card_pair (hne_flip ω₀)]
  let img := (Finset.univ : Finset (T.V → Bool)).image T.occupiedDualEdges
  have himg_sub : img ⊆ T.evenDualSubgraphs := by
    intro S' hS'
    rcases Finset.mem_image.mp hS' with ⟨ω, _, rfl⟩
    exact occupiedDualEdges_mem_evenDualSubgraphs T ω
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := T.occupiedDualEdges) (s := Finset.univ) (t := img)
    (fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ ω))
  have hsum2 : ∑ S' ∈ img, (Finset.univ.filter (fun ω : T.V → Bool => T.occupiedDualEdges ω = S')).card =
      2 * img.card := by
    have hpt : ∀ S' ∈ img,
        (Finset.univ.filter (fun ω : T.V → Bool => T.occupiedDualEdges ω = S')).card = 2 := by
      intro S' hS'
      rcases Finset.mem_image.mp hS' with ⟨ω₀, _, rfl⟩
      exact hfib_img ω₀
    rw [Finset.sum_congr rfl hpt]
    simp [mul_comm]
  rw [hsum2, Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at hsum
  have hVpos : 1 ≤ Fintype.card T.V := Fintype.card_pos
  have hpow : 2 ^ Fintype.card T.V = 2 * 2 ^ (Fintype.card T.V - 1) := by
    conv_lhs => rw [show Fintype.card T.V = (Fintype.card T.V - 1) + 1 by omega]
    rw [pow_succ']
  have himg_card : img.card = 2 ^ (Fintype.card T.V - 1) := by omega
  have himg_eq : img = T.evenDualSubgraphs :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [evenDualSubgraphs_card, himg_card])
  rw [← himg_eq] at hS
  rcases Finset.mem_image.mp hS with ⟨ω₀, _, rfl⟩
  exact hfib_img ω₀

/-- **Lemma 2.2 (`lem:even-subgraph`), uniform distribution law**: the expectation of any
functional `f` of `E_occ(ω)` under fair 2-coloring equals the uniform average of `f` over
`T.evenDualSubgraphs`. -/
theorem even_subgraph_uniform_law (T : FiniteSphericalTriangulation)
    (f : Finset (Sym2 T.F) → ℝ) :
    (1 / (2 ^ Fintype.card T.V : ℝ)) * ∑ ω : T.V → Bool, f (T.occupiedDualEdges ω) =
      (1 / (T.evenDualSubgraphs.card : ℝ)) * ∑ S ∈ T.evenDualSubgraphs, f S := by
  have hsum := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (T.V → Bool))) (t := T.evenDualSubgraphs)
    (g := T.occupiedDualEdges) (f := fun ω => f (T.occupiedDualEdges ω))
    (fun ω _ => occupiedDualEdges_mem_evenDualSubgraphs T ω)
  have hfib : ∑ S ∈ T.evenDualSubgraphs,
      ∑ ω ∈ Finset.univ.filter (fun ω : T.V → Bool => T.occupiedDualEdges ω = S),
        f (T.occupiedDualEdges ω) =
      2 * ∑ S ∈ T.evenDualSubgraphs, f S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hconst : ∀ ω ∈ Finset.univ.filter (fun ω : T.V → Bool => T.occupiedDualEdges ω = S),
        f (T.occupiedDualEdges ω) = f S := fun ω hω => by rw [(Finset.mem_filter.mp hω).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, even_subgraph_fiber_card T S hS]
    simp [nsmul_eq_mul]
  rw [← hsum, hfib, evenDualSubgraphs_card T]
  have hVpos : 1 ≤ Fintype.card T.V := Fintype.card_pos
  have hpow : (2 ^ Fintype.card T.V : ℝ) = 2 * (2 ^ (Fintype.card T.V - 1) : ℝ) := by
    have hnat : 2 ^ Fintype.card T.V = 2 * 2 ^ (Fintype.card T.V - 1) := by
      conv_lhs => rw [show Fintype.card T.V = (Fintype.card T.V - 1) + 1 by omega, pow_succ']
    exact_mod_cast hnat
  have hne : (2 ^ (Fintype.card T.V - 1) : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_pow, Nat.cast_ofNat, hpow]
  field_simp [hne]

/-! ### Part 2: Two-Defect Subgraphs and Lemma 2.3 (`lem:two-defect`) -/

def IsTwoDefectMid (T : FiniteSphericalTriangulation) (d₁ d₂ : T.F × Fin 3)
    (M : Finset (Sym2 T.F)) : Prop :=
  M ⊆ T.dualGraph.edgeFinset ∧
    ∀ t : T.F,
      Even (Finset.univ.filter (fun j : Fin 3 =>
        let inM := T.dualEdgeOfSpoke (t, j) ∈ M
        let flip1 := ((t, j) = d₁)
        let flip2 := ((t, j) = d₂)
        xor (xor inM flip1) flip2)).card

instance instDecidableIsTwoDefectMid (T : FiniteSphericalTriangulation)
    (d₁ d₂ : T.F × Fin 3) (M : Finset (Sym2 T.F)) : Decidable (IsTwoDefectMid T d₁ d₂ M) := by
  unfold IsTwoDefectMid
  infer_instance

def twoDefectSubgraphs (T : FiniteSphericalTriangulation) (d₁ d₂ : T.F × Fin 3) :
    Finset (Finset (Sym2 T.F)) :=
  T.dualGraph.edgeFinset.powerset.filter (IsTwoDefectMid T d₁ d₂)

def IsCircuitOfDefect (T : FiniteSphericalTriangulation) (d₁ d₂ : T.F × Fin 3)
    (M L : Finset (Sym2 T.F)) : Prop :=
  T.IsSimpleDualCircuit L ∧ L ⊆ M ∧
    T.dualEdgeOfSpoke d₁ ∉ L ∧ T.dualEdgeOfSpoke d₂ ∉ L

noncomputable def numCircuitsOfDefect (T : FiniteSphericalTriangulation)
    (d₁ d₂ : T.F × Fin 3) (M : Finset (Sym2 T.F)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun L : Finset (Sym2 T.F) =>
    IsCircuitOfDefect T d₁ d₂ M L)).card

/-- Indicator vector of a dual edge set `M ⊆ E(Γ_sph)` in `ZMod 2`. -/
def edgeInd (T : FiniteSphericalTriangulation) (M : Finset (Sym2 T.F)) :
    ↥T.dualGraph.edgeFinset → ZMod 2 :=
  fun e => if e.1 ∈ M then 1 else 0

/-- `IsTwoDefectMid T d₁ d₂ M` characterized by `dualBdryMap T (edgeInd T M) = Pi.single d₁.1 1 + Pi.single d₂.1 1`! -/
lemma isTwoDefectMid_iff_bdry (T : FiniteSphericalTriangulation)
    {d₁ d₂ : T.F × Fin 3} (hne : d₁ ≠ d₂) {M : Finset (Sym2 T.F)}
    (hsub : M ⊆ T.dualGraph.edgeFinset) :
    IsTwoDefectMid T d₁ d₂ M ↔
      dualBdryMap T (edgeInd T M) = Pi.single d₁.1 (1 : ZMod 2) + Pi.single d₂.1 1 := by
  have hmod2 : ∀ (P : Fin 3 → Prop) [DecidablePred P],
      Even (Finset.univ.filter P).card ↔ (∑ j : Fin 3, if P j then (1 : ZMod 2) else 0) = 0 := by
    intro P _
    have hcast : ((Finset.univ.filter P).card : ZMod 2) = ∑ j : Fin 3, if P j then (1 : ZMod 2) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [← hcast, ZMod.natCast_eq_zero_iff, Nat.even_iff]
    omega
  have hxor : ∀ (a b c : Bool),
      (if xor (xor a b) c then (1 : ZMod 2) else 0) =
        (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by
    decide
  unfold IsTwoDefectMid
  simp only [hsub, true_and]
  rw [funext_iff]
  refine forall_congr' fun t => ?_
  change Even (Finset.univ.filter (fun j : Fin 3 =>
    xor (xor (decide (T.dualEdgeOfSpoke (t, j) ∈ M)) (decide ((t, j) = d₁)))
      (decide ((t, j) = d₂)) = true)).card ↔ _
  rw [hmod2]
  simp only [dualBdryMap, LinearMap.coe_mk, AddHom.coe_mk, edgeInd, Pi.add_apply]
  have hsum :
      (∑ j : Fin 3, if xor (xor (decide (T.dualEdgeOfSpoke (t, j) ∈ M)) (decide ((t, j) = d₁)))
          (decide ((t, j) = d₂)) then (1 : ZMod 2) else 0) =
      (∑ j : Fin 3, if T.dualEdgeOfSpoke (t, j) ∈ M then (1 : ZMod 2) else 0) +
      Pi.single (M := fun _ => ZMod 2) d₁.1 1 t + Pi.single (M := fun _ => ZMod 2) d₂.1 1 t := by
    have hpt : ∀ j : Fin 3,
        (if xor (xor (decide (T.dualEdgeOfSpoke (t, j) ∈ M)) (decide ((t, j) = d₁)))
            (decide ((t, j) = d₂)) then (1 : ZMod 2) else 0) =
        (if T.dualEdgeOfSpoke (t, j) ∈ M then (1 : ZMod 2) else 0) +
        (if (t, j) = d₁ then (1 : ZMod 2) else 0) +
        (if (t, j) = d₂ then (1 : ZMod 2) else 0) := by
      intro j
      have h1 := hxor (decide (T.dualEdgeOfSpoke (t, j) ∈ M)) (decide ((t, j) = d₁)) (decide ((t, j) = d₂))
      simpa using h1
    simp_rw [hpt, Finset.sum_add_distrib]
    have hd : ∀ (d : T.F × Fin 3),
        (∑ j : Fin 3, if (t, j) = d then (1 : ZMod 2) else 0) = Pi.single (M := fun _ => ZMod 2) d.1 1 t := by
      intro ⟨f, j₀⟩
      by_cases htf : t = f
      · subst htf; simp [Pi.single_apply]
      · simp [Pi.single_apply, htf]
    rw [hd d₁, hd d₂]
  have hgoal : (∑ j : Fin 3, if xor (xor (decide (T.dualEdgeOfSpoke (t, j) ∈ M)) (decide ((t, j) = d₁)))
      (decide ((t, j) = d₂)) then (1 : ZMod 2) else 0) = 0 ↔
      (∑ j : Fin 3, if T.dualEdgeOfSpoke (t, j) ∈ M then (1 : ZMod 2) else 0) =
        Pi.single (M := fun _ => ZMod 2) d₁.1 1 t + Pi.single (M := fun _ => ZMod 2) d₂.1 1 t := by
    rw [hsum]
    exact (by decide : ∀ A B C : ZMod 2, A + B + C = 0 ↔ A = B + C) _ _ _
  simpa using hgoal

/-- `IsEvenDualSubgraph S` characterized by `dualBdryMap T (edgeInd T S) = 0`. -/
private lemma isEvenDualSubgraph_iff_bdry (T : FiniteSphericalTriangulation)
    {S : Finset (Sym2 T.F)} (hsub : S ⊆ T.dualGraph.edgeFinset) :
    T.IsEvenDualSubgraph S ↔ dualBdryMap T (edgeInd T S) = 0 := by
  have hmod2 : ∀ (P : Fin 3 → Prop) [DecidablePred P],
      Even (Finset.univ.filter P).card ↔ (∑ j : Fin 3, if P j then (1 : ZMod 2) else 0) = 0 := by
    intro P _
    have hcast : ((Finset.univ.filter P).card : ZMod 2) = ∑ j : Fin 3, if P j then (1 : ZMod 2) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [← hcast, ZMod.natCast_eq_zero_iff, Nat.even_iff]
    omega
  unfold IsEvenDualSubgraph
  simp only [hsub, true_and]
  rw [funext_iff]
  refine forall_congr' fun t => ?_
  change Even (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (t, j) ∈ S)).card ↔ _
  rw [hmod2]
  simp only [dualBdryMap, LinearMap.coe_mk, AddHom.coe_mk, edgeInd, Pi.zero_apply]

/-- Symmetric difference `symmDiff M P` corresponds to adding `edgeInd T P` in `ZMod 2`. -/
private lemma edgeInd_symmDiff (T : FiniteSphericalTriangulation) (M P : Finset (Sym2 T.F)) :
    edgeInd T (symmDiff M P) = edgeInd T M + edgeInd T P := by
  ext ⟨e, he⟩
  simp only [edgeInd, Pi.add_apply, Finset.mem_symmDiff]
  by_cases h1 : e ∈ M <;> by_cases h2 : e ∈ P <;> simp [h1, h2] <;> decide

/-- Edge set of a dual walk in `T.dualGraph` (toggling each step edge via `symmDiff`) has
boundary `Pi.single u 1 + Pi.single v 1`. -/
private lemma exists_path_edgeSet_avoiding (T : FiniteSphericalTriangulation)
    {L : Finset (Sym2 T.F)} {u v : T.F}
    (hu : ¬ T.vertexOnDualSet L u) (hv : ¬ T.vertexOnDualSet L v)
    (hreach : (T.dualGraph.induce {w : T.F | ¬ T.vertexOnDualSet L w}).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    ∃ P : Finset (Sym2 T.F), P ⊆ T.dualGraph.edgeFinset ∧ Disjoint P L ∧
      dualBdryMap T (edgeInd T P) = Pi.single u (1 : ZMod 2) + Pi.single v 1 := by
  suffices ∀ (a b : {w : T.F | ¬ T.vertexOnDualSet L w}),
      (T.dualGraph.induce {w : T.F | ¬ T.vertexOnDualSet L w}).Walk a b →
      ∃ P : Finset (Sym2 T.F), P ⊆ T.dualGraph.edgeFinset ∧ Disjoint P L ∧
        dualBdryMap T (edgeInd T P) = Pi.single a.1 (1 : ZMod 2) + Pi.single b.1 1 by
    obtain ⟨p⟩ := hreach
    exact this ⟨u, hu⟩ ⟨v, hv⟩ p
  intro a b p
  induction p with
  | nil =>
    refine ⟨∅, Finset.empty_subset _, Finset.disjoint_empty_left L, ?_⟩
    ext f
    simp only [dualBdryMap, LinearMap.coe_mk, AddHom.coe_mk, edgeInd, Finset.notMem_empty,
      ↓reduceIte, Finset.sum_const_zero, Pi.add_apply]
    exact ((by decide : ∀ c : ZMod 2, c + c = 0) _).symm
  | @cons a b c hab _ ih =>
    rcases ih with ⟨P, hPsub, hPdisj, hPbdry⟩
    rcases hab with ⟨j, hj⟩
    let e : Sym2 T.F := T.dualEdgeOfSpoke (a.1, j)
    have he_mem : e ∈ T.dualGraph.edgeFinset := dualEdgeOfSpoke_mem_edgeFinset T (a.1, j)
    have he_notL : e ∉ L := fun h => a.2 ⟨j, h⟩
    have hP'_sub : symmDiff {e} P ⊆ T.dualGraph.edgeFinset := by
      intro x hx
      rcases Finset.mem_symmDiff.mp hx with ⟨hx1, _⟩ | ⟨hx2, _⟩
      · simp at hx1; subst hx1; exact he_mem
      · exact hPsub hx2
    have hP'_disj : Disjoint (symmDiff {e} P) L := by
      rw [Finset.disjoint_left]
      intro x hx hxL
      rcases Finset.mem_symmDiff.mp hx with ⟨hx1, _⟩ | ⟨hx2, _⟩
      · simp at hx1; subst hx1; exact he_notL hxL
      · exact Finset.disjoint_left.mp hPdisj hx2 hxL
    refine ⟨symmDiff {e} P, hP'_sub, hP'_disj, ?_⟩
    rw [edgeInd_symmDiff, map_add, hPbdry]
    have hind_single : edgeInd T {e} =
        Pi.single ⟨e, he_mem⟩ (1 : ZMod 2) := by
      ext ⟨x, hx⟩
      simp only [edgeInd, Finset.mem_singleton, Pi.single_apply, Subtype.mk.injEq]
    rw [hind_single, dualBdryMap_single T (a.1, j)]
    have hb_eq : (T.oppSpoke (a.1, j)).1 = b.1 := hj
    rw [hb_eq]
    ext f
    simp only [Pi.add_apply]
    have hself : ∀ r : ZMod 2, r + r = 0 := by decide
    have hcomm : Pi.single (M := fun _ => ZMod 2) a.1 1 f + Pi.single (M := fun _ => ZMod 2) b.1 1 f +
        (Pi.single (M := fun _ => ZMod 2) b.1 1 f + Pi.single (M := fun _ => ZMod 2) c.1 1 f) =
        Pi.single (M := fun _ => ZMod 2) a.1 1 f + Pi.single (M := fun _ => ZMod 2) c.1 1 f +
        (Pi.single (M := fun _ => ZMod 2) b.1 1 f + Pi.single (M := fun _ => ZMod 2) b.1 1 f) := by ring
    rw [hcomm, hself, add_zero]

/-- Toggling a fixed path between `d₁.1` and `d₂.1` bijects `evenDualSubgraphs` with
`twoDefectSubgraphs T d₁ d₂`. -/
theorem card_twoDefectSubgraphs_eq (T : FiniteSphericalTriangulation)
    (d₁ d₂ : T.F × Fin 3) (hne : d₁ ≠ d₂) :
    (twoDefectSubgraphs T d₁ d₂).card = T.evenDualSubgraphs.card := by
  have hpair_mem : Pi.single d₁.1 (1 : ZMod 2) + Pi.single d₂.1 1 ∈
      LinearMap.range (dualBdryMap T) := by
    rw [range_dualBdryMap_eq_ker T, LinearMap.mem_ker]
    simp only [faceSumMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Finset.sum_add_distrib]
    simp [Pi.single_apply]
    exact (by decide : (1 : ZMod 2) + 1 = 0)
  rcases hpair_mem with ⟨x₀, hx₀⟩
  let P : Finset (Sym2 T.F) :=
    T.dualGraph.edgeFinset.filter (fun e => ∃ h : e ∈ T.dualGraph.edgeFinset, x₀ ⟨e, h⟩ = 1)
  have hPsub : P ⊆ T.dualGraph.edgeFinset := Finset.filter_subset _ _
  have hPind : edgeInd T P = x₀ := by
    ext ⟨e, he⟩
    simp only [edgeInd]
    have hiff : e ∈ P ↔ x₀ ⟨e, he⟩ = 1 :=
      ⟨fun h => (Finset.mem_filter.mp h).2.2, fun h => Finset.mem_filter.mpr ⟨he, he, h⟩⟩
    rw [if_congr hiff rfl rfl]
    generalize x₀ ⟨e, he⟩ = xv
    by_cases h1 : xv = 1
    · simp [h1]
    · have h0 : xv = 0 := by fin_cases xv <;> first | rfl | exact (h1 rfl).elim
      simp [h1, h0]
  have hPbdry : dualBdryMap T (edgeInd T P) = Pi.single d₁.1 (1 : ZMod 2) + Pi.single d₂.1 1 := by
    rw [hPind, hx₀]
  refine Finset.card_bij (fun M _ => symmDiff M P) ?_ ?_ ?_
  · intro M hM
    have hMsub : M ⊆ T.dualGraph.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1
    have hMdef : IsTwoDefectMid T d₁ d₂ M := (Finset.mem_filter.mp hM).2
    have hsub' : symmDiff M P ⊆ T.dualGraph.edgeFinset := fun e he => by
      rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hMsub h1
      · exact hPsub h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub', ?_⟩
    rw [isEvenDualSubgraph_iff_bdry T hsub', edgeInd_symmDiff, map_add,
      (isTwoDefectMid_iff_bdry T hne hMsub).mp hMdef, hPbdry]
    ext f
    simp only [Pi.add_apply, Pi.zero_apply]
    exact (by decide : ∀ c : ZMod 2, c + c = 0) _
  · intro M₁ _ M₂ _ h
    have := congrArg (fun X => symmDiff X P) h
    simpa [symmDiff_assoc, symmDiff_self] using this
  · intro S hS
    have hSsub : S ⊆ T.dualGraph.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hSeven : T.IsEvenDualSubgraph S := (Finset.mem_filter.mp hS).2
    have hsub' : symmDiff S P ⊆ T.dualGraph.edgeFinset := fun e he => by
      rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hSsub h1
      · exact hPsub h2
    refine ⟨symmDiff S P, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub', ?_⟩,
      by simp [symmDiff_assoc, symmDiff_self]⟩
    rw [isTwoDefectMid_iff_bdry T hne hsub', edgeInd_symmDiff, map_add,
      (isEvenDualSubgraph_iff_bdry T hSsub).mp hSeven, zero_add, hPbdry]

/-- Per-circuit identity (eq. (2.1)): for every simple dual circuit `L`, the number of
`(d₁, d₂)`-defect subgraphs containing `L` as a circuit equals the number of even subgraphs
containing `L` when `d₁, d₂` lie in the same component of `Γ_sph \ L`, and `0` otherwise. -/
theorem twoDefect_per_circuit_card (T : FiniteSphericalTriangulation)
    (d₁ d₂ : T.F × Fin 3) (hne : d₁ ≠ d₂) (L : Finset (Sym2 T.F))
    (hL : T.IsSimpleDualCircuit L) :
    ((twoDefectSubgraphs T d₁ d₂).filter (fun M => IsCircuitOfDefect T d₁ d₂ M L)).card =
      if T.spokeInSameComp L d₁ d₂ then
        (T.evenDualSubgraphs.filter (fun S => L ⊆ S)).card
      else 0 := by
  by_cases hcomp : T.spokeInSameComp L d₁ d₂
  · -- Case 1: `d₁, d₂` lie in the same component of `Γ_sph \ L`.
    -- Construct a toggling set `P ⊆ E(Γ_sph)` DISJOINT from `L` with
    -- `dualBdryMap T (edgeInd T P) = Pi.single d₁.1 1 + Pi.single d₂.1 1`!
    rw [if_pos hcomp]
    have hexP : ∃ P : Finset (Sym2 T.F), P ⊆ T.dualGraph.edgeFinset ∧ Disjoint P L ∧
        dualBdryMap T (edgeInd T P) = Pi.single d₁.1 (1 : ZMod 2) + Pi.single d₂.1 1 := by
      rcases hcomp with ⟨hd₁L, hd₂L, heq | ⟨u₁, u₂, hu₁, hu₂, h1u, h2u, hreach⟩⟩
      · -- Same unoccupied dual edge: since `d₁ ≠ d₂`, `d₂ = oppSpoke d₁`!
        have hd₂_eq : d₁ = T.oppSpoke d₂ := ((dualEdgeOfSpoke_eq_iff T d₁ d₂).mp heq).resolve_left hne
        let e := T.dualEdgeOfSpoke d₂
        refine ⟨{e}, Finset.singleton_subset_iff.mpr (dualEdgeOfSpoke_mem_edgeFinset T d₂),
          Finset.disjoint_singleton_left.mpr hd₂L, ?_⟩
        have hind : edgeInd T {e} = Pi.single ⟨e, dualEdgeOfSpoke_mem_edgeFinset T d₂⟩ (1 : ZMod 2) := by
          ext ⟨x, hx⟩; simp only [edgeInd, Finset.mem_singleton, Pi.single_apply, Subtype.mk.injEq]
        rw [hind, dualBdryMap_single T d₂, hd₂_eq, add_comm]
      · -- Path `γ` in `Γ_sph \ V(L)` from `u₁` to `u₂`, plus optional single edges `e₁`, `e₂`!
        rcases exists_path_edgeSet_avoiding T hu₁ hu₂ hreach with ⟨P₀, hP₀sub, hP₀disj, hP₀bdry⟩
        let E₁ : Finset (Sym2 T.F) := if u₁ = d₁.1 then ∅ else {T.dualEdgeOfSpoke d₁}
        let E₂ : Finset (Sym2 T.F) := if u₂ = d₂.1 then ∅ else {T.dualEdgeOfSpoke d₂}
        have hE : ∀ (d : T.F × Fin 3) (u : T.F), T.dualEdgeOfSpoke d ∉ L →
            (u = d.1 ∨ u = (T.oppSpoke d).1) →
            (if u = d.1 then (∅ : Finset (Sym2 T.F)) else {T.dualEdgeOfSpoke d}) ⊆ T.dualGraph.edgeFinset ∧
            Disjoint (if u = d.1 then (∅ : Finset (Sym2 T.F)) else {T.dualEdgeOfSpoke d}) L ∧
            dualBdryMap T (edgeInd T (if u = d.1 then (∅ : Finset (Sym2 T.F)) else {T.dualEdgeOfSpoke d})) =
              Pi.single d.1 (1 : ZMod 2) + Pi.single u 1 := by
          intro d u hdL hu_or
          by_cases hud : u = d.1
          · simp only [hud, ↓reduceIte]
            refine ⟨Finset.empty_subset _, Finset.disjoint_empty_left L, ?_⟩
            ext f
            simp only [dualBdryMap, LinearMap.coe_mk, AddHom.coe_mk, edgeInd, Finset.notMem_empty,
              ↓reduceIte, Finset.sum_const_zero, Pi.add_apply]
            exact ((by decide : ∀ c : ZMod 2, c + c = 0) _).symm
          · simp only [hud, ↓reduceIte]
            have huo : u = (T.oppSpoke d).1 := hu_or.resolve_left hud
            refine ⟨Finset.singleton_subset_iff.mpr (dualEdgeOfSpoke_mem_edgeFinset T d),
              Finset.disjoint_singleton_left.mpr hdL, ?_⟩
            have hind : edgeInd T {T.dualEdgeOfSpoke d} =
                Pi.single ⟨T.dualEdgeOfSpoke d, dualEdgeOfSpoke_mem_edgeFinset T d⟩ (1 : ZMod 2) := by
              ext ⟨x, hx⟩; simp only [edgeInd, Finset.mem_singleton, Pi.single_apply, Subtype.mk.injEq]
            rw [hind, dualBdryMap_single T d, huo]
        have h1 := hE d₁ u₁ hd₁L h1u
        have h2 := hE d₂ u₂ hd₂L h2u
        refine ⟨symmDiff (symmDiff E₁ P₀) E₂, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_symmDiff.mp hx with ⟨hx1, _⟩ | ⟨hx2, _⟩
          · rcases Finset.mem_symmDiff.mp hx1 with ⟨ha, _⟩ | ⟨hb, _⟩
            · exact h1.1 ha
            · exact hP₀sub hb
          · exact h2.1 hx2
        · rw [Finset.disjoint_left]
          intro x hx hxL
          rcases Finset.mem_symmDiff.mp hx with ⟨hx1, _⟩ | ⟨hx2, _⟩
          · rcases Finset.mem_symmDiff.mp hx1 with ⟨ha, _⟩ | ⟨hb, _⟩
            · exact Finset.disjoint_left.mp h1.2.1 ha hxL
            · exact Finset.disjoint_left.mp hP₀disj hb hxL
          · exact Finset.disjoint_left.mp h2.2.1 hx2 hxL
        · rw [edgeInd_symmDiff, edgeInd_symmDiff, map_add, map_add, h1.2.2, hP₀bdry, h2.2.2]
          ext f; simp only [Pi.add_apply]
          have hself : ∀ r : ZMod 2, r + r = 0 := by decide
          have hre : Pi.single (M := fun _ => ZMod 2) d₁.1 1 f + Pi.single (M := fun _ => ZMod 2) u₁ 1 f +
              (Pi.single (M := fun _ => ZMod 2) u₁ 1 f + Pi.single (M := fun _ => ZMod 2) u₂ 1 f) +
              (Pi.single (M := fun _ => ZMod 2) d₂.1 1 f + Pi.single (M := fun _ => ZMod 2) u₂ 1 f) =
              Pi.single (M := fun _ => ZMod 2) d₁.1 1 f + Pi.single (M := fun _ => ZMod 2) d₂.1 1 f +
              (Pi.single (M := fun _ => ZMod 2) u₁ 1 f + Pi.single (M := fun _ => ZMod 2) u₁ 1 f) +
              (Pi.single (M := fun _ => ZMod 2) u₂ 1 f + Pi.single (M := fun _ => ZMod 2) u₂ 1 f) := by ring
          rw [hre, hself, hself, add_zero, add_zero]
    rcases hexP with ⟨P, hPsub, hPdisj, hPbdry⟩
    have hLsub_symm : ∀ X : Finset (Sym2 T.F), L ⊆ symmDiff X P ↔ L ⊆ X := by
      intro X
      constructor
      · intro h e heL
        have hmem := h heL
        have heP : e ∉ P := Finset.disjoint_right.mp hPdisj heL
        rcases Finset.mem_symmDiff.mp hmem with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact h1
        · exact (heP h2).elim
      · intro h e heL
        exact Finset.mem_symmDiff.mpr (Or.inl ⟨h heL, Finset.disjoint_right.mp hPdisj heL⟩)
    refine Finset.card_bij (fun M _ => symmDiff M P) ?_ ?_ ?_
    · intro M hM
      rw [Finset.mem_filter] at hM
      have hMsub : M ⊆ T.dualGraph.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hM.1).1
      have hMdef : IsTwoDefectMid T d₁ d₂ M := (Finset.mem_filter.mp hM.1).2
      have hsub' : symmDiff M P ⊆ T.dualGraph.edgeFinset := fun e he => by
        rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hMsub h1
        · exact hPsub h2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub', ?_⟩,
        (hLsub_symm M).mpr hM.2.2.1⟩
      rw [isEvenDualSubgraph_iff_bdry T hsub', edgeInd_symmDiff, map_add,
        (isTwoDefectMid_iff_bdry T hne hMsub).mp hMdef, hPbdry]
      ext f
      simp only [Pi.add_apply, Pi.zero_apply]
      exact (by decide : ∀ c : ZMod 2, c + c = 0) _
    · intro M₁ _ M₂ _ h
      have := congrArg (fun X => symmDiff X P) h
      simpa [symmDiff_assoc] using this
    · intro S hS
      rw [Finset.mem_filter] at hS
      have hSsub : S ⊆ T.dualGraph.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hS.1).1
      have hSeven : T.IsEvenDualSubgraph S := (Finset.mem_filter.mp hS.1).2
      have hsub' : symmDiff S P ⊆ T.dualGraph.edgeFinset := fun e he => by
        rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hSsub h1
        · exact hPsub h2
      refine ⟨symmDiff S P, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub', ?_⟩,
        ⟨hL, (hLsub_symm S).mpr hS.2, hcomp.1, hcomp.2.1⟩⟩,
        by simp [symmDiff_assoc]⟩
      rw [isTwoDefectMid_iff_bdry T hne hsub', edgeInd_symmDiff, map_add,
        (isEvenDualSubgraph_iff_bdry T hSsub).mp hSeven, zero_add, hPbdry]
  · -- Case 2: `¬ T.spokeInSameComp L d₁ d₂`: show NO `M` exists by handshaking mod 2 on `C₁`!
    rw [if_neg hcomp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro M hM hcirc
    rcases hcirc with ⟨_, hLM, hd₁L, hd₂L⟩
    have hMsub : M ⊆ T.dualGraph.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1
    have hMdef : IsTwoDefectMid T d₁ d₂ M := (Finset.mem_filter.mp hM).2
    have he_ne : T.dualEdgeOfSpoke d₁ ≠ T.dualEdgeOfSpoke d₂ :=
      fun heq => hcomp ⟨hd₁L, hd₂L, Or.inl heq⟩
    let M' : Finset (Sym2 T.F) := M \ L
    have hM'sub : M' ⊆ T.dualGraph.edgeFinset := Finset.Subset.trans Finset.sdiff_subset hMsub
    have hM'_bdry : dualBdryMap T (edgeInd T M') = Pi.single d₁.1 (1 : ZMod 2) + Pi.single d₂.1 1 := by
      have hL_even : T.IsEvenDualSubgraph L := ⟨hL.1, fun t => by
        rcases hL.2.2.1 t with h | h
        · rw [h]; exact ⟨0, rfl⟩
        · rw [h]; exact ⟨1, rfl⟩⟩
      have hMsymm : M' = symmDiff M L := by
        ext e; simp only [M', Finset.mem_sdiff, Finset.mem_symmDiff]
        exact ⟨fun h => Or.inl h, fun h => h.resolve_right (fun ⟨heL, heM⟩ => heM (hLM heL))⟩
      rw [hMsymm, edgeInd_symmDiff, map_add,
        (isTwoDefectMid_iff_bdry T hne hMsub).mp hMdef,
        (isEvenDualSubgraph_iff_bdry T hL.1).mp hL_even, add_zero]
    have hL_spoke : ∀ (t : T.F) (j : Fin 3), T.vertexOnDualSet L t → T.dualEdgeOfSpoke (t, j) ∉ L →
        (T.dualEdgeOfSpoke (t, j) ∈ M' ↔ (t, j) = d₁ ∨ (t, j) = d₂) := by
      intro t j htL hjL
      have hdeg2 : (Finset.univ.filter fun k : Fin 3 => T.dualEdgeOfSpoke (t, k) ∈ L).card = 2 := by
        rcases hL.2.2.1 t with h0 | h2
        · exfalso
          rcases htL with ⟨k, hk⟩
          have : 0 < (Finset.univ.filter fun k : Fin 3 => T.dualEdgeOfSpoke (t, k) ∈ L).card :=
            Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
          omega
        · exact h2
      have hother : ∀ k : Fin 3, k ≠ j → T.dualEdgeOfSpoke (t, k) ∈ L := by
        intro k hkj
        by_contra hkL
        have hsub_s : (Finset.univ.filter fun i : Fin 3 => T.dualEdgeOfSpoke (t, i) ∈ L) ⊆
            Finset.univ \ {j, k} := by
          intro i hi
          have hiL := (Finset.mem_filter.mp hi).2
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            true_and, not_or]
          exact ⟨fun h => hjL (h ▸ hiL), fun h => hkL (h ▸ hiL)⟩
        have hcard_le := Finset.card_le_card hsub_s
        have hpair : ({j, k} : Finset (Fin 3)).card = 2 := Finset.card_pair hkj.symm
        have hsdiff : (Finset.univ \ ({j, k} : Finset (Fin 3))).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hpair]
        omega
      have hnotd : ∀ k : Fin 3, k ≠ j → (t, k) ≠ d₁ ∧ (t, k) ≠ d₂ := by
        intro k hkj
        have hkL := hother k hkj
        exact ⟨fun h => hd₁L (h ▸ hkL), fun h => hd₂L (h ▸ hkL)⟩
      have hev := hMdef.2 t
      have hcard_t :
          (Finset.univ.filter fun k : Fin 3 =>
            xor (xor (decide (T.dualEdgeOfSpoke (t, k) ∈ M)) (decide ((t, k) = d₁)))
              (decide ((t, k) = d₂))).card =
          2 + (if xor (xor (decide (T.dualEdgeOfSpoke (t, j) ∈ M)) (decide ((t, j) = d₁)))
              (decide ((t, j) = d₂)) then 1 else 0) := by
        have hsplit : Finset.univ = ({j, j + 1, j + 2} : Finset (Fin 3)) := by
          fin_cases j <;> decide
        have hj1 : j + 1 ≠ j := by fin_cases j <;> decide
        have hj2 : j + 2 ≠ j := by fin_cases j <;> decide
        have h12 : j + 1 ≠ j + 2 := by fin_cases j <;> decide
        have hM1 : T.dualEdgeOfSpoke (t, j + 1) ∈ M := hLM (hother (j + 1) hj1)
        have hM2 : T.dualEdgeOfSpoke (t, j + 2) ∈ M := hLM (hother (j + 2) hj2)
        have hd1 := hnotd (j + 1) hj1
        have hd2 := hnotd (j + 2) hj2
        rw [Finset.card_filter, hsplit]
        rw [Finset.sum_insert (by simp [hj1.symm, hj2.symm]),
            Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
        simp [hM1, hM2, hd1.1, hd1.2, hd2.1, hd2.2]
        ring
      rw [hcard_t] at hev
      have hxor_false : xor (xor (decide (T.dualEdgeOfSpoke (t, j) ∈ M)) (decide ((t, j) = d₁)))
          (decide ((t, j) = d₂)) = false := by
        cases h : xor (xor (decide (T.dualEdgeOfSpoke (t, j) ∈ M)) (decide ((t, j) = d₁)))
          (decide ((t, j) = d₂))
        · rfl
        · rw [h] at hev; simp at hev; exact absurd hev (by decide)
      have hmemM' : T.dualEdgeOfSpoke (t, j) ∈ M' ↔ T.dualEdgeOfSpoke (t, j) ∈ M := by
        simp [M', hjL]
      rw [hmemM']
      have hbool : ∀ a b c : Bool, xor (xor a b) c = false → ¬ (b = true ∧ c = true) →
          (a = true ↔ b = true ∨ c = true) := by decide
      have hnotboth : ¬ (decide ((t, j) = d₁) = true ∧ decide ((t, j) = d₂) = true) := by
        rintro ⟨h1, h2⟩
        exact hne ((of_decide_eq_true h1).symm.trans (of_decide_eq_true h2))
      simpa using hbool _ _ _ hxor_false hnotboth
    -- Now check whether BOTH endpoints of `d₁` lie in `V(L)`!
    by_cases hboth : T.vertexOnDualSet L d₁.1 ∧ T.vertexOnDualSet L (T.oppSpoke d₁).1
    · have h1 := (hL_spoke d₁.1 d₁.2 hboth.1 hd₁L).mpr (Or.inl rfl)
      have h2 := (hL_spoke (T.oppSpoke d₁).1 (T.oppSpoke d₁).2 hboth.2
        (by rw [dualEdgeOfSpoke_opp]; exact hd₁L)).mp (by rw [dualEdgeOfSpoke_opp]; exact h1)
      rcases h2 with h2a | h2b
      · exact oppSpoke_ne_self T d₁ h2a
      · exact he_ne (by rw [← h2b, dualEdgeOfSpoke_opp])
    · -- At least one endpoint `u₁` of `d₁` lies outside `V(L)`!
      have hex_u1 : ∃ (u₁ : T.F) (hu₁ : ¬ T.vertexOnDualSet L u₁),
          u₁ = d₁.1 ∨ u₁ = (T.oppSpoke d₁).1 := by
        by_cases h1 : T.vertexOnDualSet L d₁.1
        · exact ⟨(T.oppSpoke d₁).1, fun h2 => hboth ⟨h1, h2⟩, Or.inr rfl⟩
        · exact ⟨d₁.1, h1, Or.inl rfl⟩
      rcases hex_u1 with ⟨u₁, hu₁, hu₁_or⟩
      let C₁ : Finset T.F := Finset.univ.filter (fun w =>
        ∃ hw : ¬ T.vertexOnDualSet L w,
          (T.dualGraph.induce {v : T.F | ¬ T.vertexOnDualSet L v}).Reachable ⟨u₁, hu₁⟩ ⟨w, hw⟩)
      -- Sum `dualBdryMap T (edgeInd T M') t` over `t ∈ C₁` in `ZMod 2` in two ways!
      -- Way 1 (from `hM'_bdry`): equals `(if d₁.1 ∈ C₁ then 1 else 0) + (if d₂.1 ∈ C₁ then 1 else 0)`.
      have hway1 : ∑ t ∈ C₁, dualBdryMap T (edgeInd T M') t =
          (if d₁.1 ∈ C₁ then (1 : ZMod 2) else 0) + (if d₂.1 ∈ C₁ then (1 : ZMod 2) else 0) := by
        simp_rw [hM'_bdry, Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply]
        simp [eq_comm]
      -- Way 2 (expand by spokes `(t, j)` with `t ∈ C₁` and `dualEdgeOfSpoke (t, j) ∈ M'`):
      -- Internal edges (`oppSpoke (t, j) ∈ C₁`) cancel in pairs in `ZMod 2`; boundary edges have
      -- `(oppSpoke (t, j)).1 ∉ C₁`, hence `(oppSpoke (t, j)).1 ∈ V(L)`, hence by `hL_spoke`
      -- `oppSpoke (t, j) ∈ {d₁, d₂}`!
      have hway2 : ∑ t ∈ C₁, dualBdryMap T (edgeInd T M') t =
          (if (T.oppSpoke d₁).1 ∈ C₁ ∧ T.vertexOnDualSet L d₁.1 then (1 : ZMod 2) else 0) +
          (if (T.oppSpoke d₂).1 ∈ C₁ ∧ T.vertexOnDualSet L d₂.1 then (1 : ZMod 2) else 0) := by
        -- Rewrite LHS as sum over `d ∈ C₁ ×ˢ Finset.univ` of `if dualEdgeOfSpoke d ∈ M' then 1 else 0`.
        have hLHS : ∑ t ∈ C₁, dualBdryMap T (edgeInd T M') t =
            ∑ d ∈ C₁ ×ˢ (Finset.univ : Finset (Fin 3)),
              if T.dualEdgeOfSpoke d ∈ M' then (1 : ZMod 2) else 0 := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun t _ => ?_
          rfl
        rw [hLHS]
        -- Split `C₁ ×ˢ univ` into internal spokes (`(oppSpoke d).1 ∈ C₁`) and boundary spokes (`∉ C₁`).
        let S_all := C₁ ×ˢ (Finset.univ : Finset (Fin 3))
        let S_int := S_all.filter (fun d => (T.oppSpoke d).1 ∈ C₁)
        let S_ext := S_all.filter (fun d => (T.oppSpoke d).1 ∉ C₁)
        have hsplit : ∑ d ∈ S_all, (if T.dualEdgeOfSpoke d ∈ M' then (1 : ZMod 2) else 0) =
            (∑ d ∈ S_int, if T.dualEdgeOfSpoke d ∈ M' then (1 : ZMod 2) else 0) +
            (∑ d ∈ S_ext, if T.dualEdgeOfSpoke d ∈ M' then (1 : ZMod 2) else 0) :=
          (Finset.sum_filter_add_sum_filter_not S_all _ _).symm
        rw [hsplit]
        -- Internal sum is `0` in `ZMod 2` (fixed-point-free involution `oppSpoke` preserves `S_int` and `dualEdgeOfSpoke`!).
        have hint0 : (∑ d ∈ S_int, if T.dualEdgeOfSpoke d ∈ M' then (1 : ZMod 2) else 0) = 0 := by
          have hpair_card : Even (S_int.filter (fun d => T.dualEdgeOfSpoke d ∈ M')).card := by
            let A := S_int.filter (fun d => T.dualEdgeOfSpoke d ∈ M')
            have hA_opp : ∀ d ∈ A, T.oppSpoke d ∈ A := by
              intro d hd
              simp only [A, S_int, S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                and_true] at hd ⊢
              rw [T.oppSpoke_invol, dualEdgeOfSpoke_opp]
              exact ⟨⟨hd.1.2, hd.1.1⟩, hd.2⟩
            have h2 := Finset.card_eq_sum_card_fiberwise
              (f := T.dualEdgeOfSpoke) (s := A) (t := A.image T.dualEdgeOfSpoke)
              (fun d hd => Finset.mem_image_of_mem _ hd)
            have hfib2 : ∀ e ∈ A.image T.dualEdgeOfSpoke,
                (A.filter (fun d => T.dualEdgeOfSpoke d = e)).card = 2 := by
              intro e he
              rcases Finset.mem_image.mp he with ⟨d₀, hd₀, rfl⟩
              have hset : A.filter (fun d => T.dualEdgeOfSpoke d = T.dualEdgeOfSpoke d₀) =
                  {d₀, T.oppSpoke d₀} := by
                ext d
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                  dualEdgeOfSpoke_eq_iff]
                constructor
                · intro h; exact h.2
                · rintro (rfl | rfl)
                  · exact ⟨hd₀, Or.inl rfl⟩
                  · exact ⟨hA_opp d₀ hd₀, Or.inr rfl⟩
              rw [hset, Finset.card_pair (oppSpoke_ne_self T d₀).symm]
            rw [h2, Finset.sum_congr rfl hfib2]
            simp [Finset.sum_const, smul_eq_mul]
          have hcast : (∑ d ∈ S_int, if T.dualEdgeOfSpoke d ∈ M' then (1 : ZMod 2) else 0) =
              ((S_int.filter (fun d => T.dualEdgeOfSpoke d ∈ M')).card : ZMod 2) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
          rw [hcast]
          rcases hpair_card with ⟨k, hk⟩
          rw [hk]; push_cast
          have h2 : (2 : ZMod 2) = 0 := by decide
          have : (k : ZMod 2) + (k : ZMod 2) = 2 * (k : ZMod 2) := by ring
          rw [this, h2, zero_mul]
        rw [hint0, zero_add]
        -- Boundary sum: for `d ∈ S_ext`, `d.1 ∈ C₁` and `(oppSpoke d).1 ∉ C₁` forces `(oppSpoke d).1 ∈ V(L)`,
        -- so `dualEdgeOfSpoke d ∈ M' ↔ oppSpoke d = d₁ ∨ oppSpoke d = d₂`!
        have hext_iff : ∀ d ∈ S_ext,
            (T.dualEdgeOfSpoke d ∈ M') ↔
              ((d = T.oppSpoke d₁ ∧ T.vertexOnDualSet L d₁.1) ∨
               (d = T.oppSpoke d₂ ∧ T.vertexOnDualSet L d₂.1)) := by
          intro d hd
          simp only [S_ext, S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            and_true] at hd
          have hd1_notL : ¬ T.vertexOnDualSet L d.1 := (Finset.mem_filter.mp hd.1).2.1
          have hopp_L : T.vertexOnDualSet L (T.oppSpoke d).1 := by
            by_contra hno
            apply hd.2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno, ?_⟩
            have hreach1 := (Finset.mem_filter.mp hd.1).2.2
            have hadj : (T.dualGraph.induce {v : T.F | ¬ T.vertexOnDualSet L v}).Adj
                ⟨d.1, hd1_notL⟩ ⟨(T.oppSpoke d).1, hno⟩ := ⟨d.2, rfl⟩
            exact hreach1.trans hadj.reachable
          have hd_notL : T.dualEdgeOfSpoke d ∉ L := fun h => hd1_notL ⟨d.2, h⟩
          have hopp_notL : T.dualEdgeOfSpoke (T.oppSpoke d) ∉ L := by
            rw [dualEdgeOfSpoke_opp]; exact hd_notL
          have hiff := hL_spoke (T.oppSpoke d).1 (T.oppSpoke d).2 hopp_L hopp_notL
          rw [dualEdgeOfSpoke_opp] at hiff
          rw [hiff]
          constructor
          · rintro (h1 | h2)
            · left
              have hinv : d = T.oppSpoke d₁ := by rw [← h1, T.oppSpoke_invol]
              exact ⟨hinv, by rw [← h1]; exact hopp_L⟩
            · right
              have hinv : d = T.oppSpoke d₂ := by rw [← h2, T.oppSpoke_invol]
              exact ⟨hinv, by rw [← h2]; exact hopp_L⟩
          · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
            · left; exact T.oppSpoke_invol d₁
            · right; exact T.oppSpoke_invol d₂
        have hdisj_d : T.oppSpoke d₁ ≠ T.oppSpoke d₂ :=
          fun h => hne (by have := congrArg T.oppSpoke h; simpa [T.oppSpoke_invol] using this)
        have hpt : ∀ d ∈ S_ext,
            (if T.dualEdgeOfSpoke d ∈ M' then (1 : ZMod 2) else 0) =
            (if d = T.oppSpoke d₁ ∧ T.vertexOnDualSet L d₁.1 then (1 : ZMod 2) else 0) +
            (if d = T.oppSpoke d₂ ∧ T.vertexOnDualSet L d₂.1 then (1 : ZMod 2) else 0) := by
          intro d hd
          by_cases h1 : d = T.oppSpoke d₁ ∧ T.vertexOnDualSet L d₁.1
          · have h2 : ¬ (d = T.oppSpoke d₂ ∧ T.vertexOnDualSet L d₂.1) :=
              fun ⟨h2a, _⟩ => hdisj_d (h1.1.symm.trans h2a)
            have hM' : T.dualEdgeOfSpoke d ∈ M' := (hext_iff d hd).mpr (Or.inl h1)
            rw [if_pos hM', if_pos h1, if_neg h2, add_zero]
          · by_cases h2 : d = T.oppSpoke d₂ ∧ T.vertexOnDualSet L d₂.1
            · have hM' : T.dualEdgeOfSpoke d ∈ M' := (hext_iff d hd).mpr (Or.inr h2)
              rw [if_pos hM', if_neg h1, if_pos h2, zero_add]
            · have hM' : T.dualEdgeOfSpoke d ∉ M' := fun h =>
                ((hext_iff d hd).mp h).elim h1 h2
              rw [if_neg hM', if_neg h1, if_neg h2, add_zero]
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
        have hsingle_ext : ∀ (d₀ : T.F × Fin 3),
            (∑ d ∈ S_ext, if d = T.oppSpoke d₀ ∧ T.vertexOnDualSet L d₀.1 then (1 : ZMod 2) else 0) =
            if (T.oppSpoke d₀).1 ∈ C₁ ∧ T.vertexOnDualSet L d₀.1 then (1 : ZMod 2) else 0 := by
          intro d₀
          by_cases hcond : (T.oppSpoke d₀).1 ∈ C₁ ∧ T.vertexOnDualSet L d₀.1
          · rw [if_pos hcond]
            have hmem_ext : T.oppSpoke d₀ ∈ S_ext := by
              simp only [S_ext, S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                and_true, T.oppSpoke_invol]
              exact ⟨hcond.1, fun hC => (Finset.mem_filter.mp hC).2.1 hcond.2⟩
            have hsimp : ∀ d ∈ S_ext,
                (if d = T.oppSpoke d₀ ∧ T.vertexOnDualSet L d₀.1 then (1 : ZMod 2) else 0) =
                if d = T.oppSpoke d₀ then (1 : ZMod 2) else 0 := fun d _ => by simp [hcond.2]
            rw [Finset.sum_congr rfl hsimp, Finset.sum_ite_eq' S_ext (T.oppSpoke d₀)]
            simp [hmem_ext]
          · rw [if_neg hcond]
            apply Finset.sum_eq_zero
            intro d hd
            split_ifs with h
            · exfalso
              apply hcond
              have hdC : d.1 ∈ C₁ := (Finset.mem_product.mp (Finset.mem_filter.mp hd).1).1
              rw [h.1] at hdC
              exact ⟨hdC, h.2⟩
            · rfl
        rw [hsingle_ext d₁, hsingle_ext d₂]
      -- Combine `hway1` and `hway2`!
      have heq_ways := hway1.symm.trans hway2
      -- Check `d₁`: EITHER `d₁.1 ∈ C₁` (so `¬ vertexOnDualSet L d₁.1`), OR `(oppSpoke d₁).1 ∈ C₁ ∧ vertexOnDualSet L d₁.1`!
      have hd1_case : (d₁.1 ∈ C₁ ∧ ¬ ((T.oppSpoke d₁).1 ∈ C₁ ∧ T.vertexOnDualSet L d₁.1)) ∨
          (d₁.1 ∉ C₁ ∧ ((T.oppSpoke d₁).1 ∈ C₁ ∧ T.vertexOnDualSet L d₁.1)) := by
        by_cases h1L : T.vertexOnDualSet L d₁.1
        · right
          have hu1_eq : u₁ = (T.oppSpoke d₁).1 := hu₁_or.resolve_left (fun h => hu₁ (h ▸ h1L))
          have hopp_in : (T.oppSpoke d₁).1 ∈ C₁ := by
            rw [← hu1_eq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁, SimpleGraph.Reachable.refl _⟩
          exact ⟨fun hC => (Finset.mem_filter.mp hC).2.1 h1L, hopp_in, h1L⟩
        · left
          have hd1_in : d₁.1 ∈ C₁ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1L, ?_⟩
            rcases hu₁_or with rfl | huo
            · exact SimpleGraph.Reachable.refl _
            · have hadj : (T.dualGraph.induce {v : T.F | ¬ T.vertexOnDualSet L v}).Adj
                  ⟨u₁, hu₁⟩ ⟨d₁.1, h1L⟩ := by
                refine ⟨(T.oppSpoke d₁).2, ?_⟩
                dsimp only [Function.Embedding.subtype_apply]
                rw [huo, T.oppSpoke_invol]
              exact hadj.reachable
          exact ⟨hd1_in, fun ⟨_, h⟩ => h1L h⟩
      -- On `d₂`, NEITHER `d₂.1 ∈ C₁` NOR `(oppSpoke d₂).1 ∈ C₁ ∧ vertexOnDualSet L d₂.1` can hold,
      -- because either one would immediately yield `T.spokeInSameComp L d₁ d₂`!
      have hd2_not1 : d₂.1 ∉ C₁ := by
        intro hC
        rcases (Finset.mem_filter.mp hC).2 with ⟨hu₂, hreach⟩
        exact hcomp ⟨hd₁L, hd₂L, Or.inr ⟨u₁, d₂.1, hu₁, hu₂, hu₁_or, Or.inl rfl, hreach⟩⟩
      have hd2_not2 : ¬ ((T.oppSpoke d₂).1 ∈ C₁ ∧ T.vertexOnDualSet L d₂.1) := by
        rintro ⟨hC, _⟩
        rcases (Finset.mem_filter.mp hC).2 with ⟨hu₂, hreach⟩
        exact hcomp ⟨hd₁L, hd₂L, Or.inr ⟨u₁, (T.oppSpoke d₂).1, hu₁, hu₂, hu₁_or, Or.inr rfl, hreach⟩⟩
      rcases hd1_case with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
      · rw [if_pos h1a, if_neg hd2_not1, if_neg h1b, if_neg hd2_not2, add_zero, add_zero] at heq_ways
        exact absurd heq_ways (by decide)
      · rw [if_neg h1a, if_neg hd2_not1, if_pos h1b, if_neg hd2_not2, add_zero, add_zero] at heq_ways
        exact absurd heq_ways (by decide)

/-- **Lemma 2.3 (`lem:two-defect`)**: For any two distinct spokes `d₁ ≠ d₂`, the two-point
circuit-component correlation `K(d₁, d₂)` equals the expected number of circuits under the
uniform `(d₁, d₂)`-defect law `ℙ_{d₁, d₂}`. -/
theorem two_defect_representation (T : FiniteSphericalTriangulation)
    (d₁ d₂ : T.F × Fin 3) (hne : d₁ ≠ d₂) :
    T.Kcorr d₁ d₂ =
      (1 / ((twoDefectSubgraphs T d₁ d₂).card : ℝ)) *
        ∑ M ∈ twoDefectSubgraphs T d₁ d₂, (numCircuitsOfDefect T d₁ d₂ M : ℝ) := by
  unfold Kcorr
  rw [even_subgraph_uniform_law T (fun S =>
    ((Finset.univ.filter (fun L : Finset (Sym2 T.F) =>
      T.IsSimpleDualCircuit L ∧ L ⊆ S ∧ T.spokeInSameComp L d₁ d₂)).card : ℝ))]
  rw [card_twoDefectSubgraphs_eq T d₁ d₂ hne]
  congr 1
  -- Swap the double sums on both sides over `L : Finset (Sym2 T.F)`!
  have hLHS :
      ∑ S ∈ T.evenDualSubgraphs,
        ((Finset.univ.filter (fun L : Finset (Sym2 T.F) =>
          T.IsSimpleDualCircuit L ∧ L ⊆ S ∧ T.spokeInSameComp L d₁ d₂)).card : ℝ) =
      ∑ L : Finset (Sym2 T.F),
        if T.IsSimpleDualCircuit L then
          if T.spokeInSameComp L d₁ d₂ then
            ((T.evenDualSubgraphs.filter (fun S => L ⊆ S)).card : ℝ)
          else 0
        else 0 := by
    have h1 : ∀ S : Finset (Sym2 T.F),
        ((Finset.univ.filter (fun L : Finset (Sym2 T.F) =>
          T.IsSimpleDualCircuit L ∧ L ⊆ S ∧ T.spokeInSameComp L d₁ d₂)).card : ℝ) =
        ∑ L : Finset (Sym2 T.F),
          if T.IsSimpleDualCircuit L ∧ L ⊆ S ∧ T.spokeInSameComp L d₁ d₂ then (1 : ℝ) else 0 := by
      intro S; rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun L _ => by split_ifs <;> simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ => ?_
    by_cases hL : T.IsSimpleDualCircuit L
    · by_cases hc : T.spokeInSameComp L d₁ d₂
      · simp only [hL, hc, true_and, and_true, ↓reduceIte, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
      · simp [hL, hc]
    · simp [hL]
  have hRHS :
      ∑ M ∈ twoDefectSubgraphs T d₁ d₂, (numCircuitsOfDefect T d₁ d₂ M : ℝ) =
      ∑ L : Finset (Sym2 T.F),
        if T.IsSimpleDualCircuit L then
          (((twoDefectSubgraphs T d₁ d₂).filter (fun M => IsCircuitOfDefect T d₁ d₂ M L)).card : ℝ)
        else 0 := by
    have h1 : ∀ M : Finset (Sym2 T.F),
        (numCircuitsOfDefect T d₁ d₂ M : ℝ) =
        ∑ L : Finset (Sym2 T.F),
          if IsCircuitOfDefect T d₁ d₂ M L then (1 : ℝ) else 0 := by
      intro M; unfold numCircuitsOfDefect; rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun L _ => by split_ifs <;> simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ => ?_
    by_cases hL : T.IsSimpleDualCircuit L
    · simp only [hL, ↓reduceIte, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun M _ => by split_ifs <;> simp
    · simp only [hL, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro M _
      have : ¬ IsCircuitOfDefect T d₁ d₂ M L := fun h => hL h.1
      simp [this]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun L _ => ?_
  by_cases hL : T.IsSimpleDualCircuit L
  · simp only [hL, ↓reduceIte]
    rw [twoDefect_per_circuit_card T d₁ d₂ hne L hL]
    split_ifs <;> simp
  · simp [hL]

end PercolationRSW
