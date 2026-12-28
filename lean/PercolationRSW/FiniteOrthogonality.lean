-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import PercolationRSW.TriangleArea
public import PercolationRSW.EvenSubgraph
public import PercolationRSW.RotationEuler
public import PercolationRSW.ThetaSubgraph

@[expose] public section

/-!
# Proposition 2.4: Finite Orthogonality

Proves Proposition 2.4 (`prop:finite-orthogonality`) from Section 2.1 on any
`FiniteSphericalTriangulation`.
- `expected_sum_Zval_mul_conj`: `E_sph [∑_λ (Z_t)_λ conj((Z_u)_λ)] = ⟨Z_t, Z_u⟩`.
- `innerZ_diag`: `⟨Z_t, Z_t⟩ = 3/4`.
- `innerZ_off_diag`: `⟨Z_t, Z_u⟩ = 0` for `t ≠ u`.
- `finite_orthogonality`: `⟨Z_t, Z_u⟩ = (3/4) δ_{t,u}` for all `t, u ∈ F_sph`.
-/

namespace PercolationRSW

open scoped BigOperators ComplexConjugate Classical
open FiniteSphericalTriangulation

private lemma omega3_sum_zero : (1 : ℂ) + omega3 + omega3 ^ 2 = 0 := by
  rw [omega3_sq]; exact one_add_omega3_add_sq

/-! ### Part 1: Equivalence Relation `spokeInSameComp` and `expected_sum_Zval_mul_conj` -/

lemma spokeInSameComp_refl (T : FiniteSphericalTriangulation) (L : Finset (Sym2 T.F))
    {d : T.F × Fin 3} (hd : T.dualEdgeOfSpoke d ∉ L) : T.spokeInSameComp L d d :=
  ⟨hd, hd, Or.inl rfl⟩

lemma spokeInSameComp_symm (T : FiniteSphericalTriangulation) (L : Finset (Sym2 T.F))
    {d₁ d₂ : T.F × Fin 3} (h : T.spokeInSameComp L d₁ d₂) : T.spokeInSameComp L d₂ d₁ := by
  rcases h with ⟨h1, h2, heq | ⟨u₁, u₂, hu₁, hu₂, h1u, h2u, hreach⟩⟩
  · exact ⟨h2, h1, Or.inl heq.symm⟩
  · exact ⟨h2, h1, Or.inr ⟨u₂, u₁, hu₂, hu₁, h2u, h1u, hreach.symm⟩⟩

lemma spokeInSameComp_trans (T : FiniteSphericalTriangulation) (L : Finset (Sym2 T.F))
    {d₁ d₂ d₃ : T.F × Fin 3}
    (h12 : T.spokeInSameComp L d₁ d₂) (h23 : T.spokeInSameComp L d₂ d₃) :
    T.spokeInSameComp L d₁ d₃ := by
  have hends_eq : ∀ {a b : T.F × Fin 3}, T.dualEdgeOfSpoke a = T.dualEdgeOfSpoke b →
      ∀ u : T.F, (u = a.1 ∨ u = (T.oppSpoke a).1) ↔ (u = b.1 ∨ u = (T.oppSpoke b).1) := by
    intro a b heq u
    rcases (dualEdgeOfSpoke_eq_iff T a b).mp heq with rfl | rfl
    · exact Iff.rfl
    · rw [T.oppSpoke_invol]; exact or_comm
  rcases h12 with ⟨hd₁, hd₂, heq12 | ⟨u₁, u₂, hu₁, hu₂, h1u, h2u, hr12⟩⟩
  · rcases h23 with ⟨_, hd₃, heq23 | ⟨v₂, u₃, hv₂, hu₃, h2v, h3u, hr23⟩⟩
    · exact ⟨hd₁, hd₃, Or.inl (heq12.trans heq23)⟩
    · exact ⟨hd₁, hd₃, Or.inr ⟨v₂, u₃, hv₂, hu₃, (hends_eq heq12 v₂).mpr h2v, h3u, hr23⟩⟩
  · rcases h23 with ⟨_, hd₃, heq23 | ⟨v₂, u₃, hv₂, hu₃, h2v, h3u, hr23⟩⟩
    · exact ⟨hd₁, hd₃, Or.inr ⟨u₁, u₂, hu₁, hu₂, h1u, (hends_eq heq23 u₂).mp h2u, hr12⟩⟩
    · refine ⟨hd₁, hd₃, Or.inr ⟨u₁, u₃, hu₁, hu₃, h1u, h3u, ?_⟩⟩
      have hmid : (T.dualGraph.induce {v : T.F | ¬ T.vertexOnDualSet L v}).Reachable
          ⟨u₂, hu₂⟩ ⟨v₂, hv₂⟩ := by
        by_cases huv : u₂ = v₂
        · subst huv; exact SimpleGraph.Reachable.refl _
        · have hadj : (T.dualGraph.induce {v : T.F | ¬ T.vertexOnDualSet L v}).Adj
              ⟨u₂, hu₂⟩ ⟨v₂, hv₂⟩ := by
            rcases h2u with rfl | rfl <;> rcases h2v with rfl | rfl
            · exact (huv rfl).elim
            · exact ⟨d₂.2, rfl⟩
            · exact ⟨(T.oppSpoke d₂).2, by simp [T.oppSpoke_invol]⟩
            · exact (huv rfl).elim
          exact hadj.reachable
      exact hr12.trans (hmid.trans hr23)

/-- Bridge identity: the label-sum expectation `E[∑_λ (Z_t)_λ conj((Z_u)_λ)]` equals `innerZ t u`. -/
theorem expected_sum_Zval_mul_conj (T : FiniteSphericalTriangulation) (t u : T.F) :
    ((1 / (2 ^ Fintype.card T.V : ℝ) : ℝ) : ℂ) *
      ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω,
        T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t *
          starRingEnd ℂ (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) u) =
      T.innerZ t u := by
  have hω_eq : ∀ ω : T.V → Bool,
      ∑ lam ∈ T.labelsOf ω,
        T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t *
          starRingEnd ℂ (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) u) =
      ∑ j : Fin 3, ∑ k : Fin 3,
        (omega3 ^ j.val) * starRingEnd ℂ (omega3 ^ k.val) *
          ((Finset.univ.filter (fun L : Finset (Sym2 T.F) =>
            T.IsSimpleDualCircuit L ∧ L ⊆ T.occupiedDualEdges ω ∧
              T.spokeInSameComp L (t, j) (u, k))).card : ℂ) := by
    intro ω
    let circuits := Finset.univ.filter (fun L : Finset (Sym2 T.F) =>
      T.IsSimpleDualCircuit L ∧ L ⊆ T.occupiedDualEdges ω)
    let compOf : Finset (Sym2 T.F) → (T.F × Fin 3) → Finset (T.F × Fin 3) :=
      fun L d => Finset.univ.filter (fun d' => T.spokeInSameComp L d d')
    let compsOf : Finset (Sym2 T.F) → Finset (Finset (T.F × Fin 3)) :=
      fun L => (Finset.univ.filter (fun d : T.F × Fin 3 => T.dualEdgeOfSpoke d ∉ L)).image (compOf L)
    have hlab_eq : T.labelsOf ω = circuits.biUnion (fun L =>
        (Finset.univ.filter (fun d : T.F × Fin 3 => T.dualEdgeOfSpoke d ∉ L)).image (fun d => (L, compOf L d))) := by
      ext ⟨L', C'⟩
      unfold FiniteSphericalTriangulation.labelsOf
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, circuits, compOf]
    have hlab_sum : ∀ f : Finset (Sym2 T.F) × Finset (T.F × Fin 3) → ℂ,
        ∑ lam ∈ T.labelsOf ω, f lam =
          ∑ L ∈ circuits, ∑ C ∈ compsOf L, f (L, C) := by
      intro f
      rw [hlab_eq]
      have hdisj : Set.PairwiseDisjoint (circuits : Set (Finset (Sym2 T.F)))
          (fun L => (Finset.univ.filter (fun d : T.F × Fin 3 => T.dualEdgeOfSpoke d ∉ L)).image
            (fun d => (L, compOf L d))) := by
        intro L₁ _ L₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨d₁, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨d₂, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
      trans (∑ L ∈ circuits, ∑ lam ∈ (Finset.univ.filter (fun d : T.F × Fin 3 => T.dualEdgeOfSpoke d ∉ L)).image
          (fun d => (L, compOf L d)), f lam)
      · convert Finset.sum_biUnion hdisj
      refine Finset.sum_congr rfl fun L _ => ?_
      have hmap : (Finset.univ.filter (fun d : T.F × Fin 3 => T.dualEdgeOfSpoke d ∉ L)).image
          (fun d => (L, compOf L d)) = (compsOf L).image (fun C => (L, C)) := by
        ext ⟨L', C'⟩
        simp only [compsOf, Finset.mem_image]
        constructor
        · rintro ⟨d, hd, hEq⟩; exact ⟨compOf L d, ⟨d, hd, rfl⟩, hEq⟩
        · rintro ⟨C, ⟨d, hd, rfl⟩, hEq⟩; exact ⟨d, hd, hEq⟩
      rw [hmap]
      exact Finset.sum_image (fun C₁ _ C₂ _ h => (Prod.mk.inj h).2)
    rw [hlab_sum]
    have hcomp_ind : ∀ L ∈ circuits, ∀ j k : Fin 3,
        (∑ C ∈ compsOf L,
          (if T.dualEdgeOfSpoke (t, j) ∉ L ∧ (t, j) ∈ C ∧
              T.IsSimpleDualCircuit L ∧ L ⊆ T.occupiedDualEdges ω then (1 : ℂ) else 0) *
          starRingEnd ℂ (if T.dualEdgeOfSpoke (u, k) ∉ L ∧ (u, k) ∈ C ∧
              T.IsSimpleDualCircuit L ∧ L ⊆ T.occupiedDualEdges ω then (1 : ℂ) else 0)) =
        if T.spokeInSameComp L (t, j) (u, k) then (1 : ℂ) else 0 := by
      intro L hL j k
      have hLc : T.IsSimpleDualCircuit L := (Finset.mem_filter.mp hL).2.1
      have hLo : L ⊆ T.occupiedDualEdges ω := (Finset.mem_filter.mp hL).2.2
      by_cases hs : T.spokeInSameComp L (t, j) (u, k)
      · rw [if_pos hs]
        let C₀ := compOf L (t, j)
        have hC₀_mem : C₀ ∈ compsOf L :=
          Finset.mem_image.mpr ⟨(t, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1⟩, rfl⟩
        rw [Finset.sum_eq_single C₀]
        · have ht_in : (t, j) ∈ C₀ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, spokeInSameComp_refl T L hs.1⟩
          have hu_in : (u, k) ∈ C₀ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
          simp [hs.1, hs.2.1, ht_in, hu_in, hLc, hLo]
        · intro C hC hne
          have hnot_in : (t, j) ∉ C := by
            intro htC
            rcases Finset.mem_image.mp hC with ⟨d, _, rfl⟩
            have hdt : T.spokeInSameComp L d (t, j) := (Finset.mem_filter.mp htC).2
            apply hne
            ext d'
            simp only [compOf, C₀, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => spokeInSameComp_trans T L (spokeInSameComp_symm T L hdt) h,
                   fun h => spokeInSameComp_trans T L hdt h⟩
          simp [hnot_in]
        · intro h; exact (h hC₀_mem).elim
      · rw [if_neg hs]
        apply Finset.sum_eq_zero
        intro C hC
        by_cases hboth : (t, j) ∈ C ∧ (u, k) ∈ C
        · exfalso
          rcases Finset.mem_image.mp hC with ⟨d, _, rfl⟩
          have h1 : T.spokeInSameComp L d (t, j) := (Finset.mem_filter.mp hboth.1).2
          have h2 : T.spokeInSameComp L d (u, k) := (Finset.mem_filter.mp hboth.2).2
          exact hs (spokeInSameComp_trans T L (spokeInSameComp_symm T L h1) h2)
        · by_cases htC : (t, j) ∈ C
          · have huC : (u, k) ∉ C := fun h => hboth ⟨htC, h⟩
            simp [huC]
          · simp [htC]
    have hexpand : ∀ L ∈ circuits,
        ∑ C ∈ compsOf L,
          T.Zval ω L (C : Set (T.F × Fin 3)) t *
            starRingEnd ℂ (T.Zval ω L (C : Set (T.F × Fin 3)) u) =
        ∑ j : Fin 3, ∑ k : Fin 3,
          (omega3 ^ j.val) * starRingEnd ℂ (omega3 ^ k.val) *
            (if T.spokeInSameComp L (t, j) (u, k) then (1 : ℂ) else 0) := by
      intro L hL
      have hterm : ∀ C ∈ compsOf L,
          T.Zval ω L (C : Set (T.F × Fin 3)) t *
            starRingEnd ℂ (T.Zval ω L (C : Set (T.F × Fin 3)) u) =
          ∑ j : Fin 3, ∑ k : Fin 3,
            (omega3 ^ j.val) * starRingEnd ℂ (omega3 ^ k.val) *
              ((if T.dualEdgeOfSpoke (t, j) ∉ L ∧ (t, j) ∈ C ∧
                  T.IsSimpleDualCircuit L ∧ L ⊆ T.occupiedDualEdges ω then (1 : ℂ) else 0) *
               starRingEnd ℂ (if T.dualEdgeOfSpoke (u, k) ∉ L ∧ (u, k) ∈ C ∧
                  T.IsSimpleDualCircuit L ∧ L ⊆ T.occupiedDualEdges ω then (1 : ℂ) else 0)) := by
        intro C _
        unfold FiniteSphericalTriangulation.Zval
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, mul_mul_mul_comm]
        congr 1
        congr 1
        · congr 1
        · congr 1; congr 1
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, hcomp_ind L hL j k]
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hfilt : Finset.univ.filter (fun L : Finset (Sym2 T.F) =>
        T.IsSimpleDualCircuit L ∧ L ⊆ T.occupiedDualEdges ω ∧ T.spokeInSameComp L (t, j) (u, k)) =
        circuits.filter (fun L => T.spokeInSameComp L (t, j) (u, k)) := by
      ext L; simp [circuits, and_assoc]
    trans ((circuits.filter (fun L => T.spokeInSameComp L (t, j) (u, k))).card : ℂ)
    · rw [← Finset.sum_filter]; simp
    · exact congrArg (Nat.cast (R := ℂ)) (congrArg Finset.card hfilt.symm)
  simp_rw [hω_eq]
  rw [Finset.sum_comm]
  unfold FiniteSphericalTriangulation.innerZ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  unfold FiniteSphericalTriangulation.Kcorr
  push_cast
  ring

/-! ### Part 2: Diagonal Orthogonality `innerZ_diag` (`⟨Z_t, Z_t⟩ = 3/4`) -/

/-- **Diagonal orthogonality (`t = u`)**: `⟨Z_t, Z_t⟩ = 3/4`. -/
theorem innerZ_diag (T : FiniteSphericalTriangulation) (t : T.F) :
    T.innerZ t t = (3 / 4 : ℂ) := by
  rw [← expected_sum_Zval_mul_conj T t t]
  let isMono : (T.V → Bool) → Prop :=
    fun ω => ω (T.verts t 0) = ω (T.verts t 1) ∧ ω (T.verts t 1) = ω (T.verts t 2)
  have hω_val : ∀ ω : T.V → Bool,
      ∑ lam ∈ T.labelsOf ω,
        T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t *
          starRingEnd ℂ (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t) =
      if isMono ω then (0 : ℂ) else 1 := by
    intro ω
    have hZ_zero_of_not_on : ∀ (L : Finset (Sym2 T.F)) (C : Finset (T.F × Fin 3)),
        (L, C) ∈ T.labelsOf ω → ¬ T.vertexOnDualSet L t →
        T.Zval ω L (C : Set (T.F × Fin 3)) t = 0 := by
      intro L C hlam hnotL
      have hnot_j : ∀ j : Fin 3, T.dualEdgeOfSpoke (t, j) ∉ L := fun j h => hnotL ⟨j, h⟩
      have hsame : ∀ j : Fin 3, T.spokeInSameComp L (t, j) (t, 0) := fun j =>
        ⟨hnot_j j, hnot_j 0, Or.inr ⟨t, t, hnotL, hnotL, Or.inl rfl, Or.inl rfl, SimpleGraph.Reachable.refl _⟩⟩
      unfold FiniteSphericalTriangulation.labelsOf at hlam
      rcases Finset.mem_biUnion.mp hlam with ⟨L', hL', hmem⟩
      rcases Finset.mem_image.mp hmem with ⟨d, _, hEq⟩
      have hL_eq : L' = L := (Prod.mk.inj hEq).1
      have hC_eq : Finset.univ.filter (fun d' => T.spokeInSameComp L' d d') = C := (Prod.mk.inj hEq).2
      subst hL_eq; subst hC_eq
      have hmem_iff : ∀ j : Fin 3, (t, j) ∈ Finset.univ.filter (fun d' => T.spokeInSameComp L' d d') ↔
          (t, 0) ∈ Finset.univ.filter (fun d' => T.spokeInSameComp L' d d') := by
        intro j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => spokeInSameComp_trans T L' h (hsame j),
               fun h => spokeInSameComp_trans T L' h (spokeInSameComp_symm T L' (hsame j))⟩
      have hLc : T.IsSimpleDualCircuit L' := (Finset.mem_filter.mp hL').2.1
      have hLo : L' ⊆ T.occupiedDualEdges ω := (Finset.mem_filter.mp hL').2.2
      unfold FiniteSphericalTriangulation.Zval
      by_cases h0 : (t, 0) ∈ Finset.univ.filter (fun d' => T.spokeInSameComp L' d d')
      · have hpt : ∀ j : Fin 3,
            omega3 ^ j.val * (if T.dualEdgeOfSpoke (t, j) ∉ L' ∧
                (t, j) ∈ (Finset.univ.filter (fun d' => T.spokeInSameComp L' d d') : Set (T.F × Fin 3)) ∧
                T.IsSimpleDualCircuit L' ∧ L' ⊆ T.occupiedDualEdges ω then (1 : ℂ) else 0) =
              omega3 ^ j.val := by
          intro j
          have hjC : (t, j) ∈ Finset.univ.filter (fun d' => T.spokeInSameComp L' d d') :=
            (hmem_iff j).mpr h0
          have hsp : T.spokeInSameComp L' d (t, j) := (Finset.mem_filter.mp hjC).2
          simp [hnot_j j, hsp, hLc, hLo]
        trans (∑ j : Fin 3, omega3 ^ j.val)
        · refine Finset.sum_congr rfl fun j _ => ?_; convert hpt j
        · rw [Fin.sum_univ_three]
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
          exact omega3_sum_zero
      · apply Finset.sum_eq_zero
        intro j _
        have hjC : (t, j) ∉ Finset.univ.filter (fun d' => T.spokeInSameComp L' d d') :=
          fun h => h0 ((hmem_iff j).mp h)
        have hnotC : ¬ (T.dualEdgeOfSpoke (t, j) ∉ L' ∧
            (t, j) ∈ (Finset.univ.filter (fun d' => T.spokeInSameComp L' d d') : Set (T.F × Fin 3)) ∧
            T.IsSimpleDualCircuit L' ∧ L' ⊆ T.occupiedDualEdges ω) := fun h => hjC h.2.1
        convert mul_zero (omega3 ^ j.val)
        exact if_neg hnotC
    by_cases hm : isMono ω
    · rw [if_pos hm]
      apply Finset.sum_eq_zero
      intro lam hlam
      have hnot_on : ¬ T.vertexOnDualSet lam.1 t := by
        rintro ⟨j, hj⟩
        unfold FiniteSphericalTriangulation.labelsOf at hlam
        rcases Finset.mem_biUnion.mp hlam with ⟨L', hL', hmem⟩
        rcases Finset.mem_image.mp hmem with ⟨_, _, hEq⟩
        have hLsub : lam.1 ⊆ T.occupiedDualEdges ω := by
          rw [← (Prod.mk.inj hEq).1]; exact (Finset.mem_filter.mp hL').2.2
        have hdiff : ω (T.verts t (j + 1)) ≠ ω (T.verts t (j + 2)) :=
          (dualEdgeOfSpoke_mem_occupiedDualEdges T ω (t, j)).mp (hLsub hj)
        rcases hm with ⟨h01, h12⟩
        fin_cases j <;> simp_all
      rw [hZ_zero_of_not_on lam.1 lam.2 hlam hnot_on, zero_mul]
    · rw [if_neg hm]
      have hdeg_occ : ∀ f : T.F,
          (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ T.occupiedDualEdges ω)).card = 0 ∨
          (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ T.occupiedDualEdges ω)).card = 2 := by
        intro f
        have hev := occupiedDualEdges_mem_evenDualSubgraphs T ω
        have hcard_le : (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ T.occupiedDualEdges ω)).card ≤ 3 :=
          (Finset.card_filter_le _ _).trans (by simp)
        rcases (Finset.mem_filter.mp hev).2.2 f with ⟨k, hk⟩
        omega
      have hdeg_t : (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (t, j) ∈ T.occupiedDualEdges ω)).card = 2 := by
        rcases hdeg_occ t with h0 | h2
        · exfalso; apply hm
          have hall : ∀ j : Fin 3, T.dualEdgeOfSpoke (t, j) ∉ T.occupiedDualEdges ω :=
            deg_eq_zero_imp_not_mem h0
          have h01 : ω (T.verts t 0) = ω (T.verts t 1) := by
            by_contra hne; exact hall 2 ((dualEdgeOfSpoke_mem_occupiedDualEdges T ω (t, 2)).mpr hne)
          have h12 : ω (T.verts t 1) = ω (T.verts t 2) := by
            by_contra hne; exact hall 0 ((dualEdgeOfSpoke_mem_occupiedDualEdges T ω (t, 0)).mpr hne)
          exact ⟨h01, h12⟩
        · exact h2
      have hex_j0 : ∃ j₀ : Fin 3, T.dualEdgeOfSpoke (t, j₀) ∉ T.occupiedDualEdges ω := by
        by_contra hall
        push Not at hall
        have h3 : (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (t, j) ∈ T.occupiedDualEdges ω)).card = 3 := by
          rw [Finset.filter_true_of_mem (fun j _ => hall j), Finset.card_univ, Fintype.card_fin]
        omega
      rcases hex_j0 with ⟨j₀, hj₀_not⟩
      let Gocc := SimpleGraph.fromEdgeSet (T.occupiedDualEdges ω : Set (Sym2 T.F))
      let L₀ : Finset (Sym2 T.F) :=
        (T.occupiedDualEdges ω).filter (fun e => ∃ d : T.F × Fin 3, T.dualEdgeOfSpoke d = e ∧ Gocc.Reachable t d.1)
      have hL₀_sub : L₀ ⊆ T.occupiedDualEdges ω := Finset.filter_subset _ _
      have hocc_sub : T.occupiedDualEdges ω ⊆ T.dualGraph.edgeFinset :=
        (Finset.mem_filter.mp (occupiedDualEdges_mem_evenDualSubgraphs T ω)).2.1
      have hL₀_mem_iff : ∀ d : T.F × Fin 3,
          T.dualEdgeOfSpoke d ∈ L₀ ↔ T.dualEdgeOfSpoke d ∈ T.occupiedDualEdges ω ∧ Gocc.Reachable t d.1 := by
        intro d
        simp only [L₀, Finset.mem_filter]
        constructor
        · rintro ⟨h1, d', hEq, hreach⟩
          refine ⟨h1, ?_⟩
          rcases (dualEdgeOfSpoke_eq_iff T d d').mp hEq.symm with rfl | rfl
          · exact hreach
          · have hadj : Gocc.Adj d'.1 (T.oppSpoke d').1 :=
              ⟨by show T.dualEdgeOfSpoke d' ∈ T.occupiedDualEdges ω; rw [hEq]; exact h1,
               (T.oppSpoke_ne_face d').symm⟩
            exact hreach.trans hadj.reachable
        · rintro ⟨h1, hr⟩; exact ⟨h1, d, rfl, hr⟩
      have hL₀_circ : T.IsSimpleDualCircuit L₀ := by
        refine ⟨Finset.Subset.trans hL₀_sub hocc_sub, ?_, ?_, ?_⟩
        · have hpos : 0 < (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (t, j) ∈ T.occupiedDualEdges ω)).card := by
            omega
          rcases Finset.card_pos.mp hpos with ⟨j, hj⟩
          exact ⟨T.dualEdgeOfSpoke (t, j), (hL₀_mem_iff (t, j)).mpr ⟨(Finset.mem_filter.mp hj).2, SimpleGraph.Reachable.refl t⟩⟩
        · intro f
          by_cases hrf : Gocc.Reachable t f
          · have heq : (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ L₀)) =
                Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ T.occupiedDualEdges ω) := by
              ext j; simp [hL₀_mem_iff, hrf]
            have hcard_eq : (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ L₀)).card =
                (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ T.occupiedDualEdges ω)).card :=
              congrArg Finset.card heq
            rcases hdeg_occ f with h0 | h2
            · left; exact hcard_eq.trans h0
            · right; exact hcard_eq.trans h2
          · left
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j _ hmem; exact hrf ((hL₀_mem_iff (f, j)).mp hmem).2
        · intro f₁ f₂ ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
          have hr1 : Gocc.Reachable t f₁ := ((hL₀_mem_iff (f₁, j₁)).mp hj₁).2
          have hr2 : Gocc.Reachable t f₂ := ((hL₀_mem_iff (f₂, j₂)).mp hj₂).2
          have hwalk_L₀ : ∀ a b : T.F, Gocc.Reachable t a → Gocc.Reachable a b →
              (SimpleGraph.fromEdgeSet (L₀ : Set (Sym2 T.F))).Reachable a b := by
            intro a b hta hab
            obtain ⟨w⟩ := hab
            induction w with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons x y z hxy _ ih =>
              have hxy_occ : s(x, y) ∈ T.occupiedDualEdges ω := hxy.1
              have hxy_dual : s(x, y) ∈ T.dualGraph.edgeFinset := hocc_sub hxy_occ
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hxy_dual
              rcases hxy_dual with ⟨j, hj⟩
              have hxy_L₀ : s(x, y) ∈ L₀ := by
                have : s(x, y) = T.dualEdgeOfSpoke (x, j) := by rw [← hj]; rfl
                rw [this]; exact (hL₀_mem_iff (x, j)).mpr ⟨this ▸ hxy_occ, hta⟩
              have hadj : (SimpleGraph.fromEdgeSet (L₀ : Set (Sym2 T.F))).Adj x y := ⟨hxy_L₀, hxy.2⟩
              exact hadj.reachable.trans (ih (hta.trans hxy.reachable))
          exact (hwalk_L₀ t f₁ (SimpleGraph.Reachable.refl t) hr1).symm.trans
            (hwalk_L₀ t f₂ (SimpleGraph.Reachable.refl t) hr2)
      have hL₀_uniq : ∀ L : Finset (Sym2 T.F),
          T.IsSimpleDualCircuit L → L ⊆ T.occupiedDualEdges ω → T.vertexOnDualSet L t → L = L₀ := by
        intro L hLc hLo htL
        have hsub : L ⊆ L₀ := by
          intro e he
          have he_dual := hLc.1 he
          rw [SimpleGraph.mem_edgeFinset] at he_dual
          induction e using Sym2.ind with
          | _ f₁ f₂ =>
            rw [SimpleGraph.mem_edgeSet] at he_dual
            rcases he_dual with ⟨j, rfl⟩
            have hreachL : (SimpleGraph.fromEdgeSet (L : Set (Sym2 T.F))).Reachable t f₁ :=
              hLc.2.2.2 t f₁ htL ⟨j, he⟩
            have hle : SimpleGraph.fromEdgeSet (L : Set (Sym2 T.F)) ≤ Gocc :=
              fun a b hab => ⟨hLo hab.1, hab.2⟩
            exact (hL₀_mem_iff (f₁, j)).mpr ⟨hLo he, hreachL.mono hle⟩
        have hclosed : ∀ f : T.F, T.vertexOnDualSet L f →
            ∀ j : Fin 3, T.dualEdgeOfSpoke (f, j) ∈ T.occupiedDualEdges ω →
              T.dualEdgeOfSpoke (f, j) ∈ L := by
          intro f hfL j hj_occ
          have hdegL : (Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (f, k) ∈ L)).card = 2 := by
            rcases hLc.2.2.1 f with h0 | h2
            · exfalso; rcases hfL with ⟨k, hk⟩; exact deg_eq_zero_imp_not_mem h0 k hk
            · exact h2
          have hdegO : (Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (f, k) ∈ T.occupiedDualEdges ω)).card = 2 := by
            rcases hdeg_occ f with h0 | h2
            · exfalso; exact deg_eq_zero_imp_not_mem h0 j hj_occ
            · exact h2
          have hset_eq : (Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (f, k) ∈ L)) =
              Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (f, k) ∈ T.occupiedDualEdges ω) :=
            Finset.eq_of_subset_of_card_le
              (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ k, hLo (Finset.mem_filter.mp hk).2⟩)
              (by omega)
          have hmem : j ∈ Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (f, k) ∈ L) := by
            rw [hset_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_occ⟩
          exact (Finset.mem_filter.mp hmem).2
        have hreach_on : ∀ a b : T.F, Gocc.Walk a b → T.vertexOnDualSet L a → T.vertexOnDualSet L b := by
          intro a b w
          induction w with
          | nil => exact id
          | @cons x y z hxy _ ih =>
            intro hxL
            have hxy_occ : s(x, y) ∈ T.occupiedDualEdges ω := hxy.1
            have hxy_dual : s(x, y) ∈ T.dualGraph.edgeFinset := hocc_sub hxy_occ
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hxy_dual
            rcases hxy_dual with ⟨j, hj⟩
            have hxy_eq : T.dualEdgeOfSpoke (x, j) = s(x, y) := by
              unfold FiniteSphericalTriangulation.dualEdgeOfSpoke; rw [hj]
            have hxy_L : T.dualEdgeOfSpoke (x, j) ∈ L := hclosed x hxL j (hxy_eq ▸ hxy_occ)
            have hyL : T.vertexOnDualSet L y := by
              refine ⟨(T.oppSpoke (x, j)).2, ?_⟩
              have hopp : T.dualEdgeOfSpoke (y, (T.oppSpoke (x, j)).2) = T.dualEdgeOfSpoke (x, j) := by
                rw [← hj]
                have hpair : ((T.oppSpoke (x, j)).1, (T.oppSpoke (x, j)).2) = T.oppSpoke (x, j) := Prod.ext rfl rfl
                rw [hpair, dualEdgeOfSpoke_opp]
              rwa [hopp]
            exact ih hyL
        have hsup : L₀ ⊆ L := by
          intro e he
          have he_dual := hocc_sub (hL₀_sub he)
          rw [SimpleGraph.mem_edgeFinset] at he_dual
          induction e using Sym2.ind with
          | _ f₁ f₂ =>
            rw [SimpleGraph.mem_edgeSet] at he_dual
            rcases he_dual with ⟨j, rfl⟩
            have hmem := (hL₀_mem_iff (f₁, j)).mp he
            obtain ⟨w⟩ := hmem.2
            exact hclosed f₁ (hreach_on t f₁ w htL) j hmem.1
        exact Finset.Subset.antisymm hsub hsup
      let C₀ : Finset (T.F × Fin 3) := Finset.univ.filter (fun d' => T.spokeInSameComp L₀ (t, j₀) d')
      have hj₀_notL₀ : T.dualEdgeOfSpoke (t, j₀) ∉ L₀ := fun h => hj₀_not (hL₀_sub h)
      have hother_in_L₀ : ∀ j : Fin 3, j ≠ j₀ → T.dualEdgeOfSpoke (t, j) ∈ L₀ := by
        intro j hjj₀
        have hsub_s : Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (t, k) ∈ T.occupiedDualEdges ω) ⊆
            Finset.univ.erase j₀ := fun k hk =>
          Finset.mem_erase.mpr ⟨fun h => hj₀_not (h ▸ (Finset.mem_filter.mp hk).2), Finset.mem_univ k⟩
        have hcard_er : (Finset.univ.erase j₀ : Finset (Fin 3)).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
        have heq_s : Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (t, k) ∈ T.occupiedDualEdges ω) =
            Finset.univ.erase j₀ := Finset.eq_of_subset_of_card_le hsub_s (by omega)
        have hj_occ : T.dualEdgeOfSpoke (t, j) ∈ T.occupiedDualEdges ω := by
          have hmem : j ∈ Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (t, k) ∈ T.occupiedDualEdges ω) := by
            rw [heq_s]; exact Finset.mem_erase.mpr ⟨hjj₀, Finset.mem_univ j⟩
          exact (Finset.mem_filter.mp hmem).2
        exact (hL₀_mem_iff (t, j)).mpr ⟨hj_occ, SimpleGraph.Reachable.refl t⟩
      have hlam0_mem : (L₀, C₀) ∈ T.labelsOf ω := by
        unfold FiniteSphericalTriangulation.labelsOf
        refine Finset.mem_biUnion.mpr ⟨L₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL₀_circ, hL₀_sub⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨(t, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_notL₀⟩, rfl⟩
      rw [Finset.sum_eq_single (L₀, C₀)]
      · have hZ0 : T.Zval ω L₀ (C₀ : Set (T.F × Fin 3)) t = omega3 ^ j₀.val := by
          unfold FiniteSphericalTriangulation.Zval
          have hpt : ∀ j : Fin 3,
              omega3 ^ j.val * (if T.dualEdgeOfSpoke (t, j) ∉ L₀ ∧
                  (t, j) ∈ (C₀ : Set (T.F × Fin 3)) ∧
                  T.IsSimpleDualCircuit L₀ ∧ L₀ ⊆ T.occupiedDualEdges ω then (1 : ℂ) else 0) =
                if j = j₀ then omega3 ^ j.val else 0 := by
            intro j
            by_cases hj : j = j₀
            · subst hj
              have hmemC : (t, j) ∈ (C₀ : Set (T.F × Fin 3)) := by
                simp only [C₀, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
                exact spokeInSameComp_refl T L₀ hj₀_notL₀
              simp [hj₀_notL₀, hmemC, hL₀_circ, hL₀_sub]
            · have hinL : T.dualEdgeOfSpoke (t, j) ∈ L₀ := hother_in_L₀ j hj
              simp [hj, hinL]
          trans (∑ j : Fin 3, if j = j₀ then omega3 ^ j.val else 0)
          · refine Finset.sum_congr rfl fun j _ => ?_; convert hpt j
          · simp
        rw [hZ0, map_pow]
        have hunit : omega3 * starRingEnd ℂ omega3 = 1 := by
          rw [Complex.mul_conj, omega3_normSq]; norm_num
        rw [← mul_pow, hunit, one_pow]
      · intro lam hlam hne
        by_cases hL : lam.1 = L₀
        · have hCne : lam.2 ≠ C₀ := fun hC => hne (Prod.ext hL hC)
          have hnotC : (t, j₀) ∉ (lam.2 : Set (T.F × Fin 3)) := by
            intro hmem
            unfold FiniteSphericalTriangulation.labelsOf at hlam
            rcases Finset.mem_biUnion.mp hlam with ⟨L', _, hm1⟩
            rcases Finset.mem_image.mp hm1 with ⟨d, _, hEq⟩
            have hL' : L' = L₀ := (Prod.mk.inj hEq).1.trans hL
            have hC' : lam.2 = Finset.univ.filter (fun d' => T.spokeInSameComp L₀ d d') := by
              rw [← (Prod.mk.inj hEq).2, hL']
            rw [Finset.mem_coe, hC', Finset.mem_filter] at hmem
            apply hCne
            rw [hC']; ext d'
            simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => spokeInSameComp_trans T L₀ (spokeInSameComp_symm T L₀ hmem.2) h,
                   fun h => spokeInSameComp_trans T L₀ hmem.2 h⟩
          have hZzero : T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t = 0 := by
            unfold FiniteSphericalTriangulation.Zval
            apply Finset.sum_eq_zero
            intro j _
            have hcond : ¬ (T.dualEdgeOfSpoke (t, j) ∉ lam.1 ∧
                (t, j) ∈ (lam.2 : Set (T.F × Fin 3)) ∧
                T.IsSimpleDualCircuit lam.1 ∧ lam.1 ⊆ T.occupiedDualEdges ω) := by
              rintro ⟨hnotL, hinC, _, _⟩
              by_cases hj : j = j₀
              · subst hj; exact hnotC hinC
              · rw [hL] at hnotL; exact hnotL (hother_in_L₀ j hj)
            convert mul_zero (omega3 ^ j.val)
            exact if_neg hcond
          rw [hZzero, zero_mul]
        · have hnot_on : ¬ T.vertexOnDualSet lam.1 t := by
            intro hon
            unfold FiniteSphericalTriangulation.labelsOf at hlam
            rcases Finset.mem_biUnion.mp hlam with ⟨L', hL', hm1⟩
            rcases Finset.mem_image.mp hm1 with ⟨_, _, hEq⟩
            have hL1 : lam.1 = L' := (Prod.mk.inj hEq).1.symm
            rw [hL1] at hon hL
            exact hL (hL₀_uniq L' (Finset.mem_filter.mp hL').2.1 (Finset.mem_filter.mp hL').2.2 hon)
          rw [hZ_zero_of_not_on lam.1 lam.2 hlam hnot_on, zero_mul]
      · intro h; exact (h hlam0_mem).elim
  simp_rw [hω_val]
  have hsum_cast : (∑ ω : T.V → Bool, if isMono ω then (0 : ℂ) else 1) =
      ((Finset.univ.filter (fun ω : T.V → Bool => ¬ isMono ω)).card : ℂ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ω _ => by by_cases h : isMono ω <;> simp [h]
  rw [hsum_cast]
  let S₃ : Finset T.V := {T.verts t 0, T.verts t 1, T.verts t 2}
  have h01 : T.verts t 0 ≠ T.verts t 1 := fun h => absurd (T.verts_injective t h) (by decide)
  have h02 : T.verts t 0 ≠ T.verts t 2 := fun h => absurd (T.verts_injective t h) (by decide)
  have h12 : T.verts t 1 ≠ T.verts t 2 := fun h => absurd (T.verts_injective t h) (by decide)
  have hS₃_card : S₃.card = 3 := by simp [S₃, h01, h02, h12]
  let splitEquiv : (T.V → Bool) ≃ ((Fin 3 → Bool) × ({v : T.V // v ∉ S₃} → Bool)) :=
    { toFun := fun ω => (fun j => ω (T.verts t j), fun v => ω v.1)
      invFun := fun ⟨f, g⟩ v =>
        if h0 : v = T.verts t 0 then f 0
        else if h1 : v = T.verts t 1 then f 1
        else if h2 : v = T.verts t 2 then f 2
        else g ⟨v, by simp [S₃, h0, h1, h2]⟩
      left_inv := fun ω => by
        ext v
        dsimp only
        by_cases h0 : v = T.verts t 0
        · subst h0; simp
        · by_cases h1 : v = T.verts t 1
          · subst h1; simp [h01.symm]
          · by_cases h2 : v = T.verts t 2
            · subst h2; simp [h02.symm, h12.symm]
            · simp [h0, h1, h2]
      right_inv := fun ⟨f, g⟩ => by
        apply Prod.ext
        · ext j
          dsimp only
          fin_cases j
          · simp
          · simp [h01.symm]
          · simp [h02.symm, h12.symm]
        · ext ⟨v, hv⟩
          dsimp only
          have hv' : v ≠ T.verts t 0 ∧ v ≠ T.verts t 1 ∧ v ≠ T.verts t 2 := by
            simp only [S₃, Finset.mem_insert, Finset.mem_singleton, not_or] at hv; exact hv
          simp [hv'.1, hv'.2.1, hv'.2.2] }
  have hcard_bichrom :
      (Finset.univ.filter (fun ω : T.V → Bool => ¬ isMono ω)).card * 4 =
        3 * 2 ^ Fintype.card T.V := by
    have hbij : (Finset.univ.filter (fun ω : T.V → Bool => ¬ isMono ω)).card =
        ((Finset.univ.filter (fun f : Fin 3 → Bool => ¬ (f 0 = f 1 ∧ f 1 = f 2))) ×ˢ
          (Finset.univ : Finset ({v : T.V // v ∉ S₃} → Bool))).card := by
      refine Finset.card_bij (fun ω _ => splitEquiv ω) ?_ ?_ ?_
      · intro ω hω
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact (Finset.mem_filter.mp hω).2
      · intro ω₁ _ ω₂ _ h; exact splitEquiv.injective h
      · rintro ⟨f, g⟩ hfg
        refine ⟨splitEquiv.symm (f, g), ?_, splitEquiv.apply_symm_apply _⟩
        have hf := (Finset.mem_filter.mp (Finset.mem_product.mp hfg).1).2
        have h0 : splitEquiv.symm (f, g) (T.verts t 0) = f 0 := by simp [splitEquiv]
        have h1 : splitEquiv.symm (f, g) (T.verts t 1) = f 1 := by simp [splitEquiv, h01.symm]
        have h2 : splitEquiv.symm (f, g) (T.verts t 2) = f 2 := by simp [splitEquiv, h02.symm, h12.symm]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [isMono, h0, h1, h2] using hf⟩
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
    have h6 : (Finset.univ.filter (fun f : Fin 3 → Bool => ¬ (f 0 = f 1 ∧ f 1 = f 2))).card = 6 := by
      decide
    have hcomp : Fintype.card {v : T.V // v ∉ S₃} = Fintype.card T.V - 3 := by
      have h1 : Fintype.card {v : T.V // v ∉ S₃} = (Finset.univ \ S₃).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_of_bijective (f := fun v : {v : T.V // v ∉ S₃} =>
          (⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩⟩ : ↥(Finset.univ \ S₃)))
          ⟨fun a b h => Subtype.ext (Subtype.mk.inj h),
           fun ⟨v, hv⟩ => ⟨⟨v, (Finset.mem_sdiff.mp hv).2⟩, rfl⟩⟩
      rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hS₃_card]
    have hge3 : 3 ≤ Fintype.card T.V := by
      calc 3 = S₃.card := hS₃_card.symm
        _ ≤ (Finset.univ : Finset T.V).card := Finset.card_le_card (Finset.subset_univ S₃)
        _ = Fintype.card T.V := Finset.card_univ
    rw [h6, hcomp]
    have hpow : 2 ^ Fintype.card T.V = 8 * 2 ^ (Fintype.card T.V - 3) := by
      conv_lhs => rw [show Fintype.card T.V = (Fintype.card T.V - 3) + 3 by omega, pow_add]
      ring
    rw [hpow]; ring
  have hcast : ((Finset.univ.filter (fun ω : T.V → Bool => ¬ isMono ω)).card : ℂ) * 4 =
      3 * (2 ^ Fintype.card T.V : ℂ) := by exact_mod_cast hcard_bichrom
  have h2ne : ((2 ^ Fintype.card T.V : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero (Fintype.card T.V) (by norm_num : (2 : ℝ) ≠ 0))
  have h2eq : ((2 ^ Fintype.card T.V : ℝ) : ℂ) = (2 ^ Fintype.card T.V : ℂ) := by push_cast; rfl
  rw [Complex.ofReal_div, Complex.ofReal_one, h2eq]
  rw [h2eq] at h2ne
  field_simp [h2ne]
  linear_combination hcast

/-! ### Part 3: Off-Diagonal Orthogonality `innerZ_off_diag` (`⟨Z_t, Z_u⟩ = 0` for `t ≠ u`) -/

/-- **Off-diagonal orthogonality (`t ≠ u`)**: `⟨Z_t, Z_u⟩ = 0`. -/
theorem innerZ_off_diag (T : FiniteSphericalTriangulation) {t u : T.F} (htu : t ≠ u) :
    T.innerZ t u = 0 := by
  let Ω : Finset (Finset (Sym2 T.F)) := twoDefectSubgraphs T (t, 0) (u, 0)
  have hne_jk : ∀ j k : Fin 3, (t, j) ≠ (u, k) := fun j k h => htu (Prod.mk.inj h).1
  have hΩ_eq : ∀ j k : Fin 3, twoDefectSubgraphs T (t, j) (u, k) = Ω := by
    intro j k
    ext M
    simp only [Ω, twoDefectSubgraphs, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hsub, hdef⟩
      refine ⟨hsub, (isTwoDefectMid_iff_bdry T (hne_jk 0 0) hsub).mpr ?_⟩
      exact (isTwoDefectMid_iff_bdry T (hne_jk j k) hsub).mp hdef
    · rintro ⟨hsub, hdef⟩
      refine ⟨hsub, (isTwoDefectMid_iff_bdry T (hne_jk j k) hsub).mpr ?_⟩
      exact (isTwoDefectMid_iff_bdry T (hne_jk 0 0) hsub).mp hdef
  have hinner_eq : T.innerZ t u =
      ((1 / (Ω.card : ℝ) : ℝ) : ℂ) *
        ∑ M ∈ Ω,
          ∑ L ∈ (Finset.univ.filter (fun L : Finset (Sym2 T.F) => T.IsSimpleDualCircuit L ∧ L ⊆ M)),
            ∑ j : Fin 3, ∑ k : Fin 3,
              if T.dualEdgeOfSpoke (t, j) ∉ L ∧ T.dualEdgeOfSpoke (u, k) ∉ L then
                omega3 ^ j.val * starRingEnd ℂ (omega3 ^ k.val)
              else 0 := by
    unfold FiniteSphericalTriangulation.innerZ
    have hK : ∀ j k : Fin 3, ((T.Kcorr (t, j) (u, k) : ℝ) : ℂ) =
        ((1 / (Ω.card : ℝ) : ℝ) : ℂ) *
          ∑ M ∈ Ω,
            ∑ L ∈ (Finset.univ.filter (fun L : Finset (Sym2 T.F) => T.IsSimpleDualCircuit L ∧ L ⊆ M)),
              if T.dualEdgeOfSpoke (t, j) ∉ L ∧ T.dualEdgeOfSpoke (u, k) ∉ L then (1 : ℂ) else 0 := by
      intro j k
      rw [two_defect_representation T (t, j) (u, k) (hne_jk j k), hΩ_eq j k]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun M _ => ?_
      have hfilt : Finset.univ.filter (fun L : Finset (Sym2 T.F) =>
          IsCircuitOfDefect T (t, j) (u, k) M L) =
          (Finset.univ.filter (fun L : Finset (Sym2 T.F) => T.IsSimpleDualCircuit L ∧ L ⊆ M)).filter
            (fun L => T.dualEdgeOfSpoke (t, j) ∉ L ∧ T.dualEdgeOfSpoke (u, k) ∉ L) := by
        ext L
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
        simp only [IsCircuitOfDefect, Finset.mem_univ, true_and, and_assoc]
      have hcard_eq : (Finset.univ.filter (fun L : Finset (Sym2 T.F) =>
          IsCircuitOfDefect T (t, j) (u, k) M L)).card =
          ((Finset.univ.filter (fun L : Finset (Sym2 T.F) => T.IsSimpleDualCircuit L ∧ L ⊆ M)).filter
            (fun L => T.dualEdgeOfSpoke (t, j) ∉ L ∧ T.dualEdgeOfSpoke (u, k) ∉ L)).card :=
        congrArg Finset.card hfilt
      change ((Finset.univ.filter (fun L : Finset (Sym2 T.F) =>
          IsCircuitOfDefect T (t, j) (u, k) M L)).card : ℂ) = _
      rw [hcard_eq, ← Finset.sum_filter]
      simp
    simp_rw [hK]
    have h1 : ∀ j k : Fin 3,
        omega3 ^ j.val * starRingEnd ℂ (omega3 ^ k.val) *
          (((1 / (Ω.card : ℝ) : ℝ) : ℂ) *
            ∑ M ∈ Ω, ∑ L ∈ Finset.univ.filter (fun L : Finset (Sym2 T.F) => T.IsSimpleDualCircuit L ∧ L ⊆ M),
              if T.dualEdgeOfSpoke (t, j) ∉ L ∧ T.dualEdgeOfSpoke (u, k) ∉ L then (1 : ℂ) else 0) =
        ((1 / (Ω.card : ℝ) : ℝ) : ℂ) *
          ∑ M ∈ Ω, ∑ L ∈ Finset.univ.filter (fun L : Finset (Sym2 T.F) => T.IsSimpleDualCircuit L ∧ L ⊆ M),
            if T.dualEdgeOfSpoke (t, j) ∉ L ∧ T.dualEdgeOfSpoke (u, k) ∉ L then
              omega3 ^ j.val * starRingEnd ℂ (omega3 ^ k.val)
            else 0 := by
      intro j k
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun L _ => ?_
      split_ifs <;> ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    have hswap1 : ∀ (f : Fin 3 → Fin 3 → Finset (Sym2 T.F) → ℂ),
        (∑ j : Fin 3, ∑ k : Fin 3, ∑ M ∈ Ω, f j k M) =
        ∑ M ∈ Ω, ∑ j : Fin 3, ∑ k : Fin 3, f j k M := fun f => by
      trans (∑ j : Fin 3, ∑ M ∈ Ω, ∑ k : Fin 3, f j k M)
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap1]
    refine Finset.sum_congr rfl fun M _ => ?_
    trans (∑ j : Fin 3, ∑ L ∈ Finset.univ.filter (fun L : Finset (Sym2 T.F) => T.IsSimpleDualCircuit L ∧ L ⊆ M),
        ∑ k : Fin 3, if T.dualEdgeOfSpoke (t, j) ∉ L ∧ T.dualEdgeOfSpoke (u, k) ∉ L then
          omega3 ^ j.val * starRingEnd ℂ (omega3 ^ k.val) else 0)
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [hinner_eq]
  suffices hM_zero : ∀ M ∈ Ω,
      ∑ L ∈ Finset.univ.filter (fun L : Finset (Sym2 T.F) => T.IsSimpleDualCircuit L ∧ L ⊆ M),
        ∑ j : Fin 3, ∑ k : Fin 3,
          (if T.dualEdgeOfSpoke (t, j) ∉ L ∧ T.dualEdgeOfSpoke (u, k) ∉ L then
            omega3 ^ j.val * starRingEnd ℂ (omega3 ^ k.val)
          else 0) = 0 by
    rw [Finset.sum_eq_zero hM_zero, mul_zero]
  intro M hM
  have hMsub : M ⊆ T.dualGraph.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1
  have hMbdry : dualBdryMap T (edgeInd T M) = Pi.single (M := fun _ => ZMod 2) t 1 + Pi.single u 1 :=
    (isTwoDefectMid_iff_bdry T (hne_jk 0 0) hMsub).mp (Finset.mem_filter.mp hM).2
  have hMdeg_parity : ∀ f : T.F,
      ((Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ M)).card : ZMod 2) =
        if f = t ∨ f = u then 1 else 0 := by
    intro f
    have hval := congrFun hMbdry f
    simp only [dualBdryMap, LinearMap.coe_mk, AddHom.coe_mk, edgeInd, Pi.add_apply, Pi.single_apply] at hval
    have hcast : ((Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ M)).card : ZMod 2) =
        ∑ j : Fin 3, if T.dualEdgeOfSpoke (f, j) ∈ M then (1 : ZMod 2) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [hcast, hval]
    by_cases hft : f = t
    · subst hft; simp [htu]
    · by_cases hfu : f = u
      · subst hfu; simp [hft]
      · simp [hft, hfu]
  have hMdeg_other : ∀ f : T.F, f ≠ t → f ≠ u →
      (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ M)).card = 0 ∨
      (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ M)).card = 2 := by
    intro f hft hfu
    have hp := hMdeg_parity f
    simp only [hft, hfu, or_self, ↓reduceIte] at hp
    have hle : (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ M)).card ≤ 3 :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hdiv : 2 ∣ (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ M)).card :=
      (ZMod.natCast_eq_zero_iff _ 2).mp hp
    omega
  have hMdeg_tu : ∀ f : T.F, f = t ∨ f = u →
      (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ M)).card = 1 ∨
      (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ M)).card = 3 := by
    intro f htu_f
    have hp := hMdeg_parity f
    simp only [htu_f, ↓reduceIte] at hp
    have hle : (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ M)).card ≤ 3 :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hndiv : ¬ (2 ∣ (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ M)).card) := by
      intro hd
      have hz := (ZMod.natCast_eq_zero_iff _ 2).mpr hd
      rw [hp] at hz
      exact (by decide : (1 : ZMod 2) ≠ 0) hz
    omega
  let circuitsM := Finset.univ.filter (fun L : Finset (Sym2 T.F) => T.IsSimpleDualCircuit L ∧ L ⊆ M)
  let both := circuitsM.filter (fun L => T.vertexOnDualSet L t ∧ T.vertexOnDualSet L u)
  let rest := circuitsM.filter (fun L => ¬ (T.vertexOnDualSet L t ∧ T.vertexOnDualSet L u))
  have hsplit_sum :
      (∑ L ∈ circuitsM, ∑ j : Fin 3, ∑ k : Fin 3,
        if T.dualEdgeOfSpoke (t, j) ∉ L ∧ T.dualEdgeOfSpoke (u, k) ∉ L then
          omega3 ^ j.val * starRingEnd ℂ (omega3 ^ k.val) else 0) =
      (∑ L ∈ both, ∑ j : Fin 3, ∑ k : Fin 3,
        if T.dualEdgeOfSpoke (t, j) ∉ L ∧ T.dualEdgeOfSpoke (u, k) ∉ L then
          omega3 ^ j.val * starRingEnd ℂ (omega3 ^ k.val) else 0) +
      (∑ L ∈ rest, ∑ j : Fin 3, ∑ k : Fin 3,
        if T.dualEdgeOfSpoke (t, j) ∉ L ∧ T.dualEdgeOfSpoke (u, k) ∉ L then
          omega3 ^ j.val * starRingEnd ℂ (omega3 ^ k.val) else 0) :=
    (Finset.sum_filter_add_sum_filter_not circuitsM _ _).symm
  rw [hsplit_sum]
  have hrest_zero :
      ∑ L ∈ rest, ∑ j : Fin 3, ∑ k : Fin 3,
        (if T.dualEdgeOfSpoke (t, j) ∉ L ∧ T.dualEdgeOfSpoke (u, k) ∉ L then
          omega3 ^ j.val * starRingEnd ℂ (omega3 ^ k.val) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro L hL
    have hnotboth : ¬ (T.vertexOnDualSet L t ∧ T.vertexOnDualSet L u) := (Finset.mem_filter.mp hL).2
    have hsum_w : ∑ j : Fin 3, omega3 ^ j.val = 0 := by rw [Fin.sum_univ_three]; simpa using omega3_sum_zero
    have hsum_wc : ∑ k : Fin 3, starRingEnd ℂ (omega3 ^ k.val) = 0 := by
      rw [← map_sum, hsum_w, map_zero]
    by_cases htL : T.vertexOnDualSet L t
    · have huL : ¬ T.vertexOnDualSet L u := fun h => hnotboth ⟨htL, h⟩
      have hall_u : ∀ k : Fin 3, T.dualEdgeOfSpoke (u, k) ∉ L := fun k h => huL ⟨k, h⟩
      apply Finset.sum_eq_zero; intro j _
      by_cases hj : T.dualEdgeOfSpoke (t, j) ∉ L
      · have hpt : ∀ k : Fin 3,
            (if T.dualEdgeOfSpoke (t, j) ∉ L ∧ T.dualEdgeOfSpoke (u, k) ∉ L then
              omega3 ^ j.val * starRingEnd ℂ (omega3 ^ k.val) else 0) =
              omega3 ^ j.val * starRingEnd ℂ (omega3 ^ k.val) := fun k => if_pos ⟨hj, hall_u k⟩
        simp_rw [hpt, ← Finset.mul_sum, hsum_wc, mul_zero]
      · simp [hj]
    · have hall_t : ∀ j : Fin 3, T.dualEdgeOfSpoke (t, j) ∉ L := fun j h => htL ⟨j, h⟩
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro k _
      by_cases hk : T.dualEdgeOfSpoke (u, k) ∉ L
      · have hpt : ∀ j : Fin 3,
            (if T.dualEdgeOfSpoke (t, j) ∉ L ∧ T.dualEdgeOfSpoke (u, k) ∉ L then
              omega3 ^ j.val * starRingEnd ℂ (omega3 ^ k.val) else 0) =
              omega3 ^ j.val * starRingEnd ℂ (omega3 ^ k.val) := fun j => if_pos ⟨hall_t j, hk⟩
        simp_rw [hpt, ← Finset.sum_mul, hsum_w, zero_mul]
      · simp [hk]
  rw [hrest_zero, add_zero]
  by_cases hboth_empty : both = ∅
  · rw [hboth_empty, Finset.sum_empty]
  rcases Finset.nonempty_iff_ne_empty.mpr hboth_empty with ⟨L₀, hL₀_mem⟩
  have hL₀_circ : T.IsSimpleDualCircuit L₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀_mem).1).2.1
  have hL₀_sub : L₀ ⊆ M := (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀_mem).1).2.2
  have hL₀_tu : T.vertexOnDualSet L₀ t ∧ T.vertexOnDualSet L₀ u := (Finset.mem_filter.mp hL₀_mem).2
  have hM_all_tu : ∀ f : T.F, f = t ∨ f = u → ∀ j : Fin 3, T.dualEdgeOfSpoke (f, j) ∈ M := by
    intro f hf j
    have hL₀_f : T.vertexOnDualSet L₀ f := by rcases hf with rfl | rfl; exact hL₀_tu.1; exact hL₀_tu.2
    have hdeg2 : (Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (f, k) ∈ L₀)).card = 2 := by
      rcases hL₀_circ.2.2.1 f with h0 | h2
      · exfalso; rcases hL₀_f with ⟨k, hk⟩; exact deg_eq_zero_imp_not_mem h0 k hk
      · exact h2
    have h2 : 2 ≤ (Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (f, k) ∈ M)).card := by
      rw [← hdeg2]
      exact Finset.card_le_card (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ k, hL₀_sub (Finset.mem_filter.mp hk).2⟩)
    have h3 : (Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (f, k) ∈ M)).card = 3 := by
      rcases hMdeg_tu f hf with h1 | h3 <;> omega
    have huniv : Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (f, k) ∈ M) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [h3, Fintype.card_fin])
    have hj_mem : j ∈ Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (f, k) ∈ M) := by
      rw [huniv]; exact Finset.mem_univ j
    exact (Finset.mem_filter.mp hj_mem).2
  let ctx : ThetaCtx T t u :=
    { htu := htu, M := M, hMsub := hMsub, hMdeg_other := hMdeg_other, hM_all_tu := hM_all_tu,
      L₀ := L₀, hL₀_circ := hL₀_circ, hL₀_sub := hL₀_sub, hL₀_tu := hL₀_tu }
  exact ctx.both_circuits_sum_zero

/-- **Proposition 2.4 (`prop:finite-orthogonality`)**:
`⟨Z_t, Z_u⟩ = (3/4) δ_{t,u}` for all `t, u ∈ F_sph`. -/
theorem finite_orthogonality (T : FiniteSphericalTriangulation) (t u : T.F) :
    T.innerZ t u = if t = u then (3 / 4 : ℂ) else 0 := by
  by_cases h : t = u
  · subst h; simp [innerZ_diag]
  · simp [h, innerZ_off_diag T h]

end PercolationRSW
