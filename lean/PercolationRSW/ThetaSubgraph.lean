-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import PercolationRSW.TriangleArea
public import PercolationRSW.EvenSubgraph
public import PercolationRSW.RotationEuler

@[expose] public section

/-!
# Theta-Subgraph Planarity and Off-Diagonal Cancellation Helper

Modular helper for Proposition 2.4 (`PercolationRSW.FiniteOrthogonality.innerZ_off_diag`):
given a `{t, u}`-two-defect dual subgraph `M` (`t ≠ u`) containing at least one simple dual
circuit `L₀` visiting both `t` and `u`, shows that:
1. `M` has degree 3 at `t` and `u`, and the 3 maximal degree-2 paths leaving `(t, 0), (t, 1), (t, 2)`
   must all reach `u` at `(u, π 0), (u, π 1), (u, π 2)` for a bijection `π : Equiv.Perm (Fin 3)`.
2. By `eulerExcess_eq_zero`, `numCycles_firstReturn`, and `thetaSixPerm_three_cycles_imp_odd`,
   `π` is an odd (orientation-reversing) permutation (`∃ l, ∀ j, π j = l - j`).
3. The circuits `L ⊆ M` visiting both `t` and `u` are precisely the 3 unions of pairs of these
   paths, so their Fourier sum equals `∑ j, ω^j conj(ω^{π j}) = 0`.
-/

namespace PercolationRSW

open scoped BigOperators ComplexConjugate Classical
open FiniteSphericalTriangulation

private lemma omega3_sum_zero' : (1 : ℂ) + omega3 + omega3 ^ 2 = 0 := by
  rw [omega3_sq]; exact one_add_omega3_add_sq

lemma deg_eq_zero_imp_not_mem {α : Type*} [Fintype α] {P : α → Prop}
    [DecidablePred P] (h0 : (Finset.univ.filter P).card = 0) (a : α) : ¬ P a := by
  intro ha
  have hpos := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  omega

lemma sum_omega_odd_perm (π : Equiv.Perm (Fin 3))
    (hodd : ∃ l : Fin 3, ∀ j : Fin 3, π j = l - j) :
    ∑ j : Fin 3, omega3 ^ j.val * starRingEnd ℂ (omega3 ^ (π j).val) = 0 := by
  rcases hodd with ⟨l, hl⟩
  have hconj : starRingEnd ℂ omega3 = omega3 ^ 2 := omega3_sq.symm
  have hsum : 1 + omega3 + omega3 ^ 2 = 0 := omega3_sum_zero'
  have h3 : omega3 ^ 3 = 1 := omega3_cube
  rw [Fin.sum_univ_three]
  simp only [hl, map_pow, hconj]
  fin_cases l
  · change 1 * (omega3 ^ 2) ^ ((0 : Fin 3) - 0).val +
        omega3 ^ 1 * (omega3 ^ 2) ^ ((0 : Fin 3) - 1).val +
        omega3 ^ 2 * (omega3 ^ 2) ^ ((0 : Fin 3) - 2).val = 0
    have h00 : ((0 : Fin 3) - 0).val = 0 := rfl
    have h01 : ((0 : Fin 3) - 1).val = 2 := rfl
    have h02 : ((0 : Fin 3) - 2).val = 1 := rfl
    rw [h00, h01, h02]
    linear_combination hsum + (omega3 ^ 2 + omega3) * (h3 - 1)
  · change 1 * (omega3 ^ 2) ^ ((1 : Fin 3) - 0).val +
        omega3 ^ 1 * (omega3 ^ 2) ^ ((1 : Fin 3) - 1).val +
        omega3 ^ 2 * (omega3 ^ 2) ^ ((1 : Fin 3) - 2).val = 0
    have h10 : ((1 : Fin 3) - 0).val = 1 := rfl
    have h11 : ((1 : Fin 3) - 1).val = 0 := rfl
    have h12 : ((1 : Fin 3) - 2).val = 2 := rfl
    rw [h10, h11, h12]
    linear_combination hsum + (omega3 ^ 3 + 1) * (h3 - 1)
  · change 1 * (omega3 ^ 2) ^ ((2 : Fin 3) - 0).val +
        omega3 ^ 1 * (omega3 ^ 2) ^ ((2 : Fin 3) - 1).val +
        omega3 ^ 2 * (omega3 ^ 2) ^ ((2 : Fin 3) - 2).val = 0
    have h20 : ((2 : Fin 3) - 0).val = 2 := rfl
    have h21 : ((2 : Fin 3) - 1).val = 1 := rfl
    have h22 : ((2 : Fin 3) - 2).val = 0 := rfl
    rw [h20, h21, h22]
    linear_combination hsum + (omega3 + 1) * (h3 - 1)

/-- Context for a `{t, u}`-two-defect dual subgraph `M` having degree 3 at `t, u`, even degree
elsewhere, and containing at least one simple dual circuit `L₀` visiting both `t` and `u`. -/
structure ThetaCtx (T : FiniteSphericalTriangulation) (t u : T.F) where
  htu : t ≠ u
  M : Finset (Sym2 T.F)
  hMsub : M ⊆ T.dualGraph.edgeFinset
  hMdeg_other : ∀ f : T.F, f ≠ t → f ≠ u →
    (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ M)).card = 0 ∨
    (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ M)).card = 2
  hM_all_tu : ∀ f : T.F, f = t ∨ f = u → ∀ j : Fin 3, T.dualEdgeOfSpoke (f, j) ∈ M
  L₀ : Finset (Sym2 T.F)
  hL₀_circ : T.IsSimpleDualCircuit L₀
  hL₀_sub : L₀ ⊆ M
  hL₀_tu : T.vertexOnDualSet L₀ t ∧ T.vertexOnDualSet L₀ u

namespace ThetaCtx

variable {T : FiniteSphericalTriangulation} {t u : T.F} (C : ThetaCtx T t u)

def S₆ : Finset (dualDarts T C.M) :=
  Finset.univ.filter (fun d => d.1.1 = t ∨ d.1.1 = u)

def mkS₆ : Bool × Fin 3 → C.S₆
  | (false, j) => ⟨⟨(t, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.hM_all_tu t (Or.inl rfl) j⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
  | (true, k) => ⟨⟨(u, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.hM_all_tu u (Or.inr rfl) k⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩⟩

noncomputable def mTime (x : C.S₆) : ℕ :=
  firstReturnTime (phiE T C.M) C.S₆ x

lemma mTime_pos (x : C.S₆) : 0 < C.mTime x :=
  firstReturnTime_pos (phiE T C.M) C.S₆ x

lemma mTime_in (x : C.S₆) : ((phiE T C.M) ^ C.mTime x) x.1 ∈ C.S₆ :=
  firstReturnTime_mem (phiE T C.M) C.S₆ x

lemma mTime_min (x : C.S₆) {i : ℕ} (hi1 : 0 < i) (hi2 : i < C.mTime x) :
    ((phiE T C.M) ^ i) x.1 ∉ C.S₆ :=
  firstReturnTime_min (phiE T C.M) C.S₆ x hi1 hi2

lemma sigmaE_face (d : dualDarts T C.M) : (sigmaE T C.M d).1.1 = d.1.1 := by
  simp only [sigmaE, Equiv.coe_fn_mk]; split_ifs <;> rfl

lemma phiE_face (d : dualDarts T C.M) : (phiE T C.M d).1.1 = (T.oppSpoke d.1).1 :=
  C.sigmaE_face (alphaE T C.M d)

lemma deg_L_eq2 {L : Finset (Sym2 T.F)} {f : T.F}
    (hLc : T.IsSimpleDualCircuit L) (hfL : T.vertexOnDualSet L f) :
    (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ L)).card = 2 := by
  rcases hLc.2.2.1 f with h0 | h2
  · exfalso; rcases hfL with ⟨j, hj⟩
    exact deg_eq_zero_imp_not_mem h0 j hj
  · exact h2

lemma deg2_sigma (d : dualDarts T C.M) (hd_not : d ∉ C.S₆) :
    sigmaE T C.M d ≠ d ∧ sigmaE T C.M (sigmaE T C.M d) = d ∧
    ∀ L : Finset (Sym2 T.F), T.IsSimpleDualCircuit L → L ⊆ C.M →
      (T.dualEdgeOfSpoke (sigmaE T C.M d).1 ∈ L ↔ T.dualEdgeOfSpoke d.1 ∈ L) := by
  rcases d with ⟨⟨f, j⟩, hd⟩
  have hft : f ≠ t := fun h => hd_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
  have hfu : f ≠ u := fun h => hd_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)
  have hdM : T.dualEdgeOfSpoke (f, j) ∈ C.M := (Finset.mem_filter.mp hd).2
  have hdeg2 : (Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (f, k) ∈ C.M)).card = 2 := by
    rcases C.hMdeg_other f hft hfu with h0 | h2
    · exfalso; exact deg_eq_zero_imp_not_mem h0 j hdM
    · exact h2
  have hxor : (T.dualEdgeOfSpoke (f, j + 1) ∈ C.M ∧ T.dualEdgeOfSpoke (f, j + 2) ∉ C.M) ∨
      (T.dualEdgeOfSpoke (f, j + 1) ∉ C.M ∧ T.dualEdgeOfSpoke (f, j + 2) ∈ C.M) := by
    have hsplit3 : (Finset.univ : Finset (Fin 3)) = {j, j + 1, j + 2} := by fin_cases j <;> decide
    have hj1 : j + 1 ≠ j := by fin_cases j <;> decide
    have hj2 : j + 2 ≠ j := by fin_cases j <;> decide
    have h12 : j + 1 ≠ j + 2 := by fin_cases j <;> decide
    rw [Finset.card_filter, hsplit3, Finset.sum_insert (by simp [hj1.symm, hj2.symm]),
        Finset.sum_insert (by simp [h12]), Finset.sum_singleton] at hdeg2
    by_cases h1 : T.dualEdgeOfSpoke (f, j + 1) ∈ C.M <;>
      by_cases h2 : T.dualEdgeOfSpoke (f, j + 2) ∈ C.M <;> simp [hdM, h1, h2] at hdeg2 ⊢
  have hL_pair : ∀ (k : Fin 3), k ≠ j → T.dualEdgeOfSpoke (f, k) ∈ C.M →
      ∀ (L : Finset (Sym2 T.F)), T.IsSimpleDualCircuit L → L ⊆ C.M →
        (T.dualEdgeOfSpoke (f, k) ∈ L ↔ T.dualEdgeOfSpoke (f, j) ∈ L) := by
    intro k hkj hkM L hLc hLM
    have hsetM : Finset.univ.filter (fun i : Fin 3 => T.dualEdgeOfSpoke (f, i) ∈ C.M) = {j, k} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hdeg2, Finset.card_pair hkj.symm])).symm
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdM⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkM⟩
    have hsubL : Finset.univ.filter (fun i : Fin 3 => T.dualEdgeOfSpoke (f, i) ∈ L) ⊆ {j, k} := by
      rw [← hsetM]; exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLM (Finset.mem_filter.mp hi).2⟩
    rcases hLc.2.2.1 f with h0 | h2
    · have hnj : T.dualEdgeOfSpoke (f, j) ∉ L := deg_eq_zero_imp_not_mem h0 j
      have hnk : T.dualEdgeOfSpoke (f, k) ∉ L := deg_eq_zero_imp_not_mem h0 k
      simp [hnj, hnk]
    · have h2' : (Finset.univ.filter (fun i : Fin 3 => T.dualEdgeOfSpoke (f, i) ∈ L)).card = 2 := by
        convert h2
      have heq := Finset.eq_of_subset_of_card_le hsubL (by rw [h2', Finset.card_pair hkj.symm])
      have hjm : j ∈ Finset.univ.filter (fun i : Fin 3 => T.dualEdgeOfSpoke (f, i) ∈ L) := by
        rw [heq]; exact Finset.mem_insert_self j {k}
      have hkm : k ∈ Finset.univ.filter (fun i : Fin 3 => T.dualEdgeOfSpoke (f, i) ∈ L) := by
        rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
      have hjL : T.dualEdgeOfSpoke (f, j) ∈ L := (Finset.mem_filter.mp hjm).2
      have hkL : T.dualEdgeOfSpoke (f, k) ∈ L := (Finset.mem_filter.mp hkm).2
      simp [hjL, hkL]
  rcases hxor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hsig : (sigmaE T C.M ⟨(f, j), hd⟩).1 = (f, j + 1) := by simp [sigmaE, h1]
    refine ⟨fun h => (by fin_cases j <;> decide : j + 1 ≠ j) (congrArg Prod.snd (hsig.symm.trans (congrArg Subtype.val h))),
      ?_, fun L hLc hLM => by rw [hsig]; exact hL_pair (j + 1) (by fin_cases j <;> decide) h1 L hLc hLM⟩
    apply Subtype.ext
    have h11 : j + 1 + 1 = j + 2 := by fin_cases j <;> decide
    have h12 : j + 1 + 2 = j := by fin_cases j <;> decide
    simp [sigmaE, h1, h11, h2, h12, hdM]
  · have hsig : (sigmaE T C.M ⟨(f, j), hd⟩).1 = (f, j + 2) := by simp [sigmaE, h1, h2]
    refine ⟨fun h => (by fin_cases j <;> decide : j + 2 ≠ j) (congrArg Prod.snd (hsig.symm.trans (congrArg Subtype.val h))),
      ?_, fun L hLc hLM => by rw [hsig]; exact hL_pair (j + 2) (by fin_cases j <;> decide) h2 L hLc hLM⟩
    apply Subtype.ext
    have h21 : j + 2 + 1 = j := by fin_cases j <;> decide
    simp [sigmaE, h1, h2, h21, hdM]

noncomputable def endDart (x : C.S₆) : C.S₆ :=
  ⟨alphaE T C.M (((phiE T C.M) ^ (C.mTime x - 1)) x.1), by
    have hret := C.mTime_in x
    have hstep : ((phiE T C.M) ^ C.mTime x) x.1 =
        sigmaE T C.M (alphaE T C.M (((phiE T C.M) ^ (C.mTime x - 1)) x.1)) := by
      have hm1 : C.mTime x = (C.mTime x - 1) + 1 := (Nat.sub_add_cancel (C.mTime_pos x)).symm
      conv_lhs => rw [hm1, pow_succ', Equiv.Perm.mul_apply]
      rfl
    rw [hstep] at hret
    have hface := C.sigmaE_face (alphaE T C.M (((phiE T C.M) ^ (C.mTime x - 1)) x.1))
    simp only [S₆, Finset.mem_filter, Finset.mem_univ, true_and] at hret ⊢
    rwa [← hface]⟩

lemma firstRet_eq (x : C.S₆) :
    (firstReturn (phiE T C.M) C.S₆ x).1 = sigmaE T C.M (C.endDart x).1 := by
  change ((phiE T C.M) ^ C.mTime x) x.1 = sigmaE T C.M (alphaE T C.M (((phiE T C.M) ^ (C.mTime x - 1)) x.1))
  have hm1 : C.mTime x = (C.mTime x - 1) + 1 := (Nat.sub_add_cancel (C.mTime_pos x)).symm
  conv_lhs => rw [hm1, pow_succ', Equiv.Perm.mul_apply]
  rfl

noncomputable def pathEdges (x : C.S₆) : Finset (Sym2 T.F) :=
  (Finset.range (C.mTime x)).image (fun i => T.dualEdgeOfSpoke (((phiE T C.M) ^ i) x.1).1)

lemma rev_walk (x : C.S₆) (i : ℕ) (hi : i < C.mTime x) :
    ((phiE T C.M) ^ i) (C.endDart x).1 = alphaE T C.M (((phiE T C.M) ^ (C.mTime x - 1 - i)) x.1) := by
  induction i with
  | zero => simp [endDart]
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
    have hα_cancel : alphaE T C.M (alphaE T C.M (((phiE T C.M) ^ (C.mTime x - 1 - i)) x.1)) =
        ((phiE T C.M) ^ (C.mTime x - 1 - i)) x.1 := Subtype.ext (T.oppSpoke_invol _)
    change sigmaE T C.M (alphaE T C.M (alphaE T C.M (((phiE T C.M) ^ (C.mTime x - 1 - i)) x.1))) = _
    rw [hα_cancel]
    have hnotS₆ : ((phiE T C.M) ^ (C.mTime x - 1 - i)) x.1 ∉ C.S₆ :=
      C.mTime_min x (by omega) (by omega)
    have hprev : ((phiE T C.M) ^ (C.mTime x - 1 - i)) x.1 =
        sigmaE T C.M (alphaE T C.M (((phiE T C.M) ^ (C.mTime x - 1 - (i + 1))) x.1)) := by
      have hstep : C.mTime x - 1 - i = (C.mTime x - 1 - (i + 1)) + 1 := by omega
      rw [hstep, pow_succ', Equiv.Perm.mul_apply]; rfl
    have hnot_prev : alphaE T C.M (((phiE T C.M) ^ (C.mTime x - 1 - (i + 1))) x.1) ∉ C.S₆ := by
      intro hmem
      have hface := C.sigmaE_face (alphaE T C.M (((phiE T C.M) ^ (C.mTime x - 1 - (i + 1))) x.1))
      apply hnotS₆; rw [hprev]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hface ▸ (Finset.mem_filter.mp hmem).2⟩
    rw [hprev]
    exact (C.deg2_sigma _ hnot_prev).2.1

lemma mTime_end (x : C.S₆) : C.mTime (C.endDart x) = C.mTime x := by
  have hhit : ((phiE T C.M) ^ C.mTime x) (C.endDart x).1 ∈ C.S₆ := by
    have hm1 : C.mTime x = (C.mTime x - 1) + 1 := (Nat.sub_add_cancel (C.mTime_pos x)).symm
    rw [hm1, pow_succ', Equiv.Perm.mul_apply, C.rev_walk x (C.mTime x - 1) (by omega),
        show C.mTime x - 1 - (C.mTime x - 1) = 0 by omega, pow_zero, Equiv.Perm.coe_one, id_eq]
    have hα : alphaE T C.M (alphaE T C.M x.1) = x.1 := Subtype.ext (T.oppSpoke_invol _)
    change sigmaE T C.M (alphaE T C.M (alphaE T C.M x.1)) ∈ C.S₆
    rw [hα]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (C.sigmaE_face x.1) ▸ (Finset.mem_filter.mp x.2).2⟩
  have hle : C.mTime (C.endDart x) ≤ C.mTime x :=
    firstReturnTime_le (phiE T C.M) C.S₆ (C.endDart x) (C.mTime_pos x) hhit
  by_contra hne
  have hlt : C.mTime (C.endDart x) < C.mTime x := lt_of_le_of_ne hle hne
  have h1 := C.mTime_in (C.endDart x)
  rw [C.rev_walk x (C.mTime (C.endDart x)) hlt] at h1
  have hpos' : 0 < C.mTime (C.endDart x) := C.mTime_pos (C.endDart x)
  have h2 : ((phiE T C.M) ^ (C.mTime x - C.mTime (C.endDart x))) x.1 ∈ C.S₆ := by
    have hstep : C.mTime x - C.mTime (C.endDart x) = (C.mTime x - 1 - C.mTime (C.endDart x)) + 1 := by omega
    rw [hstep, pow_succ', Equiv.Perm.mul_apply]
    have hface := C.sigmaE_face (alphaE T C.M (((phiE T C.M) ^ (C.mTime x - 1 - C.mTime (C.endDart x))) x.1))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hface ▸ (Finset.mem_filter.mp h1).2⟩
  exact C.mTime_min x (by omega) (by omega) h2

lemma endDart_invol (x : C.S₆) : C.endDart (C.endDart x) = x := by
  apply Subtype.ext
  change alphaE T C.M (((phiE T C.M) ^ (C.mTime (C.endDart x) - 1)) (C.endDart x).1) = x.1
  rw [C.mTime_end x, C.rev_walk x (C.mTime x - 1) (by have := C.mTime_pos x; omega),
      show C.mTime x - 1 - (C.mTime x - 1) = 0 by omega, pow_zero, Equiv.Perm.coe_one, id_eq]
  exact Subtype.ext (T.oppSpoke_invol _)

lemma endDart_ne (x : C.S₆) : C.endDart x ≠ x := by
  intro hEq
  have hm := C.mTime_pos x
  by_cases hodd : C.mTime x % 2 = 1
  · let r := (C.mTime x - 1) / 2
    have h1 := C.rev_walk x r (by omega)
    rw [hEq, show C.mTime x - 1 - r = r by omega] at h1
    exact T.oppSpoke_ne_face _ (congrArg Prod.fst (congrArg Subtype.val h1)).symm
  · let r := C.mTime x / 2
    have h1 := C.rev_walk x r (by omega)
    rw [hEq, show C.mTime x - 1 - r = r - 1 by omega] at h1
    have hstep : ((phiE T C.M) ^ r) x.1 = sigmaE T C.M (alphaE T C.M (((phiE T C.M) ^ (r - 1)) x.1)) := by
      have hr1 : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hr1, pow_succ', Equiv.Perm.mul_apply]
      rfl
    have hnotS₆ : ((phiE T C.M) ^ r) x.1 ∉ C.S₆ := C.mTime_min x (by omega) (by omega)
    have hnot_α : alphaE T C.M (((phiE T C.M) ^ (r - 1)) x.1) ∉ C.S₆ := by rwa [← h1]
    exact (C.deg2_sigma _ hnot_α).1 (hstep.symm.trans h1)

lemma pathEdges_end (x : C.S₆) : C.pathEdges (C.endDart x) = C.pathEdges x := by
  ext e
  simp only [pathEdges, Finset.mem_image, Finset.mem_range, C.mTime_end x]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨C.mTime x - 1 - i, by omega, ?_⟩
    rw [C.rev_walk x i hi]; exact (dualEdgeOfSpoke_opp T _).symm
  · rintro ⟨i, hi, rfl⟩
    refine ⟨C.mTime x - 1 - i, by omega, ?_⟩
    rw [C.rev_walk x (C.mTime x - 1 - i) (by omega), show C.mTime x - 1 - (C.mTime x - 1 - i) = i by omega]
    exact dualEdgeOfSpoke_opp T _

lemma circ_step {L : Finset (Sym2 T.F)} (hLc : T.IsSimpleDualCircuit L) (hLM : L ⊆ C.M)
    (x : C.S₆) (i : ℕ) (hi : i < C.mTime x) :
    T.dualEdgeOfSpoke (((phiE T C.M) ^ i) x.1).1 ∈ L ↔ T.dualEdgeOfSpoke x.1.1 ∈ L := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hnotS₆ : ((phiE T C.M) ^ (i + 1)) x.1 ∉ C.S₆ := C.mTime_min x (Nat.succ_pos i) hi
    have hnot_α : alphaE T C.M (((phiE T C.M) ^ i) x.1) ∉ C.S₆ := by
      intro hmem
      have hface := C.sigmaE_face (alphaE T C.M (((phiE T C.M) ^ i) x.1))
      apply hnotS₆; rw [pow_succ', Equiv.Perm.mul_apply]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hface ▸ (Finset.mem_filter.mp hmem).2⟩
    rw [pow_succ', Equiv.Perm.mul_apply]
    change T.dualEdgeOfSpoke (sigmaE T C.M (alphaE T C.M (((phiE T C.M) ^ i) x.1))).1 ∈ L ↔ _
    rw [(C.deg2_sigma _ hnot_α).2.2 L hLc hLM, show (alphaE T C.M _).1 = T.oppSpoke _ from rfl,
        dualEdgeOfSpoke_opp]
    exact ih (by omega)

lemma circ_end {L : Finset (Sym2 T.F)} (hLc : T.IsSimpleDualCircuit L) (hLM : L ⊆ C.M) (x : C.S₆) :
    T.dualEdgeOfSpoke (C.endDart x).1.1 ∈ L ↔ T.dualEdgeOfSpoke x.1.1 ∈ L := by
  change T.dualEdgeOfSpoke (T.oppSpoke (((phiE T C.M) ^ (C.mTime x - 1)) x.1).1) ∈ L ↔ _
  rw [dualEdgeOfSpoke_opp]
  exact C.circ_step hLc hLM x (C.mTime x - 1) (by have := C.mTime_pos x; omega)

/-- Every `t`-dart pairs with a `u`-dart under `endDart` (no cap at `t`). -/
lemma no_cap (j : Fin 3) : (C.endDart (C.mkS₆ (false, j))).1.1.1 = u := by
  have hmem := (Finset.mem_filter.mp (C.endDart (C.mkS₆ (false, j))).2).2
  rcases hmem with hcap | hu
  · exfalso
    let x := C.mkS₆ (false, j)
    let j₂ : Fin 3 := (C.endDart x).1.1.2
    have hne_j : j₂ ≠ j := fun h => C.endDart_ne x (Subtype.ext (Subtype.ext (Prod.ext hcap h)))
    have hj_iff : T.dualEdgeOfSpoke (t, j₂) ∈ C.L₀ ↔ T.dualEdgeOfSpoke (t, j) ∈ C.L₀ := by
      have h1 : (C.endDart x).1.1 = (t, j₂) := Prod.ext hcap rfl
      have h2 := C.circ_end C.hL₀_circ C.hL₀_sub x
      rw [h1] at h2; exact h2
    have hboth_in : T.dualEdgeOfSpoke (t, j) ∈ C.L₀ ∧ T.dualEdgeOfSpoke (t, j₂) ∈ C.L₀ := by
      by_cases hjL : T.dualEdgeOfSpoke (t, j) ∈ C.L₀
      · exact ⟨hjL, hj_iff.mpr hjL⟩
      · exfalso
        have hj2L : T.dualEdgeOfSpoke (t, j₂) ∉ C.L₀ := fun h => hjL (hj_iff.mp h)
        have hsub : Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (t, k) ∈ C.L₀) ⊆
            Finset.univ \ {j, j₂} := by
          intro k hk; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, true_and, not_or]
          have hkL := (Finset.mem_filter.mp hk).2
          exact ⟨fun h => hjL (h ▸ hkL), fun h => hj2L (h ▸ hkL)⟩
        have hcard := Finset.card_le_card hsub
        have h2 := deg_L_eq2 C.hL₀_circ C.hL₀_tu.1
        have hpair : ({j, j₂} : Finset (Fin 3)).card = 2 := Finset.card_pair hne_j.symm
        have hsd : (Finset.univ \ ({j, j₂} : Finset (Fin 3))).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hpair]
        omega
    let Vp : Finset T.F := (Finset.range (C.mTime x)).image (fun i => (((phiE T C.M) ^ i) x.1).1.1)
    have ht_in_Vp : t ∈ Vp := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (C.mTime_pos x), rfl⟩
    have hu_notin_Vp : u ∉ Vp := by
      intro huV
      rcases Finset.mem_image.mp huV with ⟨i, hi, hui⟩
      have hi0 : i ≠ 0 := by rintro rfl; exact C.htu hui
      exact C.mTime_min x (Nat.pos_of_ne_zero hi0) (Finset.mem_range.mp hi)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hui⟩)
    have hVp_closed : ∀ a b : T.F, (SimpleGraph.fromEdgeSet (C.L₀ : Set (Sym2 T.F))).Adj a b →
        a ∈ Vp → b ∈ Vp := by
      intro a b hab haV
      rcases Finset.mem_image.mp haV with ⟨i, hi, rfl⟩
      have hi_lt : i < C.mTime x := Finset.mem_range.mp hi
      have hab_L₀ : s((((phiE T C.M) ^ i) x.1).1.1, b) ∈ C.L₀ := hab.1
      have hab_dual := C.hL₀_circ.1 hab_L₀
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hab_dual
      rcases hab_dual with ⟨k, hk⟩
      have hab_eq : T.dualEdgeOfSpoke ((((phiE T C.M) ^ i) x.1).1.1, k) =
          s((((phiE T C.M) ^ i) x.1).1.1, b) := by
        unfold FiniteSphericalTriangulation.dualEdgeOfSpoke; rw [hk]
      have hkL₀ : T.dualEdgeOfSpoke ((((phiE T C.M) ^ i) x.1).1.1, k) ∈ C.L₀ := hab_eq ▸ hab_L₀
      by_cases hi0 : i = 0
      · subst hi0
        have hk_or : k = j ∨ k = j₂ := by
          by_contra hnot; push Not at hnot
          have hsub : ({j, j₂, k} : Finset (Fin 3)) ⊆
              Finset.univ.filter (fun r : Fin 3 => T.dualEdgeOfSpoke (t, r) ∈ C.L₀) := by
            intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth_in.1⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth_in.2⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkL₀⟩
          have h3 : ({j, j₂, k} : Finset (Fin 3)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hne_j.symm, hnot.1.symm]),
                Finset.card_insert_of_notMem (by simp [hnot.2.symm]), Finset.card_singleton]
          have hle := Finset.card_le_card hsub
          have h2 := deg_L_eq2 C.hL₀_circ C.hL₀_tu.1
          omega
        rcases hk_or with hkj | hkj2
        · by_cases hm1 : C.mTime x = 1
          · have hbe : b = (T.oppSpoke (t, j)).1 := by rw [← hkj]; exact hk.symm
            have hcap1 : (T.oppSpoke (t, j)).1 = t := by
              have h0 : C.mTime x - 1 = 0 := by omega
              change (T.oppSpoke (((phiE T C.M) ^ (C.mTime x - 1)) x.1).1).1 = t at hcap
              rw [h0] at hcap; exact hcap
            rw [hbe, hcap1]; exact ht_in_Vp
          · refine Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
            have hface : (((phiE T C.M) ^ 1) x.1).1.1 = (T.oppSpoke (t, j)).1 := by
              rw [pow_one]; exact C.phiE_face x.1
            rw [hface, ← hkj]; exact hk
        · refine Finset.mem_image.mpr ⟨C.mTime x - 1, Finset.mem_range.mpr (by have := C.mTime_pos x; omega), ?_⟩
          have h1 : (C.endDart x).1.1 = (t, j₂) := Prod.ext hcap rfl
          have h2 : T.oppSpoke (t, j₂) = (((phiE T C.M) ^ (C.mTime x - 1)) x.1).1 := by
            rw [← h1]; exact T.oppSpoke_invol _
          have hbe : b = (T.oppSpoke (t, j₂)).1 := by rw [← hkj2]; exact hk.symm
          rw [hbe, h2]
      · let d_i : dualDarts T C.M := ((phiE T C.M) ^ i) x.1
        have hd_not : d_i ∉ C.S₆ := C.mTime_min x (Nat.pos_of_ne_zero hi0) hi_lt
        have hft : d_i.1.1 ≠ t := fun h => hd_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
        have hfu : d_i.1.1 ≠ u := fun h => hd_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)
        have hdeg2M : (Finset.univ.filter (fun r : Fin 3 => T.dualEdgeOfSpoke (d_i.1.1, r) ∈ C.M)).card = 2 := by
          rcases C.hMdeg_other d_i.1.1 hft hfu with h0 | h2
          · exfalso; exact deg_eq_zero_imp_not_mem h0 d_i.1.2 (Finset.mem_filter.mp d_i.2).2
          · exact h2
        have hsig_face : (sigmaE T C.M d_i).1.1 = d_i.1.1 := C.sigmaE_face d_i
        have hne_sig : (sigmaE T C.M d_i).1.2 ≠ d_i.1.2 := fun h =>
          (C.deg2_sigma d_i hd_not).1 (Subtype.ext (Prod.ext hsig_face h))
        have hsetM : Finset.univ.filter (fun r : Fin 3 => T.dualEdgeOfSpoke (d_i.1.1, r) ∈ C.M) =
            {d_i.1.2, (sigmaE T C.M d_i).1.2} := by
          refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hdeg2M, Finset.card_pair hne_sig.symm])).symm
          intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp d_i.2).2⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := (Finset.mem_filter.mp (sigmaE T C.M d_i).2).2
              rwa [show (d_i.1.1, (sigmaE T C.M d_i).1.2) = (sigmaE T C.M d_i).1 from Prod.ext hsig_face.symm rfl]⟩
        have hk_in : k ∈ ({d_i.1.2, (sigmaE T C.M d_i).1.2} : Finset (Fin 3)) := by
          rw [← hsetM]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, C.hL₀_sub hkL₀⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk_in
        rcases hk_in with hk1 | hk2
        · have hbe : b = (T.oppSpoke d_i.1).1 := by
            rw [← hk, show (d_i.1.1, k) = d_i.1 from Prod.ext rfl hk1]
          by_cases hlast : i + 1 = C.mTime x
          · rw [hbe]; refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (C.mTime_pos x), ?_⟩
            have h1 : i = C.mTime x - 1 := by omega
            have h2 : (T.oppSpoke d_i.1).1 = (C.endDart x).1.1.1 := by simp [endDart, d_i, h1, alphaE]
            rw [h2, hcap]; rfl
          · refine Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), ?_⟩
            rw [hbe, pow_succ', Equiv.Perm.mul_apply]
            exact C.phiE_face d_i
        · have hprev : d_i = sigmaE T C.M (alphaE T C.M (((phiE T C.M) ^ (i - 1)) x.1)) := by
            have h1 : i = (i - 1) + 1 := by omega
            dsimp only [d_i]; conv_lhs => rw [h1, pow_succ', Equiv.Perm.mul_apply]
            rfl
          have hsig_eq : sigmaE T C.M d_i = alphaE T C.M (((phiE T C.M) ^ (i - 1)) x.1) := by
            have hnot_α : alphaE T C.M (((phiE T C.M) ^ (i - 1)) x.1) ∉ C.S₆ := by
              intro hmem
              have hface := C.sigmaE_face (alphaE T C.M (((phiE T C.M) ^ (i - 1)) x.1))
              exact hd_not (hprev ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hface ▸ (Finset.mem_filter.mp hmem).2⟩)
            rw [hprev]; exact (C.deg2_sigma _ hnot_α).2.1
          refine Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), ?_⟩
          have hpair : (d_i.1.1, k) = (sigmaE T C.M d_i).1 := Prod.ext hsig_face.symm hk2
          rw [← hk, hpair, hsig_eq]
          exact (congrArg Prod.fst (T.oppSpoke_invol _)).symm
    obtain ⟨w⟩ := C.hL₀_circ.2.2.2 t u C.hL₀_tu.1 C.hL₀_tu.2
    have hwalk_Vp : ∀ a b : T.F, (SimpleGraph.fromEdgeSet (C.L₀ : Set (Sym2 T.F))).Walk a b →
        a ∈ Vp → b ∈ Vp := by
      intro a b p; induction p with
      | nil => exact id
      | cons hab _ ih => intro ha; exact ih (hVp_closed _ _ hab ha)
    exact hu_notin_Vp (hwalk_Vp t u w ht_in_Vp)
  · exact hu

lemma no_cap_u (k : Fin 3) : (C.endDart (C.mkS₆ (true, k))).1.1.1 = t := by
  have hmem := (Finset.mem_filter.mp (C.endDart (C.mkS₆ (true, k))).2).2
  rcases hmem with ht | hu
  · exact ht
  · exfalso
    let f_tu : Fin 3 → Fin 3 := fun j => (C.endDart (C.mkS₆ (false, j))).1.1.2
    have hf_inj : Function.Injective f_tu := by
      intro j₁ j₂ h
      have hEq : C.endDart (C.mkS₆ (false, j₁)) = C.endDart (C.mkS₆ (false, j₂)) :=
        Subtype.ext (Subtype.ext (Prod.ext ((C.no_cap j₁).trans (C.no_cap j₂).symm) h))
      have h1 := congrArg C.endDart hEq
      rw [C.endDart_invol, C.endDart_invol] at h1
      exact congrArg Prod.snd (congrArg Subtype.val (congrArg Subtype.val h1))
    rcases (Finite.injective_iff_surjective.mp hf_inj) k with ⟨j, hj⟩
    have hEq : C.endDart (C.mkS₆ (false, j)) = C.mkS₆ (true, k) :=
      Subtype.ext (Subtype.ext (Prod.ext (C.no_cap j) hj))
    have hback : C.endDart (C.mkS₆ (true, k)) = C.mkS₆ (false, j) := by
      rw [← hEq, C.endDart_invol]
    rw [hback] at hu
    exact C.htu hu

/-- The matching permutation `π : Equiv.Perm (Fin 3)` sending spoke `j` of `t` to spoke `π j` of `u`. -/
noncomputable def perm : Equiv.Perm (Fin 3) where
  toFun j := (C.endDart (C.mkS₆ (false, j))).1.1.2
  invFun k := (C.endDart (C.mkS₆ (true, k))).1.1.2
  left_inv j := by
    have hEq : C.mkS₆ (true, (C.endDart (C.mkS₆ (false, j))).1.1.2) = C.endDart (C.mkS₆ (false, j)) :=
      Subtype.ext (Subtype.ext (Prod.ext (C.no_cap j).symm rfl))
    have h1 := congrArg (fun z : C.S₆ => z.1.1.2) ((congrArg C.endDart hEq).trans (C.endDart_invol _))
    exact h1
  right_inv k := by
    have hEq : C.mkS₆ (false, (C.endDart (C.mkS₆ (true, k))).1.1.2) = C.endDart (C.mkS₆ (true, k)) :=
      Subtype.ext (Subtype.ext (Prod.ext (C.no_cap_u k).symm rfl))
    have h1 := congrArg (fun z : C.S₆ => z.1.1.2) ((congrArg C.endDart hEq).trans (C.endDart_invol _))
    exact h1

lemma end_t (j : Fin 3) : C.endDart (C.mkS₆ (false, j)) = C.mkS₆ (true, C.perm j) :=
  Subtype.ext (Subtype.ext (Prod.ext (C.no_cap j) rfl))

lemma end_u (k : Fin 3) : C.endDart (C.mkS₆ (true, k)) = C.mkS₆ (false, C.perm.symm k) :=
  Subtype.ext (Subtype.ext (Prod.ext (C.no_cap_u k) rfl))

noncomputable def P (j : Fin 3) : Finset (Sym2 T.F) := C.pathEdges (C.mkS₆ (false, j))

noncomputable def H : Finset (Sym2 T.F) := C.P 0 ∪ C.P 1 ∪ C.P 2

lemma P_sub_M (j : Fin 3) : C.P j ⊆ C.M := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
  exact (Finset.mem_filter.mp (((phiE T C.M) ^ i) (C.mkS₆ (false, j)).1).2).2

lemma P_sub_H (j : Fin 3) : C.P j ⊆ C.H := by
  fin_cases j
  · exact fun e he => Finset.mem_union_left _ (Finset.mem_union_left _ he)
  · exact fun e he => Finset.mem_union_left _ (Finset.mem_union_right _ he)
  · exact fun e he => Finset.mem_union_right _ he

lemma H_sub_M : C.H ⊆ C.M :=
  Finset.union_subset (Finset.union_subset (C.P_sub_M 0) (C.P_sub_M 1)) (C.P_sub_M 2)

lemma H_sub_E : C.H ⊆ T.dualGraph.edgeFinset := Finset.Subset.trans C.H_sub_M C.hMsub

lemma H_darts_eq (d : T.F × Fin 3) : T.dualEdgeOfSpoke d ∈ C.H ↔
    ∃ (b : Bool) (j : Fin 3) (i : ℕ), i < C.mTime (C.mkS₆ (b, j)) ∧
      d = (((phiE T C.M) ^ i) (C.mkS₆ (b, j)).1).1 := by
  constructor
  · intro hdH
    have hex_j : ∃ j : Fin 3, T.dualEdgeOfSpoke d ∈ C.P j := by
      simp only [H, Finset.mem_union] at hdH
      rcases hdH with (h0 | h1) | h2
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
    rcases hex_j with ⟨j, hj⟩
    rcases Finset.mem_image.mp hj with ⟨i, hi, hEq⟩
    have hi_lt : i < C.mTime (C.mkS₆ (false, j)) := Finset.mem_range.mp hi
    rcases (dualEdgeOfSpoke_eq_iff T d (((phiE T C.M) ^ i) (C.mkS₆ (false, j)).1).1).mp hEq.symm with h1 | h2
    · exact ⟨false, j, i, hi_lt, h1⟩
    · refine ⟨true, C.perm j, C.mTime (C.mkS₆ (false, j)) - 1 - i, ?_, ?_⟩
      · rw [← C.end_t j, C.mTime_end]; omega
      · rw [← C.end_t j, C.rev_walk _ (C.mTime (C.mkS₆ (false, j)) - 1 - i) (by omega),
            show C.mTime (C.mkS₆ (false, j)) - 1 - (C.mTime (C.mkS₆ (false, j)) - 1 - i) = i by omega]
        exact h2
  · rintro ⟨b, j, i, hi, rfl⟩
    cases b
    · exact C.P_sub_H j (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
    · have hm : T.dualEdgeOfSpoke (((phiE T C.M) ^ i) (C.mkS₆ (true, j)).1).1 ∈ C.P (C.perm.symm j) := by
        rw [show C.P (C.perm.symm j) = C.pathEdges (C.endDart (C.mkS₆ (true, j))) by rw [C.end_u j]; rfl,
            C.pathEdges_end]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
      exact C.P_sub_H (C.perm.symm j) hm

lemma H_closed_M (f : T.F) (hf : ∃ j : Fin 3, T.dualEdgeOfSpoke (f, j) ∈ C.H)
    (j₂ : Fin 3) (hj₂M : T.dualEdgeOfSpoke (f, j₂) ∈ C.M) : T.dualEdgeOfSpoke (f, j₂) ∈ C.H := by
  rcases hf with ⟨j₁, hj₁⟩
  by_cases htu_f : f = t ∨ f = u
  · rcases htu_f with hft | hfu
    · rw [hft]; exact (C.H_darts_eq (t, j₂)).mpr ⟨false, j₂, 0, C.mTime_pos _, rfl⟩
    · rw [hfu]; exact (C.H_darts_eq (u, j₂)).mpr ⟨true, j₂, 0, C.mTime_pos _, rfl⟩
  · push Not at htu_f
    rcases (C.H_darts_eq (f, j₁)).mp hj₁ with ⟨b, r, i, hi, hEq⟩
    have hi0 : i ≠ 0 := by
      rintro rfl; cases b
      · exact htu_f.1 (congrArg Prod.fst hEq)
      · exact htu_f.2 (congrArg Prod.fst hEq)
    let d_i : dualDarts T C.M := ((phiE T C.M) ^ i) (C.mkS₆ (b, r)).1
    have hd_not : d_i ∉ C.S₆ := C.mTime_min (C.mkS₆ (b, r)) (Nat.pos_of_ne_zero hi0) hi
    have hdeg2M : (Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (f, k) ∈ C.M)).card = 2 := by
      rcases C.hMdeg_other f htu_f.1 htu_f.2 with h0 | h2
      · exfalso; exact deg_eq_zero_imp_not_mem h0 j₂ hj₂M
      · exact h2
    have hsig_face : (sigmaE T C.M d_i).1.1 = f :=
      (C.sigmaE_face d_i).trans (congrArg Prod.fst hEq).symm
    have hne_sig : (sigmaE T C.M d_i).1.2 ≠ j₁ := fun h =>
      (C.deg2_sigma d_i hd_not).1 (Subtype.ext (Prod.ext (hsig_face.trans (congrArg Prod.fst hEq)) (h.trans (congrArg Prod.snd hEq))))
    have hsetM : Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (f, k) ∈ C.M) =
        {j₁, (sigmaE T C.M d_i).1.2} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hdeg2M, Finset.card_pair hne_sig.symm])).symm
      intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.H_sub_M hj₁⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp (sigmaE T C.M d_i).2).2
          rwa [show (f, (sigmaE T C.M d_i).1.2) = (sigmaE T C.M d_i).1 from Prod.ext hsig_face.symm rfl]⟩
    have hj₂_in : j₂ ∈ ({j₁, (sigmaE T C.M d_i).1.2} : Finset (Fin 3)) := by
      rw [← hsetM]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hj₂M⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj₂_in
    rcases hj₂_in with rfl | rfl
    · exact hj₁
    · have hprev : d_i = sigmaE T C.M (alphaE T C.M (((phiE T C.M) ^ (i - 1)) (C.mkS₆ (b, r)).1)) := by
        have h1 : i = (i - 1) + 1 := by omega
        dsimp only [d_i]; conv_lhs => rw [h1, pow_succ', Equiv.Perm.mul_apply]
        rfl
      have hnot_α : alphaE T C.M (((phiE T C.M) ^ (i - 1)) (C.mkS₆ (b, r)).1) ∉ C.S₆ := by
        intro hmem
        have hface := C.sigmaE_face (alphaE T C.M (((phiE T C.M) ^ (i - 1)) (C.mkS₆ (b, r)).1))
        exact hd_not (hprev ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hface ▸ (Finset.mem_filter.mp hmem).2⟩)
      have hsig_eq : sigmaE T C.M d_i = alphaE T C.M (((phiE T C.M) ^ (i - 1)) (C.mkS₆ (b, r)).1) := by
        rw [hprev]; exact (C.deg2_sigma _ hnot_α).2.1
      have hpair : (f, (sigmaE T C.M d_i).1.2) = (sigmaE T C.M d_i).1 := Prod.ext hsig_face.symm rfl
      rw [hpair, hsig_eq, show (alphaE T C.M _).1 = T.oppSpoke _ from rfl, dualEdgeOfSpoke_opp]
      exact (C.H_darts_eq _).mpr ⟨b, r, i - 1, by omega, rfl⟩

/-- **Planarity of the theta-subgraph**: `C.perm` is an odd (orientation-reversing) permutation! -/
theorem perm_is_odd : ∃ l : Fin 3, ∀ j : Fin 3, C.perm j = l - j := by
  have hH_deg_nonisol : ∀ f : T.F, (∃ j : Fin 3, T.dualEdgeOfSpoke (f, j) ∈ C.H) →
      (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ C.H)).card =
        if f = t ∨ f = u then 3 else 2 := by
    intro f hf
    have heq : Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ C.H) =
        Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ C.M) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => C.H_sub_M h, fun h => C.H_closed_M f hf j h⟩
    rw [heq]
    by_cases htu_f : f = t ∨ f = u
    · rw [if_pos htu_f, Finset.filter_true_of_mem (fun j _ => C.hM_all_tu f htu_f j),
          Finset.card_univ, Fintype.card_fin]
    · rw [if_neg htu_f]
      push Not at htu_f
      rcases C.hMdeg_other f htu_f.1 htu_f.2 with h0 | h2
      · exfalso; rcases hf with ⟨j, hj⟩; exact deg_eq_zero_imp_not_mem h0 j (C.H_sub_M hj)
      · exact h2
  have hH_card_eq : C.H.card + numIsol T C.H = Fintype.card T.F + 1 := by
    have hfib : ∀ e ∈ C.H, (Finset.univ.filter (fun d : T.F × Fin 3 => T.dualEdgeOfSpoke d = e)).card = 2 := by
      intro e he
      have he_dual := C.H_sub_E he
      rw [SimpleGraph.mem_edgeFinset] at he_dual
      induction e using Sym2.ind with
      | _ f₁ f₂ =>
        rw [SimpleGraph.mem_edgeSet] at he_dual
        rcases he_dual with ⟨j, rfl⟩
        have hset : Finset.univ.filter (fun d : T.F × Fin 3 =>
            T.dualEdgeOfSpoke d = s(f₁, (T.oppSpoke (f₁, j)).1)) = {(f₁, j), T.oppSpoke (f₁, j)} := by
          ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          exact dualEdgeOfSpoke_eq_iff T d (f₁, j)
        rw [hset, Finset.card_pair (oppSpoke_ne_self T (f₁, j)).symm]
    have hdart_sum : (dualDarts T C.H).card = 2 * C.H.card := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := T.dualEdgeOfSpoke)
        (s := dualDarts T C.H) (t := C.H) (fun d hd => (Finset.mem_filter.mp hd).2)
      have hpt : ∀ e ∈ C.H, (dualDarts T C.H |>.filter (fun d => T.dualEdgeOfSpoke d = e)).card = 2 := by
        intro e he
        have heq : (dualDarts T C.H).filter (fun d => T.dualEdgeOfSpoke d = e) =
            Finset.univ.filter (fun d : T.F × Fin 3 => T.dualEdgeOfSpoke d = e) := by
          ext d; simp only [dualDarts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ he, h⟩⟩
        rw [heq]; exact hfib e he
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm] at h1
      exact h1
    have hdeg_sum : (dualDarts T C.H).card =
        ∑ f : T.F, (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ C.H)).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
        (s := dualDarts T C.H) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      rw [h1]
      refine Finset.sum_congr rfl fun f _ => ?_
      refine Finset.card_bij (fun d _ => d.2) ?_ ?_ ?_
      · intro ⟨f', j⟩ hd
        simp only [dualDarts, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        rw [← hd.2]; exact hd.1
      · intro ⟨f₁, j₁⟩ h1 ⟨f₂, j₂⟩ h2 h
        exact Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) h
      · intro j hj
        exact ⟨(f, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩, rfl⟩
    let nonisol := Finset.univ.filter (fun f : T.F => ∃ j : Fin 3, T.dualEdgeOfSpoke (f, j) ∈ C.H)
    have hpart : ∑ f : T.F, (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ C.H)).card =
        ∑ f ∈ nonisol, (if f = t ∨ f = u then 3 else 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f : T.F => ∃ j : Fin 3, T.dualEdgeOfSpoke (f, j) ∈ C.H)]
      have hz : ∑ f ∈ Finset.univ.filter (fun f : T.F => ¬ ∃ j : Fin 3, T.dualEdgeOfSpoke (f, j) ∈ C.H),
          (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ C.H)).card = 0 := by
        apply Finset.sum_eq_zero; intro f hf
        have hall : ∀ j : Fin 3, T.dualEdgeOfSpoke (f, j) ∉ C.H := not_exists.mp (Finset.mem_filter.mp hf).2
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun j _ => hall j
      rw [hz, add_zero]
      exact Finset.sum_congr rfl fun f hf => hH_deg_nonisol f (Finset.mem_filter.mp hf).2
    have ht_ni : t ∈ nonisol := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, (C.H_darts_eq (t, 0)).mpr ⟨false, 0, 0, C.mTime_pos _, rfl⟩⟩
    have hu_ni : u ∈ nonisol := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, (C.H_darts_eq (u, 0)).mpr ⟨true, 0, 0, C.mTime_pos _, rfl⟩⟩
    have hsum_ni : ∑ f ∈ nonisol, (if f = t ∨ f = u then 3 else 2) = 2 * nonisol.card + 2 := by
      have hsplit : ∀ f ∈ nonisol, (if f = t ∨ f = u then 3 else 2) =
          2 + (if f = t then 1 else 0) + (if f = u then 1 else 0) := by
        intro f _
        by_cases h1 : f = t
        · subst h1; simp [C.htu]
        · by_cases h2 : f = u
          · subst h2; simp [h1]
          · simp [h1, h2]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, smul_eq_mul, Finset.sum_ite_eq' nonisol t, Finset.sum_ite_eq' nonisol u,
          if_pos ht_ni, if_pos hu_ni]
      ring
    have hcard_part : nonisol.card + numIsol T C.H = Fintype.card T.F := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset T.F))
        (p := fun f : T.F => ∃ j : Fin 3, T.dualEdgeOfSpoke (f, j) ∈ C.H)
      have hisol_eq' : (Finset.univ.filter (fun f : T.F => ¬ ∃ j : Fin 3, T.dualEdgeOfSpoke (f, j) ∈ C.H)).card =
          numIsol T C.H := by
        unfold numIsol; congr 1; ext f; simp
      rw [hisol_eq', Finset.card_univ] at h1
      exact h1
    omega
  have hH_comps : numComps T C.H = 1 + numIsol T C.H := by
    let GH := SimpleGraph.fromEdgeSet (C.H : Set (Sym2 T.F))
    let nonisol := Finset.univ.filter (fun f : T.F => ∃ j : Fin 3, T.dualEdgeOfSpoke (f, j) ∈ C.H)
    have hreach_path : ∀ (j : Fin 3) (i : ℕ), i < C.mTime (C.mkS₆ (false, j)) →
        GH.Reachable t (((phiE T C.M) ^ i) (C.mkS₆ (false, j)).1).1.1 := by
      intro j i hi
      induction i with
      | zero => exact SimpleGraph.Reachable.refl t
      | succ i ih =>
        have hadj : GH.Adj (((phiE T C.M) ^ i) (C.mkS₆ (false, j)).1).1.1
            (T.oppSpoke (((phiE T C.M) ^ i) (C.mkS₆ (false, j)).1).1).1 :=
          ⟨(C.H_darts_eq _).mpr ⟨false, j, i, by omega, rfl⟩, (T.oppSpoke_ne_face _).symm⟩
        have hface : (((phiE T C.M) ^ (i + 1)) (C.mkS₆ (false, j)).1).1.1 =
            (T.oppSpoke (((phiE T C.M) ^ i) (C.mkS₆ (false, j)).1).1).1 := by
          rw [pow_succ', Equiv.Perm.mul_apply]; exact C.phiE_face _
        rw [hface]; exact (ih (by omega)).trans hadj.reachable
    have hreach_u : GH.Reachable t u := by
      have hpos0 : 0 < C.mTime (C.mkS₆ (false, 0)) := C.mTime_pos _
      have h1 := hreach_path 0 (C.mTime (C.mkS₆ (false, 0)) - 1) (by omega)
      have hadj : GH.Adj (((phiE T C.M) ^ (C.mTime (C.mkS₆ (false, 0)) - 1)) (C.mkS₆ (false, 0)).1).1.1
          (T.oppSpoke (((phiE T C.M) ^ (C.mTime (C.mkS₆ (false, 0)) - 1)) (C.mkS₆ (false, 0)).1).1).1 :=
        ⟨(C.H_darts_eq _).mpr ⟨false, 0, C.mTime (C.mkS₆ (false, 0)) - 1, by omega, rfl⟩, (T.oppSpoke_ne_face _).symm⟩
      have hu_eq : (T.oppSpoke (((phiE T C.M) ^ (C.mTime (C.mkS₆ (false, 0)) - 1)) (C.mkS₆ (false, 0)).1).1).1 = u :=
        C.no_cap 0
      exact h1.trans (hu_eq ▸ hadj).reachable
    have hreach_ni : ∀ f ∈ nonisol, GH.Reachable t f := by
      intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ⟨j, hj⟩
      rcases (C.H_darts_eq (f, j)).mp hj with ⟨b, r, i, hi, hEq⟩
      have hf_eq : f = (((phiE T C.M) ^ i) (C.mkS₆ (b, r)).1).1.1 := congrArg Prod.fst hEq
      rw [hf_eq]
      cases b
      · exact hreach_path r i hi
      · have hru : ∀ n : ℕ, n < C.mTime (C.mkS₆ (true, r)) →
            GH.Reachable u (((phiE T C.M) ^ n) (C.mkS₆ (true, r)).1).1.1 := by
          intro n hn
          induction n with
          | zero => exact SimpleGraph.Reachable.refl u
          | succ n ih =>
            have hadj : GH.Adj (((phiE T C.M) ^ n) (C.mkS₆ (true, r)).1).1.1
                (T.oppSpoke (((phiE T C.M) ^ n) (C.mkS₆ (true, r)).1).1).1 :=
              ⟨(C.H_darts_eq _).mpr ⟨true, r, n, by omega, rfl⟩, (T.oppSpoke_ne_face _).symm⟩
            have hface : (((phiE T C.M) ^ (n + 1)) (C.mkS₆ (true, r)).1).1.1 =
                (T.oppSpoke (((phiE T C.M) ^ n) (C.mkS₆ (true, r)).1).1).1 := by
              rw [pow_succ', Equiv.Perm.mul_apply]; exact C.phiE_face _
            rw [hface]; exact (ih (by omega)).trans hadj.reachable
        exact hreach_u.trans (hru i hi)
    have hcomp_ni : ∀ f ∈ nonisol, Finset.univ.filter (fun v : T.F => GH.Reachable f v) = nonisol := by
      intro f hf; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hfv
        have htv := (hreach_ni f hf).trans hfv
        by_cases hvt : v = t
        · rw [hvt]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, (C.H_darts_eq (t, 0)).mpr ⟨false, 0, 0, C.mTime_pos _, rfl⟩⟩
        · obtain ⟨w⟩ := htv.symm
          cases w with
          | nil => exact (hvt rfl).elim
          | cons hvw _ =>
            have hdual := C.H_sub_E hvw.1
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hdual
            rcases hdual with ⟨k, hk⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, by
              unfold FiniteSphericalTriangulation.dualEdgeOfSpoke; rw [hk]; exact hvw.1⟩
      · intro hv; exact (hreach_ni f hf).symm.trans (hreach_ni v hv)
    have hcomp_isol : ∀ f ∉ nonisol, Finset.univ.filter (fun v : T.F => GH.Reachable f v) = {f} := by
      intro f hf; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hfv
        obtain ⟨w⟩ := hfv
        cases w with
        | nil => rfl
        | cons hfa _ =>
          exfalso; apply hf
          have hdual := C.H_sub_E hfa.1
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hdual
          rcases hdual with ⟨k, hk⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, by
            unfold FiniteSphericalTriangulation.dualEdgeOfSpoke; rw [hk]; exact hfa.1⟩
      · intro h; rw [h]
    let isol := Finset.univ.filter (fun f : T.F => ∀ j : Fin 3, T.dualEdgeOfSpoke (f, j) ∉ C.H)
    have ht_ni : t ∈ nonisol := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, (C.H_darts_eq (t, 0)).mpr ⟨false, 0, 0, C.mTime_pos _, rfl⟩⟩
    have hu_ni : u ∈ nonisol := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, (C.H_darts_eq (u, 0)).mpr ⟨true, 0, 0, C.mTime_pos _, rfl⟩⟩
    have hni_notin : nonisol ∉ isol.image (fun f => ({f} : Finset T.F)) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨f, _, hEq⟩
      have ht1 : t ∈ ({f} : Finset T.F) := hEq ▸ ht_ni
      have hu1 : u ∈ ({f} : Finset T.F) := hEq ▸ hu_ni
      rw [Finset.mem_singleton] at ht1 hu1
      exact C.htu (ht1.trans hu1.symm)
    have himg_eq : Finset.univ.image (fun f : T.F => Finset.univ.filter (fun v : T.F => GH.Reachable f v)) =
        insert nonisol (isol.image (fun f => ({f} : Finset T.F))) := by
      ext S; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨f, rfl⟩
        by_cases hf : f ∈ nonisol
        · left; exact hcomp_ni f hf
        · right
          have hfi : f ∈ isol := by
            simp only [nonisol, isol, Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hf ⊢
            exact hf
          exact ⟨f, hfi, (hcomp_isol f hf).symm⟩
      · rintro (rfl | ⟨f, hfi, rfl⟩)
        · exact ⟨t, hcomp_ni t ht_ni⟩
        · have hfni : f ∉ nonisol := by
            simp only [nonisol, isol, Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hfi ⊢
            exact hfi
          exact ⟨f, hcomp_isol f hfni⟩
    unfold numComps
    change (Finset.univ.image (fun f : T.F => Finset.univ.filter (fun v : T.F => GH.Reachable f v))).card = 1 + isol.card
    rw [himg_eq, Finset.card_insert_of_notMem hni_notin,
        Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h), add_comm]
  have hcyc_H : numCycles (phiE T C.H) = 3 := by
    have heul := eulerExcess_eq_zero T C.H_sub_E
    unfold eulerExcess at heul
    omega
  -- Compare `phiE T C.H` with `phiE T C.M` on `dualDarts T C.H`:
  have hphi_H_eq_M : ∀ d : dualDarts T C.H,
      (phiE T C.H d).1 = (phiE T C.M ⟨d.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.H_sub_M (Finset.mem_filter.mp d.2).2⟩⟩).1 := by
    intro ⟨d, hd⟩
    have hdH : T.dualEdgeOfSpoke d ∈ C.H := (Finset.mem_filter.mp hd).2
    let w := T.oppSpoke d
    have hwH : T.dualEdgeOfSpoke w ∈ C.H := by rwa [show w = T.oppSpoke d from rfl, dualEdgeOfSpoke_opp]
    have hiff : ∀ k : Fin 3, T.dualEdgeOfSpoke (w.1, k) ∈ C.H ↔ T.dualEdgeOfSpoke (w.1, k) ∈ C.M := fun k =>
      ⟨fun h => C.H_sub_M h, fun h => C.H_closed_M w.1 ⟨w.2, by
        rwa [show (w.1, w.2) = w from Prod.ext rfl rfl]⟩ k h⟩
    have h1 := hiff (w.2 + 1)
    have h2 := hiff (w.2 + 2)
    change (sigmaE T C.H (alphaE T C.H ⟨d, hd⟩)).1 =
      (sigmaE T C.M (alphaE T C.M ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.H_sub_M hdH⟩⟩)).1
    simp only [sigmaE, alphaE, Equiv.coe_fn_mk]
    by_cases ha : T.dualEdgeOfSpoke (w.1, w.2 + 1) ∈ C.H
    · have ha' : T.dualEdgeOfSpoke (w.1, w.2 + 1) ∈ C.M := h1.mp ha
      simp [w, ha, ha']
    · have ha' : T.dualEdgeOfSpoke (w.1, w.2 + 1) ∉ C.M := fun h => ha (h1.mpr h)
      by_cases hb : T.dualEdgeOfSpoke (w.1, w.2 + 2) ∈ C.H
      · have hb' : T.dualEdgeOfSpoke (w.1, w.2 + 2) ∈ C.M := h2.mp hb
        simp [w, ha, ha', hb, hb']
      · have hb' : T.dualEdgeOfSpoke (w.1, w.2 + 2) ∉ C.M := fun h => hb (h2.mpr h)
        simp [w, ha, ha', hb, hb']
  have hphi_H_pow : ∀ (n : ℕ) (d : dualDarts T C.H),
      (((phiE T C.H) ^ n) d).1 =
        (((phiE T C.M) ^ n) ⟨d.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.H_sub_M (Finset.mem_filter.mp d.2).2⟩⟩).1 := by
    intro n d
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hphi_H_eq_M, pow_succ', Equiv.Perm.mul_apply]
      have hsub : (⟨(((phiE T C.H) ^ n) d).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.H_sub_M (Finset.mem_filter.mp (((phiE T C.H) ^ n) d).2).2⟩⟩ : dualDarts T C.M) =
          ((phiE T C.M) ^ n) ⟨d.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.H_sub_M (Finset.mem_filter.mp d.2).2⟩⟩ :=
        Subtype.ext ih
      exact congrArg (fun z : dualDarts T C.M => (phiE T C.M z).1) hsub
  let S₆H : Finset (dualDarts T C.H) := Finset.univ.filter (fun d => d.1.1 = t ∨ d.1.1 = u)
  have hS₆H_hits : ∀ d : dualDarts T C.H, ∃ n : ℕ, (((phiE T C.H) ^ n) d) ∈ S₆H := by
    intro d
    rcases (C.H_darts_eq d.1).mp (Finset.mem_filter.mp d.2).2 with ⟨b, r, i, hi, hEq⟩
    refine ⟨C.mTime (C.mkS₆ (b, r)) - i, ?_⟩
    simp only [S₆H, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hphi_H_pow]
    have hdM : (⟨d.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.H_sub_M (Finset.mem_filter.mp d.2).2⟩⟩ : dualDarts T C.M) =
        ((phiE T C.M) ^ i) (C.mkS₆ (b, r)).1 := Subtype.ext hEq
    rw [hdM, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hi)]
    exact (Finset.mem_filter.mp (C.mTime_in (C.mkS₆ (b, r)))).2
  have hcyc_ret : numCycles (firstReturn (phiE T C.H) S₆H) = 3 := by
    rw [numCycles_firstReturn (phiE T C.H) S₆H hS₆H_hits, hcyc_H]
  let e₆ : Bool × Fin 3 ≃ S₆H :=
    { toFun := fun
        | (false, j) => ⟨⟨(t, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (C.H_darts_eq (t, j)).mpr ⟨false, j, 0, C.mTime_pos _, rfl⟩⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
        | (true, k) => ⟨⟨(u, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (C.H_darts_eq (u, k)).mpr ⟨true, k, 0, C.mTime_pos _, rfl⟩⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩⟩
      invFun := fun x => (decide (x.1.1.1 = u), x.1.1.2)
      left_inv := by rintro ⟨b, j⟩; cases b <;> simp [C.htu]
      right_inv := by
        rintro ⟨⟨⟨f, j⟩, hf⟩, hS⟩
        rcases (Finset.mem_filter.mp hS).2 with hft | hfu
        · change f = t at hft; subst hft; apply Subtype.ext; apply Subtype.ext; simp [C.htu]
        · change f = u at hfu; subst hfu; apply Subtype.ext; apply Subtype.ext; simp }
  have hret_conj : e₆.permCongr (thetaSixPerm C.perm) = firstReturn (phiE T C.H) S₆H := by
    apply Equiv.ext; intro x; apply Subtype.ext; apply Subtype.ext
    obtain ⟨⟨b, j⟩, rfl⟩ := e₆.surjective x
    rw [Equiv.permCongr_apply, e₆.symm_apply_apply]
    have htime_eq : firstReturnTime (phiE T C.H) S₆H (e₆ (b, j)) = C.mTime (C.mkS₆ (b, j)) := by
      have hiff_in : ∀ n : ℕ, (((phiE T C.H) ^ n) (e₆ (b, j)).1) ∈ S₆H ↔
          (((phiE T C.M) ^ n) (C.mkS₆ (b, j)).1) ∈ C.S₆ := by
        intro n
        simp only [S₆H, S₆, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hphi_H_pow]
        have heq0 : (⟨(e₆ (b, j)).1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.H_sub_M (Finset.mem_filter.mp (e₆ (b, j)).1.2).2⟩⟩ : dualDarts T C.M) =
            (C.mkS₆ (b, j)).1 := by cases b <;> rfl
        rw [heq0]
      have hle1 : firstReturnTime (phiE T C.H) S₆H (e₆ (b, j)) ≤ C.mTime (C.mkS₆ (b, j)) :=
        firstReturnTime_le (phiE T C.H) S₆H (e₆ (b, j)) (C.mTime_pos _) ((hiff_in _).mpr (C.mTime_in _))
      have hle2 : C.mTime (C.mkS₆ (b, j)) ≤ firstReturnTime (phiE T C.H) S₆H (e₆ (b, j)) :=
        firstReturnTime_le (phiE T C.M) C.S₆ (C.mkS₆ (b, j))
          (firstReturnTime_pos (phiE T C.H) S₆H (e₆ (b, j)))
          ((hiff_in _).mp (firstReturnTime_mem (phiE T C.H) S₆H (e₆ (b, j))))
      omega
    change (e₆ (thetaSixPerm C.perm (b, j))).1.1 =
      (((phiE T C.H) ^ firstReturnTime (phiE T C.H) S₆H (e₆ (b, j))) (e₆ (b, j)).1).1
    rw [htime_eq, hphi_H_pow]
    have heq0 : (⟨(e₆ (b, j)).1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.H_sub_M (Finset.mem_filter.mp (e₆ (b, j)).1.2).2⟩⟩ : dualDarts T C.M) =
        (C.mkS₆ (b, j)).1 := by cases b <;> rfl
    rw [heq0]
    have hfr := congrArg Subtype.val (C.firstRet_eq (C.mkS₆ (b, j)))
    change (e₆ (thetaSixPerm C.perm (b, j))).1.1 = (firstReturn (phiE T C.M) C.S₆ (C.mkS₆ (b, j))).1.1
    rw [hfr]
    cases b
    · rw [C.end_t j]
      simp [thetaSixPerm, e₆, mkS₆, sigmaE, C.hM_all_tu u (Or.inr rfl)]
    · rw [C.end_u j]
      simp [thetaSixPerm, e₆, mkS₆, sigmaE, C.hM_all_tu t (Or.inl rfl)]
  apply thetaSixPerm_three_cycles_imp_odd C.perm
  rw [← numCycles_congr e₆ (thetaSixPerm C.perm), hret_conj, hcyc_ret]

/-- **Main off-diagonal cancellation for a fixed `M`**: the Fourier sum over all simple dual
circuits `L ⊆ M` visiting both `t` and `u` vanishes deterministically! -/
theorem both_circuits_sum_zero :
    let both := (Finset.univ.filter (fun L : Finset (Sym2 T.F) => T.IsSimpleDualCircuit L ∧ L ⊆ C.M)).filter
      (fun L => T.vertexOnDualSet L t ∧ T.vertexOnDualSet L u)
    ∑ L ∈ both, ∑ j : Fin 3, ∑ k : Fin 3,
      (if T.dualEdgeOfSpoke (t, j) ∉ L ∧ T.dualEdgeOfSpoke (u, k) ∉ L then
        omega3 ^ j.val * starRingEnd ℂ (omega3 ^ k.val) else 0) = 0 := by
  intro both
  have hP_disj_start : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → T.dualEdgeOfSpoke (t, j₁) ∉ C.P j₂ := by
    intro j₁ j₂ hne hmem
    rcases Finset.mem_image.mp hmem with ⟨i, hi, hEq⟩
    have hi_lt : i < C.mTime (C.mkS₆ (false, j₂)) := Finset.mem_range.mp hi
    rcases (dualEdgeOfSpoke_eq_iff T (((phiE T C.M) ^ i) (C.mkS₆ (false, j₂)).1).1 (t, j₁)).mp hEq with h1 | h2
    · by_cases hi0 : i = 0
      · subst hi0; exact hne (congrArg Prod.snd h1).symm
      · exact C.mTime_min (C.mkS₆ (false, j₂)) (Nat.pos_of_ne_zero hi0) hi_lt
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (congrArg Prod.fst h1)⟩)
    · have hface : (((phiE T C.M) ^ (i + 1)) (C.mkS₆ (false, j₂)).1).1.1 = t := by
        rw [pow_succ', Equiv.Perm.mul_apply, C.phiE_face]
        change (T.oppSpoke (((phiE T C.M) ^ i) (C.mkS₆ (false, j₂)).1).1).1 = t
        rw [h2, T.oppSpoke_invol]
      by_cases hlast : i + 1 = C.mTime (C.mkS₆ (false, j₂))
      · have h1 : i = C.mTime (C.mkS₆ (false, j₂)) - 1 := by omega
        have hend_face : (C.endDart (C.mkS₆ (false, j₂))).1.1.1 = t := by
          change (T.oppSpoke (((phiE T C.M) ^ (C.mTime (C.mkS₆ (false, j₂)) - 1)) (C.mkS₆ (false, j₂)).1).1).1 = t
          rw [← h1, h2, T.oppSpoke_invol]
        exact C.htu (hend_face.symm.trans (C.no_cap j₂))
      · exact C.mTime_min (C.mkS₆ (false, j₂)) (Nat.succ_pos i) (by omega)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hface⟩)
  let L_of : Fin 3 → Finset (Sym2 T.F) := fun j₀ => C.P (j₀ + 1) ∪ C.P (j₀ + 2)
  have hu_in_r : ∀ r : Fin 3, T.dualEdgeOfSpoke (u, C.perm r) ∈ C.P r := fun r => by
    rw [show C.P r = C.pathEdges (C.endDart (C.mkS₆ (true, C.perm r))) by rw [C.end_u, C.perm.symm_apply_apply]; rfl,
        C.pathEdges_end]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (C.mTime_pos _), rfl⟩
  have hL_of_mem : ∀ j₀ : Fin 3, L_of j₀ ∈ both := by
    intro j₀
    have hsubM : L_of j₀ ⊆ C.M := Finset.union_subset (C.P_sub_M _) (C.P_sub_M _)
    have hsubE : L_of j₀ ⊆ T.dualGraph.edgeFinset := Finset.Subset.trans hsubM C.hMsub
    have hL_darts : ∀ d : T.F × Fin 3, T.dualEdgeOfSpoke d ∈ L_of j₀ ↔
        ∃ r : Fin 3, r ≠ j₀ ∧ ∃ (b : Bool) (i : ℕ),
          i < C.mTime (if b then C.mkS₆ (true, C.perm r) else C.mkS₆ (false, r)) ∧
          d = (((phiE T C.M) ^ i) (if b then C.mkS₆ (true, C.perm r) else C.mkS₆ (false, r)).1).1 := by
      intro d
      constructor
      · intro hdL
        have hex : ∃ r : Fin 3, r ≠ j₀ ∧ T.dualEdgeOfSpoke d ∈ C.P r := by
          rcases Finset.mem_union.mp hdL with h1 | h2
          · exact ⟨j₀ + 1, by fin_cases j₀ <;> decide, h1⟩
          · exact ⟨j₀ + 2, by fin_cases j₀ <;> decide, h2⟩
        rcases hex with ⟨r, hrne, hdr⟩
        rcases Finset.mem_image.mp hdr with ⟨i, hi, hEq⟩
        have hi_lt : i < C.mTime (C.mkS₆ (false, r)) := Finset.mem_range.mp hi
        rcases (dualEdgeOfSpoke_eq_iff T d (((phiE T C.M) ^ i) (C.mkS₆ (false, r)).1).1).mp hEq.symm with h1 | h2
        · exact ⟨r, hrne, false, i, hi_lt, h1⟩
        · refine ⟨r, hrne, true, C.mTime (C.mkS₆ (false, r)) - 1 - i, ?_, ?_⟩
          · rw [if_pos rfl, ← C.end_t r, C.mTime_end]; omega
          · rw [if_pos rfl, ← C.end_t r, C.rev_walk _ (C.mTime (C.mkS₆ (false, r)) - 1 - i) (by omega),
                show C.mTime (C.mkS₆ (false, r)) - 1 - (C.mTime (C.mkS₆ (false, r)) - 1 - i) = i by omega]
            exact h2
      · rintro ⟨r, hrne, b, i, hi, rfl⟩
        have hr_or : r = j₀ + 1 ∨ r = j₀ + 2 := by fin_cases r <;> fin_cases j₀ <;> simp at hrne ⊢
        have hinP : T.dualEdgeOfSpoke (((phiE T C.M) ^ i) (if b then C.mkS₆ (true, C.perm r) else C.mkS₆ (false, r)).1).1 ∈ C.P r := by
          cases b
          · exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
          · simp only [↓reduceIte] at hi ⊢
            rw [show C.P r = C.pathEdges (C.endDart (C.mkS₆ (true, C.perm r))) by rw [C.end_u, C.perm.symm_apply_apply]; rfl,
                C.pathEdges_end]
            exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
        rcases hr_or with rfl | rfl
        · exact Finset.mem_union_left _ hinP
        · exact Finset.mem_union_right _ hinP
    have ht_not_j0 : T.dualEdgeOfSpoke (t, j₀) ∉ L_of j₀ := by
      simp only [L_of, Finset.mem_union, not_or]
      exact ⟨hP_disj_start j₀ (j₀ + 1) (by fin_cases j₀ <;> decide),
             hP_disj_start j₀ (j₀ + 2) (by fin_cases j₀ <;> decide)⟩
    have ht_in_1 : T.dualEdgeOfSpoke (t, j₀ + 1) ∈ L_of j₀ :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (C.mTime_pos _), rfl⟩)
    have ht_in_2 : T.dualEdgeOfSpoke (t, j₀ + 2) ∈ L_of j₀ :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (C.mTime_pos _), rfl⟩)
    have hu_not_j0 : T.dualEdgeOfSpoke (u, C.perm j₀) ∉ L_of j₀ := by
      intro hmem
      rcases (hL_darts (u, C.perm j₀)).mp hmem with ⟨r, hrne, b, i, hi, hEq⟩
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hi hEq
        by_cases hi0 : i = 0
        · subst hi0; exact C.htu.symm (congrArg Prod.fst hEq)
        · exact C.mTime_min (C.mkS₆ (false, r)) (Nat.pos_of_ne_zero hi0) hi
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (congrArg Prod.fst hEq).symm⟩)
      · simp only [↓reduceIte] at hi hEq
        by_cases hi0 : i = 0
        · subst hi0; exact hrne (C.perm.injective (congrArg Prod.snd hEq).symm)
        · exact C.mTime_min (C.mkS₆ (true, C.perm r)) (Nat.pos_of_ne_zero hi0) hi
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (congrArg Prod.fst hEq).symm⟩)
    have hcirc_j0 : T.IsSimpleDualCircuit (L_of j₀) := by
      refine ⟨hsubE, ⟨T.dualEdgeOfSpoke (t, j₀ + 1), ht_in_1⟩, ?_, ?_⟩
      · intro f
        by_cases hft : f = t
        · rw [hft]; right
          have hset : Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (t, j) ∈ L_of j₀) =
              Finset.univ.erase j₀ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
            constructor
            · intro hj hEq; exact ht_not_j0 (hEq ▸ hj)
            · intro hne
              have hor : j = j₀ + 1 ∨ j = j₀ + 2 := by fin_cases j <;> fin_cases j₀ <;> simp at hne ⊢
              rcases hor with rfl | rfl; exact ht_in_1; exact ht_in_2
          rw [hset, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
        · by_cases hfu : f = u
          · rw [hfu]; right
            have hset : Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (u, k) ∈ L_of j₀) =
                Finset.univ.erase (C.perm j₀) := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
              constructor
              · intro hk hEq; exact hu_not_j0 (hEq ▸ hk)
              · intro hne
                have hrne : C.perm.symm k ≠ j₀ := fun h => hne (by rw [← h, C.perm.apply_symm_apply])
                have hor : C.perm.symm k = j₀ + 1 ∨ C.perm.symm k = j₀ + 2 := by
                  generalize C.perm.symm k = r at hrne ⊢; fin_cases r <;> fin_cases j₀ <;> simp at hrne ⊢
                rw [← C.perm.apply_symm_apply k]
                rcases hor with h1 | h2
                · rw [h1]; exact Finset.mem_union_left _ (hu_in_r _)
                · rw [h2]; exact Finset.mem_union_right _ (hu_in_r _)
            rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          · by_cases hfL : ∃ j : Fin 3, T.dualEdgeOfSpoke (f, j) ∈ L_of j₀
            · right
              rcases hfL with ⟨j₁, hj₁⟩
              have heq_M : Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ L_of j₀) =
                  Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (f, j) ∈ C.M) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨fun h => hsubM h, fun hjM => ?_⟩
                rcases (hL_darts (f, j₁)).mp hj₁ with ⟨r, hrne, b, i, hi, hEq⟩
                have hi0 : i ≠ 0 := by
                  rintro rfl; cases b
                  · exact hft (congrArg Prod.fst hEq)
                  · exact hfu (congrArg Prod.fst hEq)
                let x := if b then C.mkS₆ (true, C.perm r) else C.mkS₆ (false, r)
                let d_i : dualDarts T C.M := ((phiE T C.M) ^ i) x.1
                have hd_not : d_i ∉ C.S₆ := C.mTime_min x (Nat.pos_of_ne_zero hi0) hi
                have hdeg2M : (Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (f, k) ∈ C.M)).card = 2 := by
                  rcases C.hMdeg_other f hft hfu with h0 | h2
                  · exfalso; exact deg_eq_zero_imp_not_mem h0 j hjM
                  · exact h2
                have hsig_face : (sigmaE T C.M d_i).1.1 = f :=
                  (C.sigmaE_face d_i).trans (congrArg Prod.fst hEq).symm
                have hne_sig : (sigmaE T C.M d_i).1.2 ≠ j₁ := fun h =>
                  (C.deg2_sigma d_i hd_not).1 (Subtype.ext (Prod.ext (hsig_face.trans (congrArg Prod.fst hEq)) (h.trans (congrArg Prod.snd hEq))))
                have hsetM : Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (f, k) ∈ C.M) =
                    {j₁, (sigmaE T C.M d_i).1.2} := by
                  refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hdeg2M, Finset.card_pair hne_sig.symm])).symm
                  intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                  rcases hk with rfl | rfl
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsubM hj₁⟩
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                      have := (Finset.mem_filter.mp (sigmaE T C.M d_i).2).2
                      rwa [show (f, (sigmaE T C.M d_i).1.2) = (sigmaE T C.M d_i).1 from Prod.ext hsig_face.symm rfl]⟩
                have hj_in : j ∈ ({j₁, (sigmaE T C.M d_i).1.2} : Finset (Fin 3)) := by
                  rw [← hsetM]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjM⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hj_in
                rcases hj_in with rfl | rfl
                · exact hj₁
                · have hprev : d_i = sigmaE T C.M (alphaE T C.M (((phiE T C.M) ^ (i - 1)) x.1)) := by
                    have h1 : i = (i - 1) + 1 := by omega
                    dsimp only [d_i]; conv_lhs => rw [h1, pow_succ', Equiv.Perm.mul_apply]
                    rfl
                  have hnot_α : alphaE T C.M (((phiE T C.M) ^ (i - 1)) x.1) ∉ C.S₆ := by
                    intro hmem
                    have hface := C.sigmaE_face (alphaE T C.M (((phiE T C.M) ^ (i - 1)) x.1))
                    exact hd_not (hprev ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hface ▸ (Finset.mem_filter.mp hmem).2⟩)
                  have hsig_eq : sigmaE T C.M d_i = alphaE T C.M (((phiE T C.M) ^ (i - 1)) x.1) := by
                    rw [hprev]; exact (C.deg2_sigma _ hnot_α).2.1
                  have hpair : (f, (sigmaE T C.M d_i).1.2) = (sigmaE T C.M d_i).1 := Prod.ext hsig_face.symm rfl
                  rw [hpair, hsig_eq, show (alphaE T C.M _).1 = T.oppSpoke _ from rfl, dualEdgeOfSpoke_opp]
                  exact (hL_darts _).mpr ⟨r, hrne, b, i - 1, by omega, rfl⟩
              rw [heq_M]
              rcases C.hMdeg_other f hft hfu with h0 | h2
              · exfalso; exact deg_eq_zero_imp_not_mem h0 j₁ (hsubM hj₁)
              · exact h2
            · left
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              exact fun j _ hj => hfL ⟨j, hj⟩
      · let G_L := SimpleGraph.fromEdgeSet (L_of j₀ : Set (Sym2 T.F))
        have hreach_r : ∀ r : Fin 3, r ≠ j₀ → ∀ i : ℕ, i < C.mTime (C.mkS₆ (false, r)) →
            G_L.Reachable t (((phiE T C.M) ^ i) (C.mkS₆ (false, r)).1).1.1 := by
          intro r hrne i hi
          induction i with
          | zero => exact SimpleGraph.Reachable.refl t
          | succ i ih =>
            have hadj : G_L.Adj (((phiE T C.M) ^ i) (C.mkS₆ (false, r)).1).1.1
                (T.oppSpoke (((phiE T C.M) ^ i) (C.mkS₆ (false, r)).1).1).1 :=
              ⟨(hL_darts _).mpr ⟨r, hrne, false, i, by simp; omega, rfl⟩, (T.oppSpoke_ne_face _).symm⟩
            have hface : (((phiE T C.M) ^ (i + 1)) (C.mkS₆ (false, r)).1).1.1 =
                (T.oppSpoke (((phiE T C.M) ^ i) (C.mkS₆ (false, r)).1).1).1 := by
              rw [pow_succ', Equiv.Perm.mul_apply]; exact C.phiE_face _
            rw [hface]; exact (ih (by omega)).trans hadj.reachable
        have hreach_uL : G_L.Reachable t u := by
          have hpos1 : 0 < C.mTime (C.mkS₆ (false, j₀ + 1)) := C.mTime_pos _
          have h1 := hreach_r (j₀ + 1) (by fin_cases j₀ <;> decide) (C.mTime (C.mkS₆ (false, j₀ + 1)) - 1) (by omega)
          have hadj : G_L.Adj (((phiE T C.M) ^ (C.mTime (C.mkS₆ (false, j₀ + 1)) - 1)) (C.mkS₆ (false, j₀ + 1)).1).1.1
              (T.oppSpoke (((phiE T C.M) ^ (C.mTime (C.mkS₆ (false, j₀ + 1)) - 1)) (C.mkS₆ (false, j₀ + 1)).1).1).1 :=
            ⟨(hL_darts _).mpr ⟨j₀ + 1, by fin_cases j₀ <;> decide, false, C.mTime (C.mkS₆ (false, j₀ + 1)) - 1, by simp; omega, rfl⟩,
             (T.oppSpoke_ne_face _).symm⟩
          have hu_eq : (T.oppSpoke (((phiE T C.M) ^ (C.mTime (C.mkS₆ (false, j₀ + 1)) - 1)) (C.mkS₆ (false, j₀ + 1)).1).1).1 = u :=
            C.no_cap (j₀ + 1)
          exact h1.trans (hu_eq ▸ hadj).reachable
        have hreach_all : ∀ f : T.F, T.vertexOnDualSet (L_of j₀) f → G_L.Reachable t f := by
          intro f ⟨j, hj⟩
          rcases (hL_darts (f, j)).mp hj with ⟨r, hrne, b, i, hi, hEq⟩
          have hf_eq : f = (((phiE T C.M) ^ i) (if b then C.mkS₆ (true, C.perm r) else C.mkS₆ (false, r)).1).1.1 :=
            congrArg Prod.fst hEq
          rw [hf_eq]
          cases b
          · exact hreach_r r hrne i hi
          · simp only [↓reduceIte] at hi ⊢
            have hru : ∀ n : ℕ, n < C.mTime (C.mkS₆ (true, C.perm r)) →
                G_L.Reachable u (((phiE T C.M) ^ n) (C.mkS₆ (true, C.perm r)).1).1.1 := by
              intro n hn
              induction n with
              | zero => exact SimpleGraph.Reachable.refl u
              | succ n ih =>
                have hadj : G_L.Adj (((phiE T C.M) ^ n) (C.mkS₆ (true, C.perm r)).1).1.1
                    (T.oppSpoke (((phiE T C.M) ^ n) (C.mkS₆ (true, C.perm r)).1).1).1 :=
                  ⟨(hL_darts _).mpr ⟨r, hrne, true, n, by simp; omega, rfl⟩, (T.oppSpoke_ne_face _).symm⟩
                have hface : (((phiE T C.M) ^ (n + 1)) (C.mkS₆ (true, C.perm r)).1).1.1 =
                    (T.oppSpoke (((phiE T C.M) ^ n) (C.mkS₆ (true, C.perm r)).1).1).1 := by
                  rw [pow_succ', Equiv.Perm.mul_apply]; exact C.phiE_face _
                rw [hface]; exact (ih (by omega)).trans hadj.reachable
            exact hreach_uL.trans (hru i hi)
        intro f₁ f₂ h1 h2
        exact (hreach_all f₁ h1).symm.trans (hreach_all f₂ h2)
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcirc_j0, hsubM⟩, ?_, ?_⟩
    · exact ⟨j₀ + 1, ht_in_1⟩
    · exact ⟨C.perm (j₀ + 1), Finset.mem_union_left _ (hu_in_r _)⟩
  have hboth_eq : both = Finset.univ.image L_of := by
    ext L
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hL
      have hLc : T.IsSimpleDualCircuit L := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2.1
      have hLM : L ⊆ C.M := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2.2
      have hLtu : T.vertexOnDualSet L t ∧ T.vertexOnDualSet L u := (Finset.mem_filter.mp hL).2
      have hdeg_tL := deg_L_eq2 hLc hLtu.1
      have hex_j0 : ∃ j₀ : Fin 3, T.dualEdgeOfSpoke (t, j₀) ∉ L := by
        by_contra hall; push Not at hall
        have : (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (t, j) ∈ L)).card = 3 := by
          rw [Finset.filter_true_of_mem (fun j _ => hall j), Finset.card_univ, Fintype.card_fin]
        omega
      rcases hex_j0 with ⟨j₀, hj₀⟩
      refine ⟨j₀, ?_⟩
      have hother_in : ∀ r : Fin 3, r ≠ j₀ → T.dualEdgeOfSpoke (t, r) ∈ L := by
        intro r hrne
        have hsub : Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (t, j) ∈ L) ⊆
            Finset.univ.erase j₀ := fun j hj =>
          Finset.mem_erase.mpr ⟨fun h => hj₀ (h ▸ (Finset.mem_filter.mp hj).2), Finset.mem_univ j⟩
        have heq : Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (t, j) ∈ L) =
            Finset.univ.erase j₀ := Finset.eq_of_subset_of_card_le hsub (by
          rw [hdeg_tL, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin])
        have hmem : r ∈ Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (t, j) ∈ L) := by
          rw [heq]; exact Finset.mem_erase.mpr ⟨hrne, Finset.mem_univ r⟩
        exact (Finset.mem_filter.mp hmem).2
      have hsub1 : L_of j₀ ⊆ L := by
        intro e he
        have hex : ∃ r : Fin 3, r ≠ j₀ ∧ e ∈ C.P r := by
          rcases Finset.mem_union.mp he with h1 | h2
          · exact ⟨j₀ + 1, by fin_cases j₀ <;> decide, h1⟩
          · exact ⟨j₀ + 2, by fin_cases j₀ <;> decide, h2⟩
        rcases hex with ⟨r, hrne, her⟩
        rcases Finset.mem_image.mp her with ⟨i, hi, rfl⟩
        exact (C.circ_step hLc hLM (C.mkS₆ (false, r)) i (Finset.mem_range.mp hi)).mpr (hother_in r hrne)
      have hL0c : T.IsSimpleDualCircuit (L_of j₀) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (hL_of_mem j₀)).1).2.1
      have hL0t : T.vertexOnDualSet (L_of j₀) t := (Finset.mem_filter.mp (hL_of_mem j₀)).2.1
      have hclosed_L0 : ∀ f : T.F, T.vertexOnDualSet (L_of j₀) f →
          ∀ j : Fin 3, T.dualEdgeOfSpoke (f, j) ∈ L → T.dualEdgeOfSpoke (f, j) ∈ L_of j₀ := by
        intro f hf0 j hjL
        have h2a := deg_L_eq2 hL0c hf0
        have h2b := deg_L_eq2 hLc ⟨j, hjL⟩
        have heq : Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (f, k) ∈ L_of j₀) =
            Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (f, k) ∈ L) :=
          Finset.eq_of_subset_of_card_le
            (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ k, hsub1 (Finset.mem_filter.mp hk).2⟩)
            (by rw [h2a, h2b])
        have hmem : j ∈ Finset.univ.filter (fun k : Fin 3 => T.dualEdgeOfSpoke (f, k) ∈ L_of j₀) := by
          rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjL⟩
        exact (Finset.mem_filter.mp hmem).2
      have hwalk_L0 : ∀ a b : T.F, (SimpleGraph.fromEdgeSet (L : Set (Sym2 T.F))).Walk a b →
          T.vertexOnDualSet (L_of j₀) a → T.vertexOnDualSet (L_of j₀) b := by
        intro a b w; induction w with
        | nil => exact id
        | @cons x y z hxy _ ih =>
          intro hx0
          have hdual := hLc.1 hxy.1
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hdual
          rcases hdual with ⟨j, hj⟩
          have he0 : T.dualEdgeOfSpoke (x, j) ∈ L_of j₀ := hclosed_L0 x hx0 j (by
            unfold FiniteSphericalTriangulation.dualEdgeOfSpoke; rw [hj]; exact hxy.1)
          have hy0 : T.vertexOnDualSet (L_of j₀) y := ⟨(T.oppSpoke (x, j)).2, by
            rw [← hj]
            have hpair : ((T.oppSpoke (x, j)).1, (T.oppSpoke (x, j)).2) = T.oppSpoke (x, j) := Prod.ext rfl rfl
            rwa [hpair, dualEdgeOfSpoke_opp]⟩
          exact ih hy0
      have hsub2 : L ⊆ L_of j₀ := by
        intro e he
        have hdual := hLc.1 he
        rw [SimpleGraph.mem_edgeFinset] at hdual
        induction e using Sym2.ind with
        | _ f₁ f₂ =>
          rw [SimpleGraph.mem_edgeSet] at hdual
          rcases hdual with ⟨j, rfl⟩
          obtain ⟨w⟩ := hLc.2.2.2 t f₁ hLtu.1 ⟨j, he⟩
          exact hclosed_L0 f₁ (hwalk_L0 t f₁ w hL0t) j he
      exact Finset.Subset.antisymm hsub1 hsub2
    · rintro ⟨j₀, rfl⟩; exact hL_of_mem j₀
  have hL_of_inj : Function.Injective L_of := by
    intro j₁ j₂ hEq
    by_contra hne
    have hnot : T.dualEdgeOfSpoke (t, j₁) ∉ L_of j₁ := by
      simp only [L_of, Finset.mem_union, not_or]
      exact ⟨hP_disj_start j₁ (j₁ + 1) (by fin_cases j₁ <;> decide),
             hP_disj_start j₁ (j₁ + 2) (by fin_cases j₁ <;> decide)⟩
    have hin : T.dualEdgeOfSpoke (t, j₁) ∈ L_of j₂ := by
      have hor : j₁ = j₂ + 1 ∨ j₁ = j₂ + 2 := by fin_cases j₁ <;> fin_cases j₂ <;> simp at hne ⊢
      rcases hor with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (C.mTime_pos _), rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (C.mTime_pos _), rfl⟩)
    exact hnot (hEq ▸ hin)
  rw [hboth_eq, Finset.sum_image (fun a _ b _ h => hL_of_inj h)]
  have hterm_j0 : ∀ j₀ : Fin 3,
      (∑ j : Fin 3, ∑ k : Fin 3,
        if T.dualEdgeOfSpoke (t, j) ∉ L_of j₀ ∧ T.dualEdgeOfSpoke (u, k) ∉ L_of j₀ then
          omega3 ^ j.val * starRingEnd ℂ (omega3 ^ k.val) else 0) =
      omega3 ^ j₀.val * starRingEnd ℂ (omega3 ^ (C.perm j₀).val) := by
    intro j₀
    have hLc := (Finset.mem_filter.mp (Finset.mem_filter.mp (hL_of_mem j₀)).1).2.1
    have hLM := (Finset.mem_filter.mp (Finset.mem_filter.mp (hL_of_mem j₀)).1).2.2
    have ht_iff : ∀ j : Fin 3, T.dualEdgeOfSpoke (t, j) ∉ L_of j₀ ↔ j = j₀ := by
      intro j; constructor
      · intro hnot; by_contra hne
        have hor : j = j₀ + 1 ∨ j = j₀ + 2 := by fin_cases j <;> fin_cases j₀ <;> simp at hne ⊢
        rcases hor with rfl | rfl
        · exact hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (C.mTime_pos _), rfl⟩))
        · exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (C.mTime_pos _), rfl⟩))
      · intro hj_eq; rw [hj_eq]
        simp only [L_of, Finset.mem_union, not_or]
        exact ⟨hP_disj_start j₀ (j₀ + 1) (by fin_cases j₀ <;> decide),
               hP_disj_start j₀ (j₀ + 2) (by fin_cases j₀ <;> decide)⟩
    have hu_iff : ∀ k : Fin 3, T.dualEdgeOfSpoke (u, k) ∉ L_of j₀ ↔ k = C.perm j₀ := by
      intro k
      have h1 := C.circ_end hLc hLM (C.mkS₆ (true, k))
      rw [C.end_u k] at h1
      have hnot_iff : T.dualEdgeOfSpoke (u, k) ∉ L_of j₀ ↔ T.dualEdgeOfSpoke (t, C.perm.symm k) ∉ L_of j₀ :=
        not_congr h1.symm
      rw [hnot_iff, ht_iff]
      exact ⟨fun h => by rw [← h, C.perm.apply_symm_apply], fun h => by rw [h, C.perm.symm_apply_apply]⟩
    simp_rw [ht_iff, hu_iff]
    rw [Finset.sum_eq_single j₀]
    · rw [Finset.sum_eq_single (C.perm j₀)]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro j _ hj; apply Finset.sum_eq_zero; intro k _; simp [hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hterm_j0]
  exact sum_omega_odd_perm C.perm C.perm_is_odd

end ThetaCtx

end PercolationRSW
