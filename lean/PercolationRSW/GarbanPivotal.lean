-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.HarrisFKG

@[expose] public section

/-!
# Proposition 2.18, Step 1. The pivotal difference bound

Write `S` for the whole finite domain and `U ⊆ S` for the square being recolored.
An average over a fresh sample on `U` implements conditioning on its exterior.
We use the two signed connection indicators on pivotal exteriors and the actual
crossing sign and its negative elsewhere. The latter cancel when we add the
two Harris inequalities. No division by an event probability is needed.
-/

namespace PercolationRSW
namespace Garban

noncomputable section

variable {V : Type*} [DecidableEq V] {S U : Finset V}

/-- Keep the exterior of `ω` and use `η` inside `U`. -/
def fill (U : Finset V) (ω η : V → Bool) : V → Bool :=
  fun v => if v ∈ U then η v else ω v

lemma fill_mono (U : Finset V) (ω : V → Bool) : Monotone (fill U ω) := by
  intro η ξ h v
  by_cases hv : v ∈ U
  · simpa [fill, hv] using h v
  · simp [fill, hv]

lemma fill_eq (ω : V → Bool) {η ξ : V → Bool} (h : ∀ v ∈ U, η v = ξ v) :
    fill U ω η = fill U ω ξ := by
  funext v
  by_cases hv : v ∈ U
  · simp [fill, hv, h v hv]
  · simp [fill, hv]

lemma fill_outside (ω η : V → Bool) :
    ∀ v ∈ S \ U, fill U ω η v = ω v := by
  intro v hv
  simp [fill, (Finset.mem_sdiff.mp hv).2]

/-- Averaging over the interior and then over the original sample gives the
original expectation. Swap the interior bits of two independent samples.
This preserves their joint weight for every Bernoulli parameter. -/
theorem finBoolExp_resample (p : unitInterval) (hUS : U ⊆ S) (f : (V → Bool) → ℝ) :
    finBoolExp p S (fun ω => finBoolExp p U (fun η => f (fill U ω η))) =
      finBoolExp p S f := by
  have enlarge (ω : V → Bool) :
      finBoolExp p U (fun η => f (fill U ω η)) =
        finBoolExp p S (fun η => f (fill U ω η)) :=
    (finBoolExp_subset p hUS _ fun _ _ h => congrArg f (fill_eq ω h)).symm
  let mix (a b : S → Bool) := fun v : S => if v.val ∈ U then b v else a v
  let swap (x : (S → Bool) × (S → Bool)) := (mix x.1 x.2, mix x.2 x.1)
  have inv : Function.Involutive swap := by
    intro x
    apply Prod.ext <;> funext v <;> by_cases hv : v.val ∈ U <;> simp [swap, mix, hv]
  let e : Equiv.Perm ((S → Bool) × (S → Bool)) := ⟨swap, swap, inv, inv⟩
  let wt (a : S → Bool) := ∏ v : S, bitWeight p (a v)
  have weights (a b : S → Bool) : wt (mix a b) * wt (mix b a) = wt a * wt b := by
    unfold wt
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hv : v.val ∈ U <;> simp [mix, hv, mul_comm]
  have configs (a b : S → Bool) :
      extendFalse S (mix a b) = fill U (extendFalse S a) (extendFalse S b) := by
    funext v
    by_cases hv : v ∈ S <;> simp [fill, extendFalse, mix, hv]
  let term (x : (S → Bool) × (S → Bool)) :=
    wt x.1 * (wt x.2 * f (extendFalse S x.1))
  calc
    _ = ∑ x, term (e x) := by
      simp only [enlarge]
      simp only [Fintype.sum_prod_type, finBoolExp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      change wt a * (wt b * f (fill U (extendFalse S a) (extendFalse S b))) =
        wt (mix a b) * (wt (mix b a) * f (extendFalse S (mix a b)))
      rw [← mul_assoc, ← mul_assoc, weights, configs]
    _ = ∑ x, term x := Equiv.sum_comp e term
    _ = finBoolExp p S f := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      change (∑ b, wt a * (wt b * f (extendFalse S a))) = wt a * f (extendFalse S a)
      rw [← Finset.mul_sum]
      exact congrArg (wt a * ·) (finBoolExp_const p S (f (extendFalse S a)))

/-- Harris on each exterior, then averaging. Only `g` must be supported on
the interior. The other factor can vary arbitrarily with the exterior. -/
theorem finBoolExp_harris_inside (p : unitInterval) (hUS : U ⊆ S)
    (g f : (V → Bool) → ℝ)
    (hg : ∀ η ξ, (∀ v ∈ U, η v = ξ v) → g η = g ξ)
    (hdir : (Monotone g ∧ ∀ ω, Monotone (fun η => f (fill U ω η))) ∨
            (Antitone g ∧ ∀ ω, Antitone (fun η => f (fill U ω η)))) :
    finBoolExp p S g * finBoolExp p S f ≤ finBoolExp p S (fun ω => g ω * f ω) := by
  rw [finBoolExp_subset p hUS g hg, ← finBoolExp_resample p hUS f,
    ← finBoolExp_mul_const, ← finBoolExp_resample p hUS (fun ω => g ω * f ω)]
  apply finBoolExp_mono
  intro ω
  have hfill (η : V → Bool) : g (fill U ω η) = g η :=
    hg _ _ fun v hv => by simp [fill, hv]
  have hdep : ∀ η ξ, (∀ v ∈ U, η v = ξ v) → f (fill U ω η) = f (fill U ω ξ) :=
    fun _ _ h => congrArg f (fill_eq ω h)
  simp only [hfill]
  rcases hdir with ⟨mg, mf⟩ | ⟨ag, af⟩
  · exact finBoolExp_harris p U g _ mg (mf ω) hg hdep
  · exact finBoolExp_harris_antitone p U g _ ag (af ω) hg hdep

/-! ## Crossing and circuit signs -/

open scoped Classical

variable {H F EB EW Cp Cm : Set (V → Bool)} {p : unitInterval} {ρ : ℝ}

/-- Real indicator for a configuration event. -/
def ind (A : Set (V → Bool)) (ω : V → Bool) : ℝ := if ω ∈ A then 1 else 0

/-- The crossing variable `X = 2 𝟙_H - 1`. -/
def crossingSign (H : Set (V → Bool)) (ω : V → Bool) : ℝ := 2 * ind H ω - 1

/-- The signed circuit variable, with ties contributing zero. -/
def circuitSign (Cp Cm : Set (V → Bool)) (ω : V → Bool) : ℝ := ind Cp ω - ind Cm ω

lemma exp_ind (p : unitInterval) (S : Finset V) (A : Set (V → Bool)) :
    finBoolExp p S (ind A) = finBoolProb p S (· ∈ A) := by
  rw [finBoolProb_eq_finBoolExp]
  rfl

lemma exp_sub (p : unitInterval) (S : Finset V) (f g : (V → Bool) → ℝ) :
    finBoolExp p S (fun ω => f ω - g ω) = finBoolExp p S f - finBoolExp p S g := by
  simp only [finBoolExp, mul_sub, Finset.sum_sub_distrib]

lemma circuitSign_centered (hp : finBoolProb p S (· ∈ Cp) = ρ)
    (hm : finBoolProb p S (· ∈ Cm) = ρ) : finBoolExp p S (circuitSign Cp Cm) = 0 := by
  unfold circuitSign
  rw [exp_sub, exp_ind, exp_ind, hp, hm, sub_self]

omit [DecidableEq V] in
lemma crossingSign_sq (H : Set (V → Bool)) (ω : V → Bool) :
    crossingSign H ω ^ 2 = 1 := by
  by_cases h : ω ∈ H <;> norm_num [crossingSign, ind, h]

omit [DecidableEq V] in
lemma circuitSign_abs_le (Cp Cm : Set (V → Bool)) (ω : V → Bool) :
    |circuitSign Cp Cm ω| ≤ 1 := by
  by_cases hp : ω ∈ Cp <;> by_cases hm : ω ∈ Cm <;> norm_num [circuitSign, ind, hp, hm]

omit [DecidableEq V] in
lemma crossingSign_compl (H : Set (V → Bool)) (ω : V → Bool) :
    crossingSign Hᶜ ω = -crossingSign H ω := by
  by_cases h : ω ∈ H <;> norm_num [crossingSign, ind, h]

omit [DecidableEq V] in
private lemma ind_le {A : Set (V → Bool)} {ω η : V → Bool} (h : ω ∈ A → η ∈ A) :
    ind A ω ≤ ind A η := by
  by_cases hω : ω ∈ A
  · simp [ind, hω, h hω]
  · by_cases hη : η ∈ A <;> simp [ind, hω, hη]

omit [DecidableEq V] in
private lemma ind_dep {A : Set (V → Bool)} (h : DependsOnFinset A U) :
    ∀ ω η, (∀ v ∈ U, ω v = η v) → ind A ω = ind A η := by
  intro ω η heq
  simp [ind, h ω η heq]

/-- On pivotal exteriors use the signed connection event. Elsewhere retain
the crossing sign, which is constant over the interior. -/
private def testSign (F E H : Set (V → Bool)) (ω : V → Bool) : ℝ :=
  if ω ∈ F then crossingSign E ω else crossingSign H ω

private lemma testSign_fill (E : Set (V → Bool)) (hF : DependsOnFinset F (S \ U))
    (hfix : ∀ ω ω', ω ∉ F → (∀ v ∈ S \ U, ω v = ω' v) → (ω ∈ H ↔ ω' ∈ H))
    (ω η : V → Bool) :
    testSign F E H (fill U ω η) =
      if ω ∈ F then crossingSign E (fill U ω η) else crossingSign H ω := by
  have hf := hF _ _ (fill_outside ω η)
  rw [testSign, if_congr hf rfl rfl]
  by_cases hω : ω ∈ F
  · simp [hω]
  · have hx := hfix ω _ hω (fun v hv => (fill_outside ω η v hv).symm)
    simp [hω, crossingSign, ind, ← hx]

omit [DecidableEq V] in
private lemma testSign_mul_le {E D : Set (V → Bool)} (h : E ∩ D ⊆ H) (ω : V → Bool) :
    ind D ω * testSign F E H ω ≤ ind D ω * crossingSign H ω := by
  by_cases hd : ω ∈ D
  · by_cases hf : ω ∈ F
    · by_cases he : ω ∈ E
      · simp [testSign, crossingSign, ind, hd, hf, he, h ⟨he, hd⟩]
      · by_cases hx : ω ∈ H <;> norm_num [testSign, crossingSign, ind, hd, hf, he, hx]
    · simp [testSign, hf]
  · simp [ind, hd]

omit [DecidableEq V] in
private lemma testSign_sum (F EB EW H : Set (V → Bool)) (ω : V → Bool) :
    testSign F EB H ω + testSign F EW Hᶜ ω =
      2 * (ind F ω - ind (F \ EB) ω - ind (F \ EW) ω) := by
  by_cases hf : ω ∈ F
  · by_cases hb : ω ∈ EB <;> by_cases hw : ω ∈ EW <;>
      norm_num [testSign, crossingSign, ind, hf, hb, hw]
  · rw [testSign, testSign, ite_eq_right hf, ite_eq_right hf, crossingSign_compl]
    simp [ind, hf]

end
end Garban

open Garban

variable {V : Type*} [DecidableEq V] {S U : Finset V}
  {H F EB EW Cp Cm : Set (V → Bool)} {p : unitInterval} {ρ : ℝ}

section Difference

variable (hUS : U ⊆ S) (hF : DependsOnFinset F (S \ U))
  (hfix : ∀ ω ω', ω ∉ F → (∀ v ∈ S \ U, ω v = ω' v) → (ω ∈ H ↔ ω' ∈ H))
  (hCpU : DependsOnFinset Cp U) (hCmU : DependsOnFinset Cm U)
  (hCp : IsUpperSet Cp) (hCm : IsLowerSet Cm)
  (hp : finBoolProb p S (· ∈ Cp) = ρ) (hm : finBoolProb p S (· ∈ Cm) = ρ)
  (hEB : ∀ ω, IsUpperSet (fill U ω ⁻¹' EB)) (hEW : ∀ ω, IsLowerSet (fill U ω ⁻¹' EW))
  (hB : EB ∩ Cp ⊆ H) (hW : EW ∩ Cm ⊆ Hᶜ)

include hUS hF hfix hCpU hCmU hCp hCm hp hm hEB hEW hB hW

/-- Proposition 2.18, Step 1, equation `garban-diff-bound`. Only the
interior monotonicity of the connection events is used. The pivotal event
can be nonmonotone and the black crossing need not be unbiased. -/
theorem garban_step1_diff_bound :
    2 * ρ * (finBoolProb p S (· ∈ F) - finBoolProb p S (· ∈ F \ EB) -
        finBoolProb p S (· ∈ F \ EW)) ≤
      finBoolExp p S (fun ω => crossingSign H ω * circuitSign Cp Cm ω) := by
  classical
  have hfix' : ∀ ω ω', ω ∉ F → (∀ v ∈ S \ U, ω v = ω' v) → (ω ∈ Hᶜ ↔ ω' ∈ Hᶜ) :=
    fun ω ω' hf heq => not_congr (hfix ω ω' hf heq)
  -- Apply conditional Harris once for black and once for white.
  have hb := finBoolExp_harris_inside p hUS (ind Cp) (testSign F EB H)
    (ind_dep hCpU) (.inl ⟨fun _ _ h => ind_le (hCp h), by
      intro ω η ξ h
      simp only [testSign_fill EB hF hfix]
      split
      · exact sub_le_sub_right (mul_le_mul_of_nonneg_left (ind_le (hEB ω h)) (by norm_num)) _
      · exact le_rfl⟩)
  have hw := finBoolExp_harris_inside p hUS (ind Cm) (testSign F EW Hᶜ)
    (ind_dep hCmU) (.inr ⟨fun _ _ h => ind_le (hCm h), by
      intro ω η ξ h
      simp only [testSign_fill EW hF hfix']
      split
      · exact sub_le_sub_right (mul_le_mul_of_nonneg_left (ind_le (hEW ω h)) (by norm_num)) _
      · exact le_rfl⟩)
  rw [exp_ind, hp] at hb
  rw [exp_ind, hm] at hw
  calc
    _ = ρ * finBoolExp p S (fun ω => testSign F EB H ω + testSign F EW Hᶜ ω) := by
      simp only [testSign_sum, finBoolExp_mul_const, exp_sub, exp_ind]
      ring
    _ ≤ finBoolExp p S (fun ω => ind Cp ω * testSign F EB H ω +
        ind Cm ω * testSign F EW Hᶜ ω) := by
      rw [finBoolExp_add, mul_add, finBoolExp_add]
      exact add_le_add hb hw
    _ ≤ _ := by
      apply finBoolExp_mono
      intro ω
      refine (add_le_add (testSign_mul_le (F := F) hB ω)
        (testSign_mul_le (F := F) hW ω)).trans_eq ?_
      rw [crossingSign_compl, circuitSign]
      ring

/-- Equation `garban-XCj` after the two unconditional quarter-error bounds.
Nonnegativity of the common probability follows from its finite sum. -/
theorem garban_step1
    (herrB : finBoolProb p S (· ∈ F \ EB) ≤ 1 / 4 * finBoolProb p S (· ∈ F))
    (herrW : finBoolProb p S (· ∈ F \ EW) ≤ 1 / 4 * finBoolProb p S (· ∈ F)) :
    ρ * finBoolProb p S (· ∈ F) ≤
      finBoolExp p S (fun ω => crossingSign H ω * circuitSign Cp Cm ω) := by
  have hρ : 0 ≤ ρ := by
    rw [← hp, ← exp_ind]
    exact finBoolExp_nonneg p S (fun ω => by unfold ind; split <;> norm_num)
  refine le_trans ?_ (garban_step1_diff_bound hUS hF hfix hCpU hCmU hCp hCm hp hm hEB hEW hB hW)
  rw [mul_comm 2 ρ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [herrB, herrW]) hρ

/-- The same estimate for covariance, using exact centering of the circuit sign. -/
theorem garban_step1_covariance
    (herrB : finBoolProb p S (· ∈ F \ EB) ≤ 1 / 4 * finBoolProb p S (· ∈ F))
    (herrW : finBoolProb p S (· ∈ F \ EW) ≤ 1 / 4 * finBoolProb p S (· ∈ F)) :
    ρ * finBoolProb p S (· ∈ F) ≤
      finBoolExp p S (fun ω => crossingSign H ω * circuitSign Cp Cm ω) -
        finBoolExp p S (crossingSign H) * finBoolExp p S (circuitSign Cp Cm) := by
  rw [circuitSign_centered hp hm, mul_zero, sub_zero]
  exact garban_step1 hUS hF hfix hCpU hCmU hCp hCm hp hm hEB hEW hB hW herrB herrW

end Difference

namespace Garban

/-- Recoloring all of `U` black gives a crossing, while recoloring it white does not. -/
def pivotal (U : Finset V) (H : Set (V → Bool)) : Set (V → Bool) :=
  {ω | fill U ω (fun _ => true) ∈ H ∧ fill U ω (fun _ => false) ∉ H}

private lemma fill_mem_iff (hHS : DependsOnFinset H S) {ω ω' : V → Bool}
    (heq : ∀ v ∈ S \ U, ω v = ω' v) (η : V → Bool) :
    fill U ω η ∈ H ↔ fill U ω' η ∈ H := by
  apply hHS
  intro v hv
  by_cases hu : v ∈ U
  · simp [fill, hu]
  · simp [fill, hu, heq v (Finset.mem_sdiff.mpr ⟨hv, hu⟩)]

/-- Pivotality depends only on the exterior bits, even for a nonmonotone event. -/
lemma pivotal_depends (U : Finset V) (hHS : DependsOnFinset H S) :
    DependsOnFinset (pivotal U H) (S \ U) := by
  intro ω ω' heq
  exact and_congr (fill_mem_iff hHS heq _) (not_congr (fill_mem_iff hHS heq _))

private lemma mem_iff_black_of_not_pivotal (hH : IsUpperSet H) {ω : V → Bool}
    (hf : ω ∉ pivotal U H) : ω ∈ H ↔ fill U ω (fun _ => true) ∈ H := by
  have hmin : fill U ω (fun _ => false) ≤ ω := by
    intro v
    by_cases hv : v ∈ U <;> simp [fill, hv]
  have hmax : ω ≤ fill U ω (fun _ => true) := by
    intro v
    by_cases hv : v ∈ U <;> simp [fill, hv]
  refine ⟨hH hmax, fun hb => hH hmin ?_⟩
  by_contra hw
  exact hf ⟨hb, hw⟩

/-- For an increasing crossing the two extreme recolorings agree off the
pivotal event, so every filling gives the same crossing value there. -/
lemma fixed_off_pivotal (hH : IsUpperSet H) (hHS : DependsOnFinset H S)
    (ω ω' : V → Bool) (hf : ω ∉ pivotal U H) (heq : ∀ v ∈ S \ U, ω v = ω' v) :
    ω ∈ H ↔ ω' ∈ H := by
  have hf' : ω' ∉ pivotal U H := mt ((pivotal_depends U hHS ω ω' heq).mpr) hf
  exact (mem_iff_black_of_not_pivotal hH hf).trans
    ((fill_mem_iff hHS heq _).trans (mem_iff_black_of_not_pivotal hH hf').symm)

end Garban

/-- Proposition 2.18, Step 1 with the actual recoloring event. Global
monotonicity of the two path events suffices for their interior monotonicity. -/
theorem garban_step1_pivotal (hUS : U ⊆ S) (hHS : DependsOnFinset H S) (hH : IsUpperSet H)
    (hCpU : DependsOnFinset Cp U) (hCmU : DependsOnFinset Cm U)
    (hCp : IsUpperSet Cp) (hCm : IsLowerSet Cm)
    (hp : finBoolProb p S (· ∈ Cp) = ρ) (hm : finBoolProb p S (· ∈ Cm) = ρ)
    (hEB : IsUpperSet EB) (hEW : IsLowerSet EW) (hB : EB ∩ Cp ⊆ H) (hW : EW ∩ Cm ⊆ Hᶜ)
    (herrB : finBoolProb p S (· ∈ pivotal U H \ EB) ≤ 1 / 4 * finBoolProb p S (· ∈ pivotal U H))
    (herrW : finBoolProb p S (· ∈ pivotal U H \ EW) ≤ 1 / 4 * finBoolProb p S (· ∈ pivotal U H)) :
    ρ * finBoolProb p S (· ∈ pivotal U H) ≤
      finBoolExp p S (fun ω => crossingSign H ω * circuitSign Cp Cm ω) :=
  garban_step1 hUS (pivotal_depends U hHS) (fixed_off_pivotal hH hHS)
    hCpU hCmU hCp hCm hp hm
    (fun ω _ _ h => hEB (fill_mono U ω h)) (fun ω _ _ h => hEW (fill_mono U ω h))
    hB hW herrB herrW

/-! ## Critical percolation and color symmetry -/

namespace Garban

/-- Given the black circuit event `A`, retain it only when white has no circuit. -/
def blackOnly (A : Set (V → Bool)) : Set (V → Bool) := A \ (flipConfig ⁻¹' A)

/-- The color-reversed event. -/
def whiteOnly (A : Set (V → Bool)) : Set (V → Bool) := (flipConfig ⁻¹' A) \ A

omit [DecidableEq V] in
lemma circuit_only_depends {A : Set (V → Bool)} (hAU : DependsOnFinset A U) :
    DependsOnFinset (blackOnly A) U ∧ DependsOnFinset (whiteOnly A) U := by
  have hf : DependsOnFinset (flipConfig ⁻¹' A) U := by
    intro ω ω' heq
    exact hAU (flipConfig ω) (flipConfig ω') fun v hv => by simp [flipConfig, heq v hv]
  exact ⟨fun ω ω' h => and_congr (hAU ω ω' h) (not_congr (hf ω ω' h)),
    fun ω ω' h => and_congr (hf ω ω' h) (not_congr (hAU ω ω' h))⟩

omit [DecidableEq V] in
lemma circuit_only_mono {A : Set (V → Bool)} (hA : IsUpperSet A) :
    IsUpperSet (blackOnly A) ∧ IsLowerSet (whiteOnly A) := by
  have hf : IsLowerSet (flipConfig ⁻¹' A) := by
    intro η ω h hη
    have hle : flipConfig η ≤ flipConfig ω := by
      intro v
      have hv := h v
      unfold flipConfig
      revert hv
      cases ω v <;> cases η v <;> simp
    exact hA hle hη
  exact ⟨fun _ _ h hx => ⟨hA h hx.1, fun hy => hx.2 (hf h hy)⟩,
    fun _ _ h hy => ⟨hf h hy.1, fun hx => hy.2 (hA h hx)⟩⟩

/-- Color symmetry alone gives the common mass of the two signs. -/
lemma circuit_only_prob_eq (T : PeriodicTriangulation) {U : Finset T.V}
    {A : Set (T.V → Bool)} (hAU : DependsOnFinset A U) :
    T.critMeasure.real (whiteOnly A) = T.critMeasure.real (blackOnly A) := by
  have heq : whiteOnly A = flipConfig ⁻¹' blackOnly A := by
    ext ω
    have hinv : flipConfig (flipConfig ω) = ω := by funext v; simp [flipConfig]
    simp only [whiteOnly, blackOnly, Set.mem_sdiff, Set.mem_preimage, hinv]
  rw [heq]
  exact critMeasure_flip_eq T (circuit_only_depends hAU).1

end Garban

/-- Critical specialization. Start from a single increasing black circuit event on
`U` and form the two exclusive signs by color reversal. The errors and pivotal
probability are stated directly under the triangulation's percolation measure. -/
theorem garban_step1_critical (T : PeriodicTriangulation) {S U : Finset T.V}
    {H A EB EW : Set (T.V → Bool)} (hUS : U ⊆ S)
    (hHS : DependsOnFinset H S) (hH : IsUpperSet H)
    (hAU : DependsOnFinset A U) (hA : IsUpperSet A)
    (hEBS : DependsOnFinset EB S) (hEWS : DependsOnFinset EW S)
    (hEB : IsUpperSet EB) (hEW : IsLowerSet EW)
    (hB : EB ∩ blackOnly A ⊆ H) (hW : EW ∩ whiteOnly A ⊆ Hᶜ)
    (herrB : T.critMeasure.real (pivotal U H \ EB) ≤ 1 / 4 * T.critMeasure.real (pivotal U H))
    (herrW : T.critMeasure.real (pivotal U H \ EW) ≤ 1 / 4 * T.critMeasure.real (pivotal U H)) :
    T.critMeasure.real (blackOnly A) * T.critMeasure.real (pivotal U H) ≤
      finBoolExp PeriodicTriangulation.halfParam S
        (fun ω => crossingSign H ω * circuitSign (blackOnly A) (whiteOnly A) ω) := by
  have bridge {E : Set (T.V → Bool)} (hE : DependsOnFinset E S) :
      T.critMeasure.real E = finBoolProb PeriodicTriangulation.halfParam S (· ∈ E) :=
    infinitePi_bernoulli_real_eq_finBoolProb _ _ _ hE
  have hFS : DependsOnFinset (pivotal U H) S :=
    fun ω ω' h => pivotal_depends U hHS ω ω' (fun v hv => h v (Finset.mem_sdiff.mp hv).1)
  have err {E : Set (T.V → Bool)} (hE : DependsOnFinset E S) :
      DependsOnFinset (pivotal U H \ E) S :=
    fun ω ω' h => and_congr (hFS ω ω' h) (not_congr (hE ω ω' h))
  rw [bridge (err hEBS), bridge hFS] at herrB
  rw [bridge (err hEWS), bridge hFS] at herrW
  rw [bridge hFS]
  obtain ⟨dp, dm⟩ := circuit_only_depends hAU
  obtain ⟨mp, mm⟩ := circuit_only_mono hA
  have enlarge {E : Set (T.V → Bool)} (hE : DependsOnFinset E U) : DependsOnFinset E S :=
    fun ω ω' h => hE ω ω' (fun v hv => h v (hUS hv))
  exact garban_step1_pivotal hUS hHS hH dp dm mp mm (bridge (enlarge dp)).symm
    ((bridge (enlarge dm)).symm.trans (circuit_only_prob_eq T hAU)) hEB hEW hB hW herrB herrW

end PercolationRSW
