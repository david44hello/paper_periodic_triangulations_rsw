-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-Support Product Measure, Harris–FKG, Locally Monotone FKG, and Symmetries

Self-contained proofs (from Mathlib's `Measure.infinitePi` and `bernoulliMeasure`) of:
1. Finite-support reduction (`percMeasure_real_eq_finBoolProb`): for any event `A` depending on a
   finite vertex set `S : Finset V`, `(percMeasure T p).real A = finBoolProb p S (· ∈ A)`.
2. **Independence of disjoint-support events** (`percMeasure_inter_eq_mul_of_disjoint`).
3. **Harris–FKG inequality** for finite-support increasing events (`harris_fkg_upper`),
   decreasing events (`harris_fkg_lower`), and finite families (`harris_fkg_finset`).
4. **Locally monotone FKG inequality** (Nolin 2008, Lemma 12: `locally_monotone_fkg`).
5. **Exact color-swap invariance at `p = 1/2`** (`critMeasure_flip_invariant`) and
   **`Λ`-translation invariance** (`percMeasure_shift_invariant`).
-/

namespace PercolationRSW

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

section FiniteBoolProb

variable {V : Type*} [DecidableEq V]

/-- Extend a partial configuration `f : S → Bool` to `V → Bool` by `false` outside `S`. -/
def extendFalse (S : Finset V) (f : S → Bool) : V → Bool :=
  fun w => if hw : w ∈ S then f ⟨w, hw⟩ else false

/-- Single-bit Bernoulli weight `w_p(b) = p` if `b = true`, `1 - p` if `b = false`. -/
noncomputable def bitWeight (p : unitInterval) (b : Bool) : ℝ :=
  if b then (p : ℝ) else (1 - (p : ℝ))

lemma bitWeight_nonneg (p : unitInterval) (b : Bool) : 0 ≤ bitWeight p b := by
  cases b <;> simp [bitWeight]
  · linarith [p.2.2]
  · exact p.2.1

lemma bitWeight_sum (p : unitInterval) : bitWeight p true + bitWeight p false = 1 := by
  simp [bitWeight]

/-- Finite-product expectation of a real function `g : (V → Bool) → ℝ` on a finite set `S`. -/
noncomputable def finBoolExp (p : unitInterval) (S : Finset V) (g : (V → Bool) → ℝ) : ℝ :=
  ∑ f : S → Bool, (∏ v : S, bitWeight p (f v)) * g (extendFalse S f)

/-- Finite-product probability of a predicate `P : (V → Bool) → Prop` on a finite set `S`. -/
noncomputable def finBoolProb (p : unitInterval) (S : Finset V) (P : (V → Bool) → Prop) : ℝ := by
  classical
  exact finBoolExp p S (fun ω => if P ω then 1 else 0)

omit [DecidableEq V] in
lemma prod_bitWeight_nonneg (p : unitInterval) (S : Finset V) (f : S → Bool) :
    0 ≤ ∏ v : S, bitWeight p (f v) :=
  Finset.prod_nonneg fun v _ => bitWeight_nonneg p (f v)

lemma sum_prod_bitWeight (p : unitInterval) (S : Finset V) :
    ∑ f : S → Bool, (∏ v : S, bitWeight p (f v)) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : S) (b : Bool) => bitWeight p b)]
  apply Finset.prod_eq_one
  intro v _
  rw [Fintype.sum_bool, bitWeight_sum]

lemma finBoolExp_const (p : unitInterval) (S : Finset V) (c : ℝ) :
    finBoolExp p S (fun _ => c) = c := by
  unfold finBoolExp
  rw [← Finset.sum_mul, sum_prod_bitWeight, one_mul]

lemma finBoolExp_add (p : unitInterval) (S : Finset V) (g h : (V → Bool) → ℝ) :
    finBoolExp p S (fun ω => g ω + h ω) = finBoolExp p S g + finBoolExp p S h := by
  simp only [finBoolExp, mul_add, Finset.sum_add_distrib]

lemma finBoolExp_mul_const (p : unitInterval) (S : Finset V) (c : ℝ) (g : (V → Bool) → ℝ) :
    finBoolExp p S (fun ω => c * g ω) = c * finBoolExp p S g := by
  simp only [finBoolExp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  ring

lemma finBoolExp_mono (p : unitInterval) (S : Finset V) {g h : (V → Bool) → ℝ}
    (hgh : ∀ ω, g ω ≤ h ω) : finBoolExp p S g ≤ finBoolExp p S h := by
  apply Finset.sum_le_sum
  intro f _
  exact mul_le_mul_of_nonneg_left (hgh _) (prod_bitWeight_nonneg p S f)

lemma finBoolExp_nonneg (p : unitInterval) (S : Finset V) {g : (V → Bool) → ℝ}
    (hg : ∀ ω, 0 ≤ g ω) : 0 ≤ finBoolExp p S g := by
  simpa [finBoolExp_const] using finBoolExp_mono p S hg

/-- Splitting `finBoolExp` on `insert a S` (`a ∉ S`) by conditioning on coordinate `a`. -/
lemma finBoolExp_insert (p : unitInterval) {a : V} {S : Finset V} (ha : a ∉ S)
    (φ : (V → Bool) → ℝ)
    (hφ : ∀ ω ω', (∀ v ∈ insert a S, ω v = ω' v) → φ ω = φ ω') :
    finBoolExp p (insert a S) φ =
      (p : ℝ) * finBoolExp p S (fun ω => φ (Function.update ω a true)) +
      (1 - (p : ℝ)) * finBoolExp p S (fun ω => φ (Function.update ω a false)) := by
  unfold finBoolExp
  let e : (↥(insert a S) → Bool) ≃ (Bool × (↥S → Bool)) :=
    { toFun := fun f => (f ⟨a, Finset.mem_insert_self a S⟩,
        fun v => f ⟨v.1, Finset.mem_insert_of_mem v.2⟩)
      invFun := fun ⟨b, f⟩ v =>
        if hv : v.1 = a then b else f ⟨v.1, (Finset.mem_insert.mp v.2).resolve_left hv⟩
      left_inv := fun f => by
        ext ⟨v, hv⟩
        by_cases hva : v = a
        · subst hva; simp
        · simp [hva]
      right_inv := fun ⟨b, f⟩ => by
        ext
        · simp
        · rename_i v
          have hva : v.1 ≠ a := fun h => ha (h ▸ v.2)
          simp [hva] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [Finset.mul_sum, Finset.mul_sum]
  have hterm : ∀ (b : Bool) (f : ↥S → Bool),
      (∏ v : ↥(insert a S), bitWeight p (e.symm (b, f) v)) *
        φ (extendFalse (insert a S) (e.symm (b, f))) =
      bitWeight p b * ((∏ v : ↥S, bitWeight p (f v)) * φ (Function.update (extendFalse S f) a b)) := by
    intro b f
    have hprod : (∏ v : ↥(insert a S), bitWeight p (e.symm (b, f) v)) =
        bitWeight p b * ∏ v : ↥S, bitWeight p (f v) := by
      have h1 : (∏ v : ↥(insert a S), bitWeight p (e.symm (b, f) v)) =
          ∏ v ∈ insert a S, bitWeight p (if v = a then b else extendFalse S f v) := by
        rw [← Finset.prod_coe_sort (insert a S)]
        refine Finset.prod_congr rfl fun v _ => ?_
        by_cases hva : v.1 = a
        · simp [e, hva]
        · have hvS : v.1 ∈ S := (Finset.mem_insert.mp v.2).resolve_left hva
          simp [e, hva, extendFalse, hvS]
      rw [h1, Finset.prod_insert ha]
      simp only [ite_true]
      congr 1
      rw [← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun v _ => ?_
      have hva : v.1 ≠ a := fun h => ha (h ▸ v.2)
      simp [hva, extendFalse, v.2]
    have hval : φ (extendFalse (insert a S) (e.symm (b, f))) =
        φ (Function.update (extendFalse S f) a b) := by
      apply hφ
      intro v hv
      by_cases hva : v = a
      · subst hva
        simp [extendFalse, e, Function.update]
      · have hvS : v ∈ S := (Finset.mem_insert.mp hv).resolve_left hva
        simp [extendFalse, e, hva, hvS, Function.update]
    rw [hprod, hval]
    ring
  congr 1
  · refine Finset.sum_congr rfl fun f _ => ?_
    simpa [bitWeight] using hterm true f
  · refine Finset.sum_congr rfl fun f _ => ?_
    simpa [bitWeight] using hterm false f

/-- `finBoolExp` is invariant under enlarging the finite support `S ⊆ T` when `φ` depends only on
`S`. -/
lemma finBoolExp_subset (p : unitInterval) {S T : Finset V} (hST : S ⊆ T)
    (φ : (V → Bool) → ℝ) (hφ : ∀ ω ω', (∀ v ∈ S, ω v = ω' v) → φ ω = φ ω') :
    finBoolExp p T φ = finBoolExp p S φ := by
  have hdiff : T = (T \ S) ∪ S := (Finset.sdiff_union_of_subset hST).symm
  have hdisj : Disjoint (T \ S) S := Finset.sdiff_disjoint
  suffices ∀ (D : Finset V), Disjoint D S → finBoolExp p (D ∪ S) φ = finBoolExp p S φ by
    rw [hdiff]
    exact this (T \ S) hdisj
  intro D
  induction D using Finset.induction_on with
  | empty => intro _; simp
  | @insert a D haD ih =>
    intro hdisj
    have haS : a ∉ S := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a D)
    have hDdisj : Disjoint D S :=
      Finset.disjoint_of_subset_left (Finset.subset_insert a D) hdisj
    have haDS : a ∉ D ∪ S := by simp [haD, haS]
    rw [Finset.insert_union, finBoolExp_insert p haDS]
    · have hT : (fun ω => φ (Function.update ω a true)) = φ := by
        funext ω; apply hφ; intro v hv
        have : v ≠ a := fun h => haS (h ▸ hv)
        simp [Function.update, this]
      have hF : (fun ω => φ (Function.update ω a false)) = φ := by
        funext ω; apply hφ; intro v hv
        have : v ≠ a := fun h => haS (h ▸ hv)
        simp [Function.update, this]
      rw [hT, hF, ih hDdisj]
      ring
    · intro ω ω' h
      apply hφ
      intro v hv
      exact h v (Finset.mem_insert_of_mem (Finset.mem_union_right D hv))

/-- **Product factorization on disjoint finite sets** (`finBoolExp` of a product of functions
depending on disjoint sets `S₁, S₂` equals the product of expectations). -/
theorem finBoolExp_mul_of_disjoint (p : unitInterval) {S₁ S₂ : Finset V} (hdisj : Disjoint S₁ S₂)
    (g h : (V → Bool) → ℝ)
    (hg : ∀ ω ω', (∀ v ∈ S₁, ω v = ω' v) → g ω = g ω')
    (hh : ∀ ω ω', (∀ v ∈ S₂, ω v = ω' v) → h ω = h ω') :
    finBoolExp p (S₁ ∪ S₂) (fun ω => g ω * h ω) = finBoolExp p S₁ g * finBoolExp p S₂ h := by
  induction S₁ using Finset.induction_on generalizing g with
  | empty =>
    have hgconst : ∀ ω, g ω = g (fun _ => false) := fun ω => hg ω _ (by simp)
    have h1 : (fun ω => g ω * h ω) = fun ω => g (fun _ => false) * h ω := by
      funext ω; rw [hgconst ω]
    rw [Finset.empty_union, h1, finBoolExp_mul_const]
    have h2 : finBoolExp p ∅ g = g (fun _ => false) := by
      have : g = fun _ => g (fun _ => false) := funext hgconst
      rw [this, finBoolExp_const]
    rw [h2]
  | @insert a S₁ ha ih =>
    have haS₂ : a ∉ S₂ := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a S₁)
    have hdisj' : Disjoint S₁ S₂ :=
      Finset.disjoint_of_subset_left (Finset.subset_insert a S₁) hdisj
    have haU : a ∉ S₁ ∪ S₂ := by simp [ha, haS₂]
    rw [Finset.insert_union, finBoolExp_insert p haU]
    · have hupd : ∀ b : Bool,
          (fun ω => g (Function.update ω a b) * h (Function.update ω a b)) =
          (fun ω => g (Function.update ω a b) * h ω) := by
        intro b; funext ω; congr 1
        apply hh; intro v hv
        have : v ≠ a := fun heq => haS₂ (heq ▸ hv)
        simp [Function.update, this]
      rw [hupd true, hupd false]
      have hgdep : ∀ b : Bool, ∀ ω ω', (∀ v ∈ S₁, ω v = ω' v) →
          g (Function.update ω a b) = g (Function.update ω' a b) := by
        intro b ω ω' hEq
        apply hg; intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hvS₁
        · simp [Function.update]
        · have : v ≠ a := fun heq => ha (heq ▸ hvS₁)
          simp [Function.update, this, hEq v hvS₁]
      rw [ih hdisj' _ (hgdep true), ih hdisj' _ (hgdep false)]
      rw [finBoolExp_insert p ha g hg]
      ring
    · intro ω ω' hEq
      congr 1
      · apply hg; intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hvS₁
        · exact hEq v (Finset.mem_insert_self _ _)
        · exact hEq v (Finset.mem_insert_of_mem (Finset.mem_union_left S₂ hvS₁))
      · apply hh; intro v hv
        exact hEq v (Finset.mem_insert_of_mem (Finset.mem_union_right S₁ hv))

/-- **Finite functional Harris–FKG inequality**:
for monotone functions `g, h : (V → Bool) → ℝ` depending only on a finite set `S : Finset V`,
`E[g] * E[h] ≤ E[g * h]`. -/
theorem finBoolExp_harris (p : unitInterval) :
    ∀ (S : Finset V) (g h : (V → Bool) → ℝ),
      Monotone g → Monotone h →
      (∀ ω ω', (∀ v ∈ S, ω v = ω' v) → g ω = g ω') →
      (∀ ω ω', (∀ v ∈ S, ω v = ω' v) → h ω = h ω') →
      finBoolExp p S g * finBoolExp p S h ≤ finBoolExp p S (fun ω => g ω * h ω) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro g h _ _ hgd hhd
    have hg0 : g = fun _ => g (fun _ => false) := funext fun ω => hgd ω _ (by simp)
    have hh0 : h = fun _ => h (fun _ => false) := funext fun ω => hhd ω _ (by simp)
    rw [hg0, hh0]
    simp [finBoolExp]
  | @insert a S ha ih =>
    intro g h hg hh hgd hhd
    let gT : (V → Bool) → ℝ := fun ω => g (Function.update ω a true)
    let gF : (V → Bool) → ℝ := fun ω => g (Function.update ω a false)
    let hT : (V → Bool) → ℝ := fun ω => h (Function.update ω a true)
    let hF : (V → Bool) → ℝ := fun ω => h (Function.update ω a false)
    have hupd_mono : ∀ (b : Bool), Monotone (fun ω : V → Bool => Function.update ω a b) := by
      intro b ω₁ ω₂ hle v
      by_cases hva : v = a
      · subst hva; simp [Function.update]
      · simp [Function.update, hva, hle v]
    have hdep : ∀ (φ : (V → Bool) → ℝ),
        (∀ ω ω', (∀ v ∈ insert a S, ω v = ω' v) → φ ω = φ ω') →
        ∀ b : Bool, ∀ ω ω', (∀ v ∈ S, ω v = ω' v) →
          φ (Function.update ω a b) = φ (Function.update ω' a b) := by
      intro φ hφd b ω ω' hEq
      apply hφd; intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvS
      · simp [Function.update]
      · have : v ≠ a := fun h => ha (h ▸ hvS)
        simp [Function.update, this, hEq v hvS]
    have hgT_mono : Monotone gT := hg.comp (hupd_mono true)
    have hgF_mono : Monotone gF := hg.comp (hupd_mono false)
    have hhT_mono : Monotone hT := hh.comp (hupd_mono true)
    have hhF_mono : Monotone hF := hh.comp (hupd_mono false)
    have hihT := ih gT hT hgT_mono hhT_mono (hdep g hgd true) (hdep h hhd true)
    have hihF := ih gF hF hgF_mono hhF_mono (hdep g hgd false) (hdep h hhd false)
    have hFT_le : ∀ ω, gF ω ≤ gT ω := fun ω => hg (by
      intro v; by_cases hva : v = a
      · subst hva; simp [Function.update]
      · simp [Function.update, hva])
    have hhFT_le : ∀ ω, hF ω ≤ hT ω := fun ω => hh (by
      intro v; by_cases hva : v = a
      · subst hva; simp [Function.update]
      · simp [Function.update, hva])
    have hEg : finBoolExp p S gF ≤ finBoolExp p S gT := finBoolExp_mono p S hFT_le
    have hEh : finBoolExp p S hF ≤ finBoolExp p S hT := finBoolExp_mono p S hhFT_le
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have hp1 : 0 ≤ 1 - (p : ℝ) := by linarith [p.2.2]
    have hmul_dep : ∀ ω ω', (∀ v ∈ insert a S, ω v = ω' v) → g ω * h ω = g ω' * h ω' := by
      intro ω ω' hEq; rw [hgd ω ω' hEq, hhd ω ω' hEq]
    rw [finBoolExp_insert p ha g hgd, finBoolExp_insert p ha h hhd,
      finBoolExp_insert p ha (fun ω => g ω * h ω) hmul_dep]
    change ((p : ℝ) * finBoolExp p S gT + (1 - (p : ℝ)) * finBoolExp p S gF) *
        ((p : ℝ) * finBoolExp p S hT + (1 - (p : ℝ)) * finBoolExp p S hF) ≤
      (p : ℝ) * finBoolExp p S (fun ω => gT ω * hT ω) +
      (1 - (p : ℝ)) * finBoolExp p S (fun ω => gF ω * hF ω)
    have hcov : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) *
        (finBoolExp p S gT - finBoolExp p S gF) *
        (finBoolExp p S hT - finBoolExp p S hF) := by
      have h1 : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) := mul_nonneg hp0 hp1
      have h2 : 0 ≤ finBoolExp p S gT - finBoolExp p S gF := sub_nonneg.mpr hEg
      have h3 : 0 ≤ finBoolExp p S hT - finBoolExp p S hF := sub_nonneg.mpr hEh
      exact mul_nonneg (mul_nonneg h1 h2) h3
    nlinarith

/-- Antitone version of finite Harris–FKG: two antitone functions are positively correlated. -/
theorem finBoolExp_harris_antitone (p : unitInterval) (S : Finset V) (g h : (V → Bool) → ℝ)
    (hg : Antitone g) (hh : Antitone h)
    (hgd : ∀ ω ω', (∀ v ∈ S, ω v = ω' v) → g ω = g ω')
    (hhd : ∀ ω ω', (∀ v ∈ S, ω v = ω' v) → h ω = h ω') :
    finBoolExp p S g * finBoolExp p S h ≤ finBoolExp p S (fun ω => g ω * h ω) := by
  have h1 := finBoolExp_harris p S (fun ω => -g ω) (fun ω => -h ω)
    (fun _ _ hle => neg_le_neg (hg hle))
    (fun _ _ hle => neg_le_neg (hh hle))
    (fun ω ω' hEq => by simp [hgd ω ω' hEq])
    (fun ω ω' hEq => by simp [hhd ω ω' hEq])
  have hneg : ∀ (φ : (V → Bool) → ℝ), finBoolExp p S (fun ω => -φ ω) = -finBoolExp p S φ := by
    intro φ
    have := finBoolExp_mul_const p S (-1) φ
    simpa using this
  have hprod : (fun ω => -g ω * -h ω) = fun ω => g ω * h ω := by funext ω; ring
  rw [hneg g, hneg h, hprod] at h1
  linarith

/-- **Locally Monotone FKG Inequality (Nolin 2008, Lemma 12)** on finite-support Boolean
configurations: for pairwise disjoint `S, P, M : Finset V`, nonnegative functions `fP, gP`
monotone on `P` (`fP` depending on `S ∪ P`, `gP` on `P`) and nonnegative functions `fM, gM`
antitone on `M` (`fM` depending on `S ∪ M`, `gM` on `M`),
`E[fP * fM] * E[gP] * E[gM] ≤ E[fP * fM * gP * gM]`. -/
theorem finBoolExp_locally_monotone_fkg (p : unitInterval) {S P M : Finset V}
    (hSP : Disjoint S P) (hSM : Disjoint S M) (hPM : Disjoint P M)
    (fP fM gP gM : (V → Bool) → ℝ)
    (hfP0 : ∀ ω, 0 ≤ fP ω) (hfM0 : ∀ ω, 0 ≤ fM ω)
    (hgP0 : ∀ ω, 0 ≤ gP ω) (hgM0 : ∀ ω, 0 ≤ gM ω)
    (hfP_mono : Monotone fP) (hgP_mono : Monotone gP)
    (hfM_anti : Antitone fM) (hgM_anti : Antitone gM)
    (hfP_dep : ∀ ω ω', (∀ v ∈ S ∪ P, ω v = ω' v) → fP ω = fP ω')
    (hfM_dep : ∀ ω ω', (∀ v ∈ S ∪ M, ω v = ω' v) → fM ω = fM ω')
    (hgP_dep : ∀ ω ω', (∀ v ∈ P, ω v = ω' v) → gP ω = gP ω')
    (hgM_dep : ∀ ω ω', (∀ v ∈ M, ω v = ω' v) → gM ω = gM ω') :
    finBoolExp p (S ∪ P ∪ M) (fun ω => fP ω * fM ω) *
        (finBoolExp p P gP * finBoolExp p M gM) ≤
      finBoolExp p (S ∪ P ∪ M) (fun ω => fP ω * fM ω * gP ω * gM ω) := by
  -- Induct on `S`: when `S = ∅`, `fP * gP` depends on `P` and `fM * gM` depends on `M` (disjoint),
  -- so both sides factor cleanly and reduce to Harris-FKG on `P` and `M` separately.
  induction S using Finset.induction_on generalizing fP fM with
  | empty =>
    simp only [Finset.empty_union] at hfP_dep hfM_dep ⊢
    have hL := finBoolExp_mul_of_disjoint p hPM fP fM hfP_dep hfM_dep
    have hR : finBoolExp p (P ∪ M) (fun ω => fP ω * fM ω * gP ω * gM ω) =
        finBoolExp p P (fun ω => fP ω * gP ω) * finBoolExp p M (fun ω => fM ω * gM ω) := by
      have heq : (fun ω => fP ω * fM ω * gP ω * gM ω) =
          fun ω => (fP ω * gP ω) * (fM ω * gM ω) := by funext ω; ring
      rw [heq]
      exact finBoolExp_mul_of_disjoint p hPM _ _
        (fun ω ω' h => by rw [hfP_dep ω ω' h, hgP_dep ω ω' h])
        (fun ω ω' h => by rw [hfM_dep ω ω' h, hgM_dep ω ω' h])
    rw [hL, hR]
    have hP := finBoolExp_harris p P fP gP hfP_mono hgP_mono hfP_dep hgP_dep
    have hM := finBoolExp_harris_antitone p M fM gM hfM_anti hgM_anti hfM_dep hgM_dep
    have h0a : 0 ≤ finBoolExp p P fP * finBoolExp p P gP :=
      mul_nonneg (finBoolExp_nonneg p P hfP0) (finBoolExp_nonneg p P hgP0)
    have h0b : 0 ≤ finBoolExp p M fM * finBoolExp p M gM :=
      mul_nonneg (finBoolExp_nonneg p M hfM0) (finBoolExp_nonneg p M hgM0)
    have h0c : 0 ≤ finBoolExp p P (fun ω => fP ω * gP ω) :=
      finBoolExp_nonneg p P (fun ω => mul_nonneg (hfP0 ω) (hgP0 ω))
    have hmul := mul_le_mul hP hM h0b h0c
    linarith
  | @insert a S ha ih =>
    have haP : a ∉ P := Finset.disjoint_left.mp hSP (Finset.mem_insert_self a S)
    have haM : a ∉ M := Finset.disjoint_left.mp hSM (Finset.mem_insert_self a S)
    have hSP' : Disjoint S P := Finset.disjoint_of_subset_left (Finset.subset_insert a S) hSP
    have hSM' : Disjoint S M := Finset.disjoint_of_subset_left (Finset.subset_insert a S) hSM
    have haU : a ∉ S ∪ P ∪ M := by simp [ha, haP, haM]
    have hUeq : insert a S ∪ P ∪ M = insert a (S ∪ P ∪ M) := by
      ext v; simp
    rw [hUeq]
    have hdepL : ∀ ω ω', (∀ v ∈ insert a (S ∪ P ∪ M), ω v = ω' v) →
        fP ω * fM ω = fP ω' * fM ω' := by
      intro ω ω' hEq
      rw [hfP_dep ω ω' (fun v hv => hEq v (by
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · rcases Finset.mem_insert.mp hv1 with rfl | hvS
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hvS))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hv2)))),
        hfM_dep ω ω' (fun v hv => hEq v (by
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · rcases Finset.mem_insert.mp hv1 with rfl | hvS
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hvS))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hv2)))]
    have hdepR : ∀ ω ω', (∀ v ∈ insert a (S ∪ P ∪ M), ω v = ω' v) →
        fP ω * fM ω * gP ω * gM ω = fP ω' * fM ω' * gP ω' * gM ω' := by
      intro ω ω' hEq
      have h1 := hdepL ω ω' hEq
      have h2 := hgP_dep ω ω' (fun v hv =>
        hEq v (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hv))))
      have h3 := hgM_dep ω ω' (fun v hv =>
        hEq v (Finset.mem_insert_of_mem (Finset.mem_union_right _ hv)))
      rw [h1, h2, h3]
    rw [finBoolExp_insert p haU _ hdepL, finBoolExp_insert p haU _ hdepR]
    have hgP_upd : ∀ b ω, gP (Function.update ω a b) = gP ω := fun b ω =>
      hgP_dep _ _ fun v hv => by simp [Function.update, show v ≠ a from fun h => haP (h ▸ hv)]
    have hgM_upd : ∀ b ω, gM (Function.update ω a b) = gM ω := fun b ω =>
      hgM_dep _ _ fun v hv => by simp [Function.update, show v ≠ a from fun h => haM (h ▸ hv)]
    have hupd_mono : ∀ b : Bool, Monotone (fun ω : V → Bool => Function.update ω a b) := by
      intro b ω₁ ω₂ hle v
      by_cases hva : v = a
      · subst hva; simp [Function.update]
      · simp [Function.update, hva, hle v]
    have hslice : ∀ b : Bool,
        finBoolExp p (S ∪ P ∪ M) (fun ω => fP (Function.update ω a b) * fM (Function.update ω a b)) *
          (finBoolExp p P gP * finBoolExp p M gM) ≤
        finBoolExp p (S ∪ P ∪ M)
          (fun ω => fP (Function.update ω a b) * fM (Function.update ω a b) * gP ω * gM ω) := by
      intro b
      exact ih hSP' hSM' _ _ (fun ω => hfP0 _) (fun ω => hfM0 _)
        (hfP_mono.comp (hupd_mono b)) (hfM_anti.comp_monotone (hupd_mono b))
        (fun ω ω' hEq => hfP_dep _ _ fun v hv => by
          rcases Finset.mem_union.mp hv with hv1 | hv2
          · rcases Finset.mem_insert.mp hv1 with rfl | hvS
            · simp [Function.update]
            · simp [Function.update, show v ≠ a from fun h => ha (h ▸ hvS),
                hEq v (Finset.mem_union_left _ hvS)]
          · simp [Function.update, show v ≠ a from fun h => haP (h ▸ hv2),
              hEq v (Finset.mem_union_right _ hv2)])
        (fun ω ω' hEq => hfM_dep _ _ fun v hv => by
          rcases Finset.mem_union.mp hv with hv1 | hv2
          · rcases Finset.mem_insert.mp hv1 with rfl | hvS
            · simp [Function.update]
            · simp [Function.update, show v ≠ a from fun h => ha (h ▸ hvS),
                hEq v (Finset.mem_union_left _ hvS)]
          · simp [Function.update, show v ≠ a from fun h => haM (h ▸ hv2),
              hEq v (Finset.mem_union_right _ hv2)])
    have hT := hslice true
    have hF := hslice false
    simp only [hgP_upd, hgM_upd]
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have hp1 : 0 ≤ 1 - (p : ℝ) := by linarith [p.2.2]
    nlinarith

end FiniteBoolProb

/-! ### Bridge to `Measure.infinitePi` on `PeriodicTriangulation` -/

section MeasureBridge

variable {V : Type*} [DecidableEq V]

lemma bernoulliMeasure_singleton_bool (p : unitInterval) (b : Bool) :
    bernoulliMeasure true false p {b} = ENNReal.ofReal (bitWeight p b) := by
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : 0 ≤ 1 - (p : ℝ) := by linarith [p.2.2]
  cases b
  · rw [bernoulliMeasure_def]
    simp [bitWeight, ENNReal.ofReal_eq_coe_nnreal hp1]
    rfl
  · rw [bernoulliMeasure_def]
    simp [bitWeight, ENNReal.ofReal_eq_coe_nnreal hp0]
    rfl

/-- For any event `A : Set (V → Bool)` depending only on a finite set `S : Finset V`,
`(Measure.infinitePi (fun _ => bernoulliMeasure true false p)).real A = finBoolProb p S (· ∈ A)`. -/
theorem infinitePi_bernoulli_real_eq_finBoolProb (p : unitInterval) (S : Finset V)
    (A : Set (V → Bool)) (hA : DependsOnFinset A S) :
    (Measure.infinitePi (fun (_ : V) => bernoulliMeasure true false p)).real A =
      finBoolProb p S (· ∈ A) := by
  classical
  let μ : Measure Bool := bernoulliMeasure true false p
  let A_fin : Set (S → Bool) := {f | extendFalse S f ∈ A}
  have hpre : A = S.restrict ⁻¹' A_fin := by
    ext ω
    simp only [Set.mem_preimage, A_fin, Set.mem_ofPred_eq]
    apply hA
    intro v hv
    simp [extendFalse, hv, Finset.restrict]
  have hmeas_fin : MeasurableSet A_fin := MeasurableSet.of_discrete
  have hmap : Measure.map S.restrict (Measure.infinitePi (fun (_ : V) => μ)) =
      Measure.pi (fun (_ : S) => μ) :=
    Measure.infinitePi_map_restrict (μ := fun _ : V => μ)
  have hmeas_eq : (Measure.infinitePi (fun (_ : V) => μ)) A =
      (Measure.pi (fun (_ : S) => μ)) A_fin := by
    rw [hpre, ← Measure.map_apply (Finset.measurable_restrict S) hmeas_fin, hmap]
  rw [Measure.real, hmeas_eq]
  have hsum_meas : (Measure.pi (fun (_ : S) => μ)) A_fin =
      ∑ f : S → Bool, if f ∈ A_fin then (Measure.pi (fun (_ : S) => μ)) {f} else 0 := by
    have hA_eq : A_fin = ⋃ f ∈ (Finset.univ.filter (· ∈ A_fin)), ({f} : Set (S → Bool)) := by
      ext f; simp
    calc (Measure.pi (fun (_ : S) => μ)) A_fin
        = (Measure.pi (fun (_ : S) => μ))
            (⋃ f ∈ (Finset.univ.filter (· ∈ A_fin)), ({f} : Set (S → Bool))) := by rw [← hA_eq]
      _ = ∑ f ∈ Finset.univ.filter (· ∈ A_fin), (Measure.pi (fun (_ : S) => μ)) {f} := by
          rw [measure_biUnion_finset]
          · intro x _ y _ hxy; exact Set.disjoint_singleton.mpr hxy
          · intro f _; exact MeasurableSet.singleton f
      _ = ∑ f : S → Bool, if f ∈ A_fin then (Measure.pi (fun (_ : S) => μ)) {f} else 0 := by
          rw [Finset.sum_filter]
  rw [hsum_meas]
  have hsing : ∀ f : S → Bool,
      (Measure.pi (fun (_ : S) => μ)) {f} =
        ENNReal.ofReal (∏ v : S, bitWeight p (f v)) := by
    intro f
    have hset : ({f} : Set (S → Bool)) = Set.univ.pi (fun v => ({f v} : Set Bool)) := by
      ext g
      constructor
      · intro h v _; exact congrFun h v
      · intro h; ext v; exact h v trivial
    rw [hset, Measure.pi_pi]
    dsimp only [μ]
    simp_rw [bernoulliMeasure_singleton_bool]
    rw [ENNReal.ofReal_prod_of_nonneg (fun v _ => bitWeight_nonneg p (f v))]
  simp_rw [hsing]
  rw [ENNReal.toReal_sum (fun f _ => by
    split_ifs
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.zero_ne_top)]
  unfold finBoolProb finBoolExp
  refine Finset.sum_congr rfl fun f _ => ?_
  dsimp only [A_fin, Set.mem_ofPred_eq]
  by_cases hf : extendFalse S f ∈ A
  · simp [hf]
    exact prod_bitWeight_nonneg p S f
  · simp [hf]

/-- Helper: `finBoolProb` equals `finBoolExp` of the `Classical.dec` indicator. -/
lemma finBoolProb_eq_finBoolExp (p : unitInterval) (S : Finset V) (A : Set (V → Bool))
    [DecidablePred (· ∈ A)] :
    finBoolProb p S (· ∈ A) = finBoolExp p S (fun ω => if ω ∈ A then (1 : ℝ) else 0) := by
  unfold finBoolProb finBoolExp
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases h : extendFalse S f ∈ A <;> simp [h]

/-- **Independence of disjoint-support events** under `percMeasure T p`. -/
theorem percMeasure_inter_eq_mul_of_disjoint (T : PeriodicTriangulation) (p : unitInterval)
    {A B : Set (T.V → Bool)} {S₁ S₂ : Finset T.V}
    (hdisj : Disjoint S₁ S₂) (hA : DependsOnFinset A S₁) (hB : DependsOnFinset B S₂) :
    (T.percMeasure p).real (A ∩ B) =
      (T.percMeasure p).real A * (T.percMeasure p).real B := by
  classical
  have hAB : DependsOnFinset (A ∩ B) (S₁ ∪ S₂) := by
    intro ω ω' hEq
    exact and_congr
      (hA ω ω' fun v hv => hEq v (Finset.mem_union_left S₂ hv))
      (hB ω ω' fun v hv => hEq v (Finset.mem_union_right S₁ hv))
  rw [PeriodicTriangulation.percMeasure,
    infinitePi_bernoulli_real_eq_finBoolProb p (S₁ ∪ S₂) (A ∩ B) hAB,
    infinitePi_bernoulli_real_eq_finBoolProb p S₁ A hA,
    infinitePi_bernoulli_real_eq_finBoolProb p S₂ B hB,
    finBoolProb_eq_finBoolExp, finBoolProb_eq_finBoolExp, finBoolProb_eq_finBoolExp]
  have hmul : (fun ω : T.V → Bool => if ω ∈ A ∩ B then (1 : ℝ) else 0) =
      fun ω => (if ω ∈ A then (1 : ℝ) else 0) * (if ω ∈ B then (1 : ℝ) else 0) := by
    funext ω; by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [h1, h2]
  rw [hmul]
  exact finBoolExp_mul_of_disjoint p hdisj _ _
    (fun ω ω' h => by simp [hA ω ω' h])
    (fun ω ω' h => by simp [hB ω ω' h])

/-- **Harris–FKG inequality** for finite-support increasing events under `percMeasure T p`. -/
theorem harris_fkg_upper (T : PeriodicTriangulation) (p : unitInterval)
    {A B : Set (T.V → Bool)} {S : Finset T.V}
    (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hAS : DependsOnFinset A S) (hBS : DependsOnFinset B S) :
    (T.percMeasure p).real A * (T.percMeasure p).real B ≤
      (T.percMeasure p).real (A ∩ B) := by
  classical
  have hAB : DependsOnFinset (A ∩ B) S :=
    fun ω ω' h => and_congr (hAS ω ω' h) (hBS ω ω' h)
  rw [PeriodicTriangulation.percMeasure,
    infinitePi_bernoulli_real_eq_finBoolProb p S A hAS,
    infinitePi_bernoulli_real_eq_finBoolProb p S B hBS,
    infinitePi_bernoulli_real_eq_finBoolProb p S (A ∩ B) hAB,
    finBoolProb_eq_finBoolExp, finBoolProb_eq_finBoolExp, finBoolProb_eq_finBoolExp]
  have hmul : (fun ω : T.V → Bool => if ω ∈ A ∩ B then (1 : ℝ) else 0) =
      fun ω => (if ω ∈ A then (1 : ℝ) else 0) * (if ω ∈ B then (1 : ℝ) else 0) := by
    funext ω; by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [h1, h2]
  rw [hmul]
  exact finBoolExp_harris p S _ _
    (fun ω₁ ω₂ hle => by
      by_cases h1 : ω₁ ∈ A
      · simp [h1, hA hle h1]
      · simp [h1]; split_ifs <;> norm_num)
    (fun ω₁ ω₂ hle => by
      by_cases h1 : ω₁ ∈ B
      · simp [h1, hB hle h1]
      · simp [h1]; split_ifs <;> norm_num)
    (fun ω ω' h => by simp [hAS ω ω' h])
    (fun ω ω' h => by simp [hBS ω ω' h])

/-- **Harris–FKG inequality** for finite-support decreasing events under `percMeasure T p`. -/
theorem harris_fkg_lower (T : PeriodicTriangulation) (p : unitInterval)
    {A B : Set (T.V → Bool)} {S : Finset T.V}
    (hA : IsLowerSet A) (hB : IsLowerSet B)
    (hAS : DependsOnFinset A S) (hBS : DependsOnFinset B S) :
    (T.percMeasure p).real A * (T.percMeasure p).real B ≤
      (T.percMeasure p).real (A ∩ B) := by
  classical
  have hAB : DependsOnFinset (A ∩ B) S :=
    fun ω ω' h => and_congr (hAS ω ω' h) (hBS ω ω' h)
  rw [PeriodicTriangulation.percMeasure,
    infinitePi_bernoulli_real_eq_finBoolProb p S A hAS,
    infinitePi_bernoulli_real_eq_finBoolProb p S B hBS,
    infinitePi_bernoulli_real_eq_finBoolProb p S (A ∩ B) hAB,
    finBoolProb_eq_finBoolExp, finBoolProb_eq_finBoolExp, finBoolProb_eq_finBoolExp]
  have hmul : (fun ω : T.V → Bool => if ω ∈ A ∩ B then (1 : ℝ) else 0) =
      fun ω => (if ω ∈ A then (1 : ℝ) else 0) * (if ω ∈ B then (1 : ℝ) else 0) := by
    funext ω; by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [h1, h2]
  rw [hmul]
  exact finBoolExp_harris_antitone p S _ _
    (fun ω₁ ω₂ hle => by
      by_cases h2 : ω₂ ∈ A
      · simp [h2, hA hle h2]
      · simp [h2]; split_ifs <;> norm_num)
    (fun ω₁ ω₂ hle => by
      by_cases h2 : ω₂ ∈ B
      · simp [h2, hB hle h2]
      · simp [h2]; split_ifs <;> norm_num)
    (fun ω ω' h => by simp [hAS ω ω' h])
    (fun ω ω' h => by simp [hBS ω ω' h])

/-- **Iterated Harris–FKG inequality** for a finite family of increasing events. -/
theorem harris_fkg_finset (T : PeriodicTriangulation) (p : unitInterval) {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (E : ι → Set (T.V → Bool)) (S : Finset T.V)
    (hup : ∀ i ∈ I, IsUpperSet (E i))
    (hdep : ∀ i ∈ I, DependsOnFinset (E i) S) :
    ∏ i ∈ I, (T.percMeasure p).real (E i) ≤
      (T.percMeasure p).real (⋂ i ∈ I, E i) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
    rw [PeriodicTriangulation.percMeasure]
    have : IsProbabilityMeasure (Measure.infinitePi (fun (_ : T.V) => bernoulliMeasure true false p)) :=
      inferInstance
    simp [Measure.real]
  | @insert a I ha ih =>
    rw [Finset.prod_insert ha]
    have hInter : (⋂ i ∈ insert a I, E i) = E a ∩ (⋂ i ∈ I, E i) := by
      ext ω; simp
    rw [hInter]
    have h1 := ih (fun i hi => hup i (Finset.mem_insert_of_mem hi))
      (fun i hi => hdep i (Finset.mem_insert_of_mem hi))
    have hI_up : IsUpperSet (⋂ i ∈ I, E i) := by
      intro ω₁ ω₂ hle hmem
      simp only [Set.mem_iInter] at hmem ⊢
      intro i hi
      exact hup i (Finset.mem_insert_of_mem hi) hle (hmem i hi)
    have hI_dep : DependsOnFinset (⋂ i ∈ I, E i) S := by
      intro ω ω' hEq
      simp only [Set.mem_iInter]
      exact forall₂_congr fun i hi => hdep i (Finset.mem_insert_of_mem hi) ω ω' hEq
    have h2 := harris_fkg_upper T p (hup a (Finset.mem_insert_self a I)) hI_up
      (hdep a (Finset.mem_insert_self a I)) hI_dep
    have hnonneg : 0 ≤ (T.percMeasure p).real (E a) := ENNReal.toReal_nonneg
    exact le_trans (mul_le_mul_of_nonneg_left h1 hnonneg) h2

/-- **Locally monotone FKG inequality** (Nolin 2008, Lemma 12) for finite-support events under
`percMeasure T p`. -/
theorem locally_monotone_fkg (T : PeriodicTriangulation) (p : unitInterval)
    {S P M : Finset T.V} (hSP : Disjoint S P) (hSM : Disjoint S M) (hPM : Disjoint P M)
    {Ap Am Bp Bm : Set (T.V → Bool)}
    (hAp : IsUpperSet Ap) (hAm : IsLowerSet Am)
    (hBp : IsUpperSet Bp) (hBm : IsLowerSet Bm)
    (dAp : DependsOnFinset Ap (S ∪ P)) (dAm : DependsOnFinset Am (S ∪ M))
    (dBp : DependsOnFinset Bp P) (dBm : DependsOnFinset Bm M) :
    (T.percMeasure p).real (Ap ∩ Am) *
        ((T.percMeasure p).real Bp * (T.percMeasure p).real Bm) ≤
      (T.percMeasure p).real (Ap ∩ Am ∩ (Bp ∩ Bm)) := by
  classical
  have dL : DependsOnFinset (Ap ∩ Am) (S ∪ P ∪ M) := by
    intro ω ω' hEq
    exact and_congr
      (dAp ω ω' fun v hv => hEq v (Finset.mem_union_left M hv))
      (dAm ω ω' fun v hv => hEq v (by
        rcases Finset.mem_union.mp hv with hvS | hvM
        · exact Finset.mem_union_left M (Finset.mem_union_left P hvS)
        · exact Finset.mem_union_right _ hvM))
  have dR : DependsOnFinset (Ap ∩ Am ∩ (Bp ∩ Bm)) (S ∪ P ∪ M) := by
    intro ω ω' hEq
    exact and_congr (dL ω ω' hEq) (and_congr
      (dBp ω ω' fun v hv => hEq v (Finset.mem_union_left M (Finset.mem_union_right S hv)))
      (dBm ω ω' fun v hv => hEq v (Finset.mem_union_right _ hv)))
  rw [PeriodicTriangulation.percMeasure,
    infinitePi_bernoulli_real_eq_finBoolProb p (S ∪ P ∪ M) (Ap ∩ Am) dL,
    infinitePi_bernoulli_real_eq_finBoolProb p P Bp dBp,
    infinitePi_bernoulli_real_eq_finBoolProb p M Bm dBm,
    infinitePi_bernoulli_real_eq_finBoolProb p (S ∪ P ∪ M) (Ap ∩ Am ∩ (Bp ∩ Bm)) dR,
    finBoolProb_eq_finBoolExp, finBoolProb_eq_finBoolExp,
    finBoolProb_eq_finBoolExp, finBoolProb_eq_finBoolExp]
  have hL : (fun ω : T.V → Bool => if ω ∈ Ap ∩ Am then (1 : ℝ) else 0) =
      fun ω => (if ω ∈ Ap then (1 : ℝ) else 0) * (if ω ∈ Am then (1 : ℝ) else 0) := by
    funext ω; by_cases h1 : ω ∈ Ap <;> by_cases h2 : ω ∈ Am <;> simp [h1, h2]
  have hR : (fun ω : T.V → Bool => if ω ∈ Ap ∩ Am ∩ (Bp ∩ Bm) then (1 : ℝ) else 0) =
      fun ω => (if ω ∈ Ap then (1 : ℝ) else 0) * (if ω ∈ Am then (1 : ℝ) else 0) *
        (if ω ∈ Bp then (1 : ℝ) else 0) * (if ω ∈ Bm then (1 : ℝ) else 0) := by
    funext ω
    by_cases h1 : ω ∈ Ap <;> by_cases h2 : ω ∈ Am <;> by_cases h3 : ω ∈ Bp <;> by_cases h4 : ω ∈ Bm <;>
      simp [h1, h2, h3, h4]
  rw [hL, hR]
  exact finBoolExp_locally_monotone_fkg p hSP hSM hPM _ _ _ _
    (fun ω => by split_ifs <;> norm_num)
    (fun ω => by split_ifs <;> norm_num)
    (fun ω => by split_ifs <;> norm_num)
    (fun ω => by split_ifs <;> norm_num)
    (fun ω₁ ω₂ hle => by by_cases h : ω₁ ∈ Ap; simp [h, hAp hle h]; simp [h]; split_ifs <;> norm_num)
    (fun ω₁ ω₂ hle => by by_cases h : ω₁ ∈ Bp; simp [h, hBp hle h]; simp [h]; split_ifs <;> norm_num)
    (fun ω₁ ω₂ hle => by by_cases h : ω₂ ∈ Am; simp [h, hAm hle h]; simp [h]; split_ifs <;> norm_num)
    (fun ω₁ ω₂ hle => by by_cases h : ω₂ ∈ Bm; simp [h, hBm hle h]; simp [h]; split_ifs <;> norm_num)
    (fun ω ω' h => by simp [dAp ω ω' h])
    (fun ω ω' h => by simp [dAm ω ω' h])
    (fun ω ω' h => by simp [dBp ω ω' h])
    (fun ω ω' h => by simp [dBm ω ω' h])

/-- Global color flip involution `ω ↦ (fun v => !ω v)`. -/
def flipConfig {V : Type*} (ω : V → Bool) : V → Bool := fun v => !ω v

/-- **Color-swap invariance at criticality `p = 1/2`** for any finite-support event `A`. -/
theorem critMeasure_flip_eq (T : PeriodicTriangulation) {A : Set (T.V → Bool)} {S : Finset T.V}
    (hAS : DependsOnFinset A S) :
    (T.critMeasure).real (flipConfig ⁻¹' A) = (T.critMeasure).real A := by
  classical
  have hflipS : DependsOnFinset (flipConfig ⁻¹' A) S := by
    intro ω ω' hEq
    exact hAS (flipConfig ω) (flipConfig ω') fun v hv => by simp [flipConfig, hEq v hv]
  rw [PeriodicTriangulation.critMeasure, PeriodicTriangulation.percMeasure,
    infinitePi_bernoulli_real_eq_finBoolProb PeriodicTriangulation.halfParam S (flipConfig ⁻¹' A) hflipS,
    infinitePi_bernoulli_real_eq_finBoolProb PeriodicTriangulation.halfParam S A hAS]
  unfold finBoolProb finBoolExp
  let e : (S → Bool) ≃ (S → Bool) :=
    { toFun := fun f v => !f v
      invFun := fun f v => !f v
      left_inv := fun f => by ext v; simp
      right_inv := fun f => by ext v; simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hw : (∏ v : S, bitWeight PeriodicTriangulation.halfParam (e f v)) =
      ∏ v : S, bitWeight PeriodicTriangulation.halfParam (f v) := by
    refine Finset.prod_congr rfl fun v _ => ?_
    cases f v <;> simp [e, bitWeight, PeriodicTriangulation.halfParam] <;> norm_num
  have hmem : (extendFalse S (e f) ∈ flipConfig ⁻¹' A) ↔ (extendFalse S f ∈ A) := by
    simp only [Set.mem_preimage]
    apply hAS
    intro v hv
    simp [flipConfig, extendFalse, hv, e]
  dsimp only
  rw [hw]
  by_cases h : extendFalse S f ∈ A <;> simp [hmem, h]

/-- Lattice shift pullback of a configuration by `a ∈ ℤ × ℤ`. -/
def shiftConfig (T : PeriodicTriangulation) (a : ℤ × ℤ) (ω : T.V → Bool) : T.V → Bool :=
  fun v => ω (T.shiftV a v)

lemma PeriodicTriangulation.shiftV_neg_cancel (T : PeriodicTriangulation) (a : ℤ × ℤ) (v : T.V) :
    T.shiftV (-a) (T.shiftV a v) = v := by
  rw [← T.shiftV_add]
  have h0 : -a + a = (0, 0) := by ext <;> simp
  rw [h0, T.shiftV_zero]

lemma PeriodicTriangulation.shiftV_add_neg_cancel (T : PeriodicTriangulation) (a : ℤ × ℤ) (v : T.V) :
    T.shiftV a (T.shiftV (-a) v) = v := by
  rw [← T.shiftV_add]
  have h0 : a + -a = (0, 0) := by ext <;> simp
  rw [h0, T.shiftV_zero]

/-- `T.shiftV a` is bijective on `T.V` (with inverse `T.shiftV (-a)`). -/
lemma PeriodicTriangulation.shiftV_bijective (T : PeriodicTriangulation) (a : ℤ × ℤ) :
    Function.Bijective (T.shiftV a) :=
  ⟨fun u v h => by
      have := congrArg (T.shiftV (-a)) h
      rwa [T.shiftV_neg_cancel, T.shiftV_neg_cancel] at this,
   fun v => ⟨T.shiftV (-a) v, T.shiftV_add_neg_cancel a v⟩⟩

/-- **`Λ`-translation invariance** of `percMeasure T p` for any finite-support event `A`. -/
theorem percMeasure_shift_eq (T : PeriodicTriangulation) (p : unitInterval) (a : ℤ × ℤ)
    {A : Set (T.V → Bool)} {S : Finset T.V} (hAS : DependsOnFinset A S) :
    (T.percMeasure p).real (shiftConfig T a ⁻¹' A) = (T.percMeasure p).real A := by
  classical
  let S' : Finset T.V := S.image (T.shiftV a)
  have hS' : DependsOnFinset (shiftConfig T a ⁻¹' A) S' := by
    intro ω ω' hEq
    exact hAS (shiftConfig T a ω) (shiftConfig T a ω') fun v hv =>
      hEq (T.shiftV a v) (Finset.mem_image_of_mem _ hv)
  rw [PeriodicTriangulation.percMeasure,
    infinitePi_bernoulli_real_eq_finBoolProb p S' (shiftConfig T a ⁻¹' A) hS',
    infinitePi_bernoulli_real_eq_finBoolProb p S A hAS]
  unfold finBoolProb finBoolExp
  let e : (S' → Bool) ≃ (S → Bool) :=
    { toFun := fun f v => f ⟨T.shiftV a v.1, Finset.mem_image_of_mem _ v.2⟩
      invFun := fun f v => f ⟨T.shiftV (-a) v.1, by
        rcases Finset.mem_image.mp v.2 with ⟨w, hw, hwv⟩
        have : T.shiftV (-a) v.1 = w := by rw [← hwv, T.shiftV_neg_cancel]
        simpa [this] using hw⟩
      left_inv := fun f => by
        ext ⟨v, hv⟩
        rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
        change f ⟨T.shiftV a (T.shiftV (-a) (T.shiftV a w)), _⟩ = f ⟨T.shiftV a w, _⟩
        congr 1
        exact Subtype.ext (T.shiftV_add_neg_cancel a (T.shiftV a w))
      right_inv := fun f => by
        ext ⟨w, hw⟩
        change f ⟨T.shiftV (-a) (T.shiftV a w), _⟩ = f ⟨w, hw⟩
        congr 1
        exact Subtype.ext (T.shiftV_neg_cancel a w) }
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hw : (∏ v : S', bitWeight p (e.symm f v)) = ∏ v : S, bitWeight p (f v) := by
    let eS : S ≃ S' :=
      { toFun := fun v => ⟨T.shiftV a v.1, Finset.mem_image_of_mem _ v.2⟩
        invFun := fun v => ⟨T.shiftV (-a) v.1, by
          rcases Finset.mem_image.mp v.2 with ⟨w, hw, hwv⟩
          have : T.shiftV (-a) v.1 = w := by rw [← hwv, T.shiftV_neg_cancel]
          simpa [this] using hw⟩
        left_inv := fun ⟨w, hw⟩ => Subtype.ext (T.shiftV_neg_cancel a w)
        right_inv := fun ⟨v, hv⟩ => Subtype.ext (T.shiftV_add_neg_cancel a v) }
    rw [← Fintype.prod_equiv eS (fun v => bitWeight p (f v)) (fun v => bitWeight p (e.symm f v))]
    intro ⟨w, hw⟩
    simp only [eS, e, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    congr 2
    exact Subtype.ext (T.shiftV_neg_cancel a w).symm
  have hmem : (extendFalse S' (e.symm f) ∈ shiftConfig T a ⁻¹' A) ↔ (extendFalse S f ∈ A) := by
    simp only [Set.mem_preimage]
    apply hAS
    intro w hw
    have hmem' : T.shiftV a w ∈ S' := Finset.mem_image_of_mem _ hw
    simp only [shiftConfig, extendFalse, hmem', hw, dite_true, e, Equiv.coe_fn_symm_mk]
    congr 1
    exact Subtype.ext (T.shiftV_neg_cancel a w)
  dsimp only
  rw [hw]
  by_cases h : extendFalse S f ∈ A <;> simp [hmem, h]

end MeasureBridge

end PercolationRSW
