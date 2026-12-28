-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SweepTrace

@[expose] public section

/-!
# Fair colors in the greedy sweep

After any fixed prefix, complement the colors outside the union of the
revealed sets. Every candidate still disjoint from the prefix lies entirely
on one side of this partition. Thus this operation preserves the chosen
indices and complements exactly the remaining tip colors.

The resulting symmetry for fixed indices is `Family.run_prob_eq`. Summing
over disjoint histories gives `Family.overflow_prob_eq` for a prescribed word.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep

open MeasureTheory PeriodicTriangulation
open scoped Classical

variable {V : Type} {T : PeriodicTriangulation} {n m : ℕ}

/-- Leave the observations on S fixed and complement all other sites. -/
def flipOutside (S : Finset V) (ω : V → Bool) : V → Bool :=
  fun v => if v ∈ S then ω v else !ω v

theorem flipOutside_involutive (S : Finset V) : Function.Involutive (flipOutside S) := by
  intro ω
  funext v
  by_cases hv : v ∈ S <;> simp [flipOutside, hv]

/-- On each section with the revealed bits fixed, this is the ordinary
critical color symmetry. The vertex type itself need not be finite. -/
theorem critMeasure_flipOutside (S : Finset T.V) {U : Finset T.V} {A : Set (T.V → Bool)}
    (ha : DependsOnFinset A U) :
    T.critMeasure.real (flipOutside S ⁻¹' A) = T.critMeasure.real A := by
  let P := U \ S
  have hd : Disjoint S P := Finset.sdiff_disjoint.symm
  have h : DependsOnFinset A (S ∪ P) := by
    intro ω σ he
    apply ha
    intro v hv
    by_cases hs : v ∈ S
    · exact he _ (Finset.mem_union_left _ hs)
    · exact he _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hs⟩))
  have hf : DependsOnFinset (flipOutside S ⁻¹' A) (S ∪ P) := by
    intro ω σ he
    exact h _ _ fun v hv => by simp [flipOutside, he v hv]
  rw [critMeasure, ArmSeparation.prob_sections halfParam hd hf,
    ArmSeparation.prob_sections halfParam hd h]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let ξ := extendFalse S σ
  have eq : ArmSeparation.sectionOn P ξ (flipOutside S ⁻¹' A) =
      flipConfig ⁻¹' ArmSeparation.sectionOn P ξ A := by
    ext ω
    simp only [ArmSeparation.sectionOn, Set.mem_ofPred_eq, Set.mem_preimage]
    apply ha
    intro v hv
    by_cases hs : v ∈ S <;> simp [P, flipOutside, flipConfig, hs, hv]
  rw [eq]
  exact congrArg (_ * ·) (critMeasure_flip_eq T (ArmSeparation.sectionOn_dep P ξ A))

/-- Complement the colors from step k onward, keeping the entire index word. -/
def flipSuffix (f : History n m) (k : ℕ) : History n m :=
  fun i => ((f i).1, if i.val < k then (f i).2 else !(f i).2)

theorem flipSuffix_twice (f : History n m) (k : ℕ) :
    flipSuffix (flipSuffix f k) k = f := by
  funext i
  by_cases hi : i.val < k <;> simp [flipSuffix, hi]

/-- Fix the desired colors from left to right by successive suffix flips. -/
theorem flipSuffix_induction {f g : History n m} (same : ∀ i, (f i).1 = (g i).1)
    {P : History n m → Prop} (init : P f)
    (step : ∀ h k, P h → P (flipSuffix h k)) : P g := by
  have reach (k : ℕ) (hk : k ≤ m) :
      ∃ h, P h ∧ (∀ i, (h i).1 = (g i).1) ∧ ∀ i : Fin m, i.val < k → h i = g i := by
    induction k with
    | zero => exact ⟨f, init, same, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨h, hp, hq, he⟩ := ih (Nat.le_of_succ_le hk)
      let a : Fin m := ⟨k, hk⟩
      by_cases hc : (h a).2 = (g a).2
      · refine ⟨h, hp, hq, fun i hi => ?_⟩
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with hi | hi
        · rw [show i = a from Fin.ext hi]
          exact Prod.ext (hq a) hc
        · exact he i hi
      · refine ⟨flipSuffix h k, step h k hp, hq, fun i hi => ?_⟩
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with hi | hi
        · rw [show i = a from Fin.ext hi]
          have neg : ∀ b c : Bool, b ≠ c → (!b) = c := by decide
          exact Prod.ext (hq a) ((ite_eq_right (show ¬a.val < k from lt_irrefl k)).trans
            (neg _ _ hc))
        · simpa [flipSuffix, hi] using he i hi
  obtain ⟨h, hp, _, he⟩ := reach m le_rfl
  exact (show h = g from funext fun i => he i i.isLt) ▸ hp

namespace Family

variable {F : Family V n} {f : History n m} {ω : V → Bool} {k : ℕ}

/-- The sites revealed strictly before step k. -/
def revealedBefore (F : Family V n) (f : History n m) (k : ℕ) : Finset V :=
  (Finset.univ.filter fun i : Fin m => i.val < k).biUnion fun i => F.seen (f i).1

theorem mem_revealedBefore {v : V} :
    v ∈ F.revealedBefore f k ↔ ∃ a : Fin m, a.val < k ∧ v ∈ F.seen (f a).1 := by
  simp [revealedBefore]

/-- A candidate avoiding all paths before i lies wholly inside or wholly outside
the sites revealed before k ≤ i. If it precedes some path of the prefix,
the earlier choice already ruled it out in any run of that prefix. -/
theorem Avoids.visible_or_unseen {i : Fin m} {q : Fin n}
    (ha : F.Avoids (F.used f i) q) (hki : k ≤ i.val) :
    (∀ v ∈ F.path q, v ∈ F.revealedBefore f k) ∨
      (∀ v ∈ F.path q, v ∉ F.revealedBefore f k) := by
  have dis (a : Fin m) (hak : a.val < k) : ∀ v ∈ F.path (f a).1, v ∉ F.path q :=
    fun v hv hq => ha v hq ⟨a, hak.trans_le hki, hv⟩
  by_cases h : ∃ a : Fin m, a.val < k ∧ q < (f a).1
  · obtain ⟨a, hak, hq⟩ := h
    exact Or.inl fun v hv => mem_revealedBefore.mpr
      ⟨a, hak, F.earlier hq (dis a hak) v hv⟩
  right
  intro v hv hs
  obtain ⟨a, hak, hs⟩ := mem_revealedBefore.mp hs
  have lt : (f a).1 < q := by
    refine lt_of_le_of_ne (le_of_not_gt fun hq => h ⟨a, hak, hq⟩) ?_
    intro eq
    exact dis a hak _ (F.onPath _) (by rw [eq]; exact F.onPath _)
  exact F.away lt (dis a hak) v hv hs

theorem Avoids.monochrome_flip_iff {i : Fin m} {q : Fin n}
    (ha : F.Avoids (F.used f i) q) (hki : k ≤ i.val) :
    F.Monochrome (flipOutside (F.revealedBefore f k) ω) q ↔ F.Monochrome ω q := by
  refine forall₂_congr fun v hv => ?_
  rcases ha.visible_or_unseen hki with h | h <;>
    simp [flipOutside, h v hv, h _ (F.onPath q)]

/-- The visible prefix stays fixed by stability. After the cut, all eligible
monochrome tests are invariant, and every selected tip is in the flipped part. -/
theorem Run.flipSuffix (hf : F.Run ω f) (k : ℕ) :
    F.Run (flipOutside (F.revealedBefore f k) ω) (flipSuffix f k) := by
  intro i
  change F.First _ (F.used f i) (f i).1 ∧
    flipOutside (F.revealedBefore f k) ω (F.tip (f i).1) =
      if i.val < k then (f i).2 else !(f i).2
  rcases lt_or_ge i.val k with hi | hi
  · have he (v) (hv : v ∈ F.seen (f i).1) : ω v = flipOutside (F.revealedBefore f k) ω v :=
      (ite_eq_left (mem_revealedBefore.mpr ⟨i, hi, hv⟩)).symm
    rw [ite_eq_left hi, ← he _ (F.visible _ _ (F.onPath _))]
    exact ⟨(hf i).1.stable he, (hf i).2⟩
  · have ha := (hf i).1.2.1
    refine ⟨⟨(ha.monochrome_flip_iff hi).mpr (hf i).1.1, ha,
      fun q hm hq => (hf i).1.2.2 q ((hq.monochrome_flip_iff hi).mp hm) hq⟩, ?_⟩
    have hu : F.tip (f i).1 ∉ F.revealedBefore f k := by
      intro hs
      obtain ⟨a, hak, h⟩ := mem_revealedBefore.mp hs
      exact hf.unseen (show a < i from hak.trans_le hi) _ (F.onPath _) h
    simp [flipOutside, hu, hi.not_gt, (hf i).2]

theorem run_flipSuffix_iff (F : Family V n) (f : History n m) (k : ℕ) (ω : V → Bool) :
    F.Run ω f ↔ F.Run (flipOutside (F.revealedBefore f k) ω) (flipSuffix f k) := by
  refine ⟨fun h => h.flipSuffix k, fun h => ?_⟩
  have hr := h.flipSuffix k
  change F.Run (flipOutside (F.revealedBefore f k) (flipOutside (F.revealedBefore f k) ω))
    (flipSuffix (flipSuffix f k) k) at hr
  rwa [flipOutside_involutive _ _, flipSuffix_twice] at hr

/-- Every assignment of colors to the same selected indices can occur. -/
theorem Run.recolor {g : History n m} (hf : F.Run ω f) (same : ∀ i, (f i).1 = (g i).1) :
    ∃ σ, F.Run σ g := by
  refine flipSuffix_induction same (P := fun h => ∃ σ, F.Run σ h) ⟨ω, hf⟩ ?_
  rintro h k ⟨σ, hs⟩
  exact ⟨_, hs.flipSuffix k⟩

theorem run_dep (F : Family V n) (f : History n m) :
    DependsOnFinset {ω | F.Run ω f} (F.sites f) :=
  fun _ _ he => ⟨fun h => Run.stable h he, fun h => Run.stable h fun v hv => (he v hv).symm⟩

theorem run_prob_flipSuffix (F : Family T.V n) (f : History n m) (k : ℕ) :
    T.critMeasure.real {ω | F.Run ω f} = T.critMeasure.real {ω | F.Run ω (flipSuffix f k)} := by
  have he : {ω | F.Run ω f} =
      flipOutside (F.revealedBefore f k) ⁻¹' {ω | F.Run ω (flipSuffix f k)} := by
    ext ω
    exact F.run_flipSuffix_iff f k ω
  rw [he]
  exact critMeasure_flipOutside _ (F.run_dep _)

/-- Fixed index histories have equal critical probabilities for all color
words. This also holds for an impossible index history. -/
theorem run_prob_eq (F : Family T.V n) {f g : History n m}
    (same : ∀ i, (f i).1 = (g i).1) :
    T.critMeasure.real {ω | F.Run ω f} = T.critMeasure.real {ω | F.Run ω g} := by
  refine flipSuffix_induction same
    (P := fun h => T.critMeasure.real {ω | F.Run ω f} = T.critMeasure.real {ω | F.Run ω h})
    rfl ?_
  exact fun h k hh => hh.trans (F.run_prob_flipSuffix h k)

/-- Existence of a prefix with the specified tip colors in catalogue order.
The sweep may continue beyond that prefix. -/
def prescribed (F : Family V n) (word : Fin m → Bool) : Set (V → Bool) :=
  {ω | ∃ f : History n m, F.Run ω f ∧ ∀ i, (f i).2 = word i}

theorem prescribed_eq_iUnion (F : Family V n) (word : Fin m → Bool) :
    F.prescribed word = ⋃ q : Fin m → Fin n, {ω | F.Run ω (fun i => (q i, word i))} := by
  ext ω
  constructor
  · rintro ⟨f, hf, hc⟩
    refine Set.mem_iUnion.mpr ⟨fun i => (f i).1, ?_⟩
    have he : (fun i => ((f i).1, word i)) = f :=
      funext fun i => Prod.ext rfl (hc i).symm
    simpa only [Set.mem_ofPred_eq, he] using hf
  · intro h
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp h
    exact ⟨_, hq, fun _ => rfl⟩

theorem run_measurable (F : Family T.V n) (f : History n m) :
    MeasurableSet {ω | F.Run ω f} := by
  let S := F.sites f
  have he : {ω | F.Run ω f} = S.restrict ⁻¹' {b : S → Bool | F.Run (extendFalse S b) f} := by
    ext ω
    exact F.run_dep f ω (extendFalse S (S.restrict ω))
      (fun v hv => by simp [extendFalse, Finset.restrict, show v ∈ S from hv])
  rw [he]
  exact (Finset.measurable_restrict S) MeasurableSet.of_discrete

theorem prescribed_measurable (F : Family T.V n) (word : Fin m → Bool) :
    MeasurableSet (F.prescribed word) := by
  rw [prescribed_eq_iUnion]
  exact MeasurableSet.iUnion fun _ => F.run_measurable _

theorem prescribed_pairwise (F : Family V n) (m : ℕ) :
    Pairwise fun u v : Fin m → Bool => Disjoint (F.prescribed u) (F.prescribed v) := by
  intro u v huv
  refine Set.disjoint_left.mpr ?_
  rintro ω ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
  obtain rfl := hf.unique hg
  exact huv (funext fun i => (hu i).symm.trans (hv i))

theorem overflow_eq_iUnion (F : Family V n) (m : ℕ) :
    F.overflow m = ⋃ word : Fin m → Bool, F.prescribed word := by
  ext ω
  constructor
  · rintro ⟨f, hf⟩
    exact Set.mem_iUnion.mpr ⟨fun i => (f i).2, f, hf, fun _ => rfl⟩
  · intro h
    obtain ⟨_, f, hf, _⟩ := Set.mem_iUnion.mp h
    exact ⟨f, hf⟩

local instance : IsProbabilityMeasure T.critMeasure := by
  unfold critMeasure percMeasure
  infer_instance

theorem prescribed_prob_sum (F : Family T.V n) (word : Fin m → Bool) :
    T.critMeasure.real (F.prescribed word) =
      ∑ q : Fin m → Fin n, T.critMeasure.real {ω | F.Run ω (fun i => (q i, word i))} := by
  rw [prescribed_eq_iUnion]
  refine measureReal_iUnion_fintype ?_ (fun _ => F.run_measurable _)
  intro q r hqr
  refine Set.disjoint_left.mpr fun ω hq hr => hqr ?_
  have he := Run.unique hq hr
  exact funext fun i => congrArg Prod.fst (congrFun he i)

theorem prescribed_prob_eq (F : Family T.V n) (u v : Fin m → Bool) :
    T.critMeasure.real (F.prescribed u) = T.critMeasure.real (F.prescribed v) := by
  rw [prescribed_prob_sum, prescribed_prob_sum]
  exact Finset.sum_congr rfl fun _ _ => F.run_prob_eq fun _ => rfl

/-- The probability of reaching length m is exactly 2^m times that of
reaching it with any prescribed word, including when either event is empty. -/
theorem overflow_prob_eq (F : Family T.V n) (word : Fin m → Bool) :
    T.critMeasure.real (F.overflow m) = 2 ^ m * T.critMeasure.real (F.prescribed word) := by
  rw [overflow_eq_iUnion, measureReal_iUnion_fintype (F.prescribed_pairwise m)
    (fun u => F.prescribed_measurable u)]
  calc
    _ = ∑ _ : Fin m → Bool, T.critMeasure.real (F.prescribed word) :=
      Finset.sum_congr rfl fun u _ => F.prescribed_prob_eq u word
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

end Family
end PercolationRSW.ArmSweep
