-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairColorRestrict

@[expose] public section

/-!
# All polychromatic words for fixed windows

Normalize the first two colors to opposite values by permutation. Partition
by the sites S exposed by this pair. The remaining paths use only sites
outside S. For a separate calculation retain one of the two windows,
restrict its path to S, and use its independent color to change any one of
the remaining colors by a transposition. Its probability dominates that
of the original pair record, so a zero factor causes no difficulty.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.PairColor

open MeasureTheory ArmSweep.Envelope ArmSweep.Envelope.Subdivision
open scoped Classical

variable {V : Type} {j : ℕ} {T : PeriodicTriangulation}
  {R : Rectangle V} {B : Banks (board R)}
  {D : Fin (j+2) → Rectangle V} {w u : Fin (j+2) → Bool}

abbrev second (j : ℕ) : Fin (j+2) := (0 : Fin (j+1)).succ

abbrev firstTwo (j : ℕ) := pick (0 : Fin (j+2)) (second j)

abbrev dropTwo {α : Type} (f : Fin (j+2) → α) : Fin j → α :=
  (f ∘ Fin.succ) ∘ Fin.succ

variable [Fintype V] (e : V ↪ T.V)

/-- The nearest pair alone, with its visible set prescribed. -/
def exposed (e : V ↪ T.V) (D : Fin (j+2) → Rectangle V) {R : Rectangle V}
    (B : Banks (board R)) (c : Bool → Bool) (S : Finset V) :=
  {ω : T.V → Bool | ∃ p, Nearest (D ∘ firstTwo j) B (ω ∘ e) c p ∧ seen B p = S}

theorem exposed_dep (H : Adjacent D 0 (second j) B)
    {c : Bool → Bool} (hc : Function.Injective c) (S : Finset V) :
    DependsOnFinset (exposed e D B c S) (S.map e) := by
  intro ω σ he
  have h : ∀ v ∈ S, (ω ∘ e) v = (σ ∘ e) v :=
    fun v hv => he _ (Finset.mem_map.mpr ⟨v,hv,rfl⟩)
  constructor
  · rintro ⟨p,hp,eq⟩
    exact ⟨p,hp.stable H.cuts hc (fun v hv => (h v (eq ▸ hv)).symm),eq⟩
  · rintro ⟨p,hp,eq⟩
    exact ⟨p,hp.stable H.cuts hc (fun v hv => h v (eq ▸ hv)),eq⟩

theorem exposed_subset {c : Bool → Bool} {S : Finset V} :
    exposed e D B c S ⊆ inside e (D (second j)) S (c true) := by
  rintro ω ⟨p,hp,rfl⟩
  exact ⟨p true,hp.pair true,fun _ hv => visible hv⟩

theorem record_eq (H : Adjacent D 0 (second j) B)
    (hw : w 0 ≠ w (second j)) (S : Finset V) :
    {ω : T.V → Bool | ω ∘ e ∈ record D 0 (second j) B w S} =
      exposed e D B (w ∘ firstTwo j) S ∩ outside e (dropTwo D) S (dropTwo w) := by
  ext ω
  constructor
  · rintro ⟨L,hL,hp,rfl⟩
    refine ⟨⟨_,hp,rfl⟩,dropTwo L,⟨fun i => hL.mono i.succ.succ,?_⟩,?_⟩
    · intro i k ne
      exact hL.disjoint (show i.succ.succ ≠ k.succ.succ from fun h =>
        ne (Fin.succ_injective _ (Fin.succ_injective _ h)))
    · intro i
      exact hL.unseen H (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero i.succ)
        (fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h))
  · rintro ⟨⟨p,hp,rfl⟩,L,hL,hout⟩
    have g (k) (i) : (p k).Disjoint (L i) :=
      fun _ hv hv' => hout i _ hv' (visible hv)
    have h₁ := runs_cons (D := D ∘ Fin.succ) (w := w ∘ Fin.succ)
      (hp.pair true) hL (g true)
    have h₀ := runs_cons (D := D) (w := w) (hp.pair false) h₁ (by
      intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact hp.pair.apart (opposite hw) false
      | succ i => simpa using g false i)
    have eq : (Fin.cons (p false) (Fin.cons (p true) L)) ∘ firstTwo j = p := by
      funext k
      cases k <;> simp [firstTwo,pick,second]
    refine ⟨_,h₀,?_,?_⟩
    · rw [show pick (0 : Fin (j+2)) (second j) = firstTwo j from rfl,eq]
      exact hp
    · exact congrArg (seen B) eq

theorem record_prob (H : Adjacent D 0 (second j) B)
    (hw : w 0 ≠ w (second j)) (S : Finset V) :
    T.critMeasure.real {ω : T.V → Bool | ω ∘ e ∈ record D 0 (second j) B w S} =
      T.critMeasure.real (exposed e D B (w ∘ firstTwo j) S) *
        T.critMeasure.real (outside e (dropTwo D) S (dropTwo w)) := by
  rw [record_eq e H hw]
  exact factor e (exposed_dep e H (opposite hw) S)

/-- Both words start with the same opposite pair. Their tails are arbitrary. -/
theorem prob_same_pair (H : Consecutive D) (hw : w 0 ≠ w (second j))
    (hu : u 0 = w 0) (hv : u (second j) = w (second j)) :
    T.critMeasure.real (event e D w) = T.critMeasure.real (event e D u) := by
  obtain ⟨R,B,h⟩ := H 0 (second j) rfl
  have hu' : u 0 ≠ u (second j) := by rwa [hu,hv]
  have eq : u ∘ firstTwo j = w ∘ firstTwo j := by
    funext k
    cases k
    · exact hu
    · exact hv
  rw [prob_sum e h hw,prob_sum e h hu']
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [record_prob e h hw,record_prob e h hu',eq]
  have hwgt := outside_weighted e H.tail S (dropTwo w) (dropTwo u)
  rcases mul_eq_mul_left_iff.mp hwgt with he|hz
  · rw [show T.critMeasure.real (outside e (dropTwo D) S (dropTwo w)) =
        T.critMeasure.real (outside e (dropTwo D) S (dropTwo u)) from he]
  · have inst : IsProbabilityMeasure T.critMeasure := by
      unfold PeriodicTriangulation.critMeasure PeriodicTriangulation.percMeasure
      infer_instance
    have hzero : T.critMeasure.real (exposed e D B (w ∘ firstTwo j) S) = 0 := by
      apply le_antisymm _ measureReal_nonneg
      refine (measureReal_mono (exposed_subset e)).trans_eq ?_
      rw [inside_prob e _ _ _ true]
      exact hz
    rw [hzero,zero_mul,zero_mul]

def Polychromatic {n : ℕ} (v : Fin n → Bool) : Prop := ∃ i k, v i ≠ v k

omit [Fintype V] in
theorem Polychromatic.normalize (hw : Polychromatic w) :
    ∃ π : Equiv.Perm (Fin (j+2)), w (π 0) = false ∧ w (π (second j)) = true := by
  obtain ⟨i,k,ne⟩ := hw
  have h : ∃ a b, w a = false ∧ w b = true := by
    cases hi : w i <;> cases hk : w k
    · exact (ne (hi.trans hk.symm)).elim
    · exact ⟨i,k,hi,hk⟩
    · exact ⟨k,i,hk,hi⟩
    · exact (ne (hi.trans hk.symm)).elim
  obtain ⟨a,b,ha,hb⟩ := h
  let ρ := Equiv.swap 0 a
  have h₀ : w (ρ 0) = false := by simp [ρ,ha]
  have h₁ : w (ρ (ρ.symm b)) = true := by simp [hb]
  have ne : 0 ≠ ρ.symm b := by
    intro eq
    rw [eq,h₁] at h₀
    contradiction
  refine ⟨(Equiv.swap (second j) (ρ.symm b)).trans ρ,?_,?_⟩
  · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm ne]
    exact h₀
  · rw [Equiv.trans_apply,Equiv.swap_apply_left]
    exact h₁

/-- Exact critical equality for all polychromatic words, even when the
numbers of black arms differ. This concerns proper fixed-window paths. -/
theorem prob_polychromatic {n : ℕ} {A : Fin n → Rectangle V} (H : Consecutive A)
    {v z : Fin n → Bool} (hv : Polychromatic v) (hz : Polychromatic z) :
    T.critMeasure.real (event e A v) = T.critMeasure.real (event e A z) := by
  match n with
  | 0 =>
    obtain ⟨i,_⟩ := hv
    exact Fin.elim0 i
  | 1 =>
    obtain ⟨i,k,h⟩ := hv
    exact (h (congrArg v (Subsingleton.elim i k))).elim
  | j+2 =>
    obtain ⟨π,ha,hb⟩ := hv.normalize
    obtain ⟨ρ,hc,hd⟩ := hz.normalize
    rw [prob_perm e H v π,prob_perm e H z ρ]
    exact prob_same_pair e H (by simp only [Function.comp_apply,ha,hb]; decide)
      (hc.trans ha.symm) (hd.trans hb.symm)

end PercolationRSW.PairColor
