-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.TurningPaths

@[expose] public section

/-! # A uniform crossing cost at each end of the long annulus -/

namespace PercolationRSW.Annular.Turn

open MeasureTheory RadialArm RadialArm.ArcTubes PeriodicTriangulation
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {j : ℕ} {φ a b s R r t η δ ε : ℝ} {x z : ℂ}
  {H : Set ℂ} {I J : Fin j → AngleArc} {U V W : Ends j} {i : Fin j}
  {ω : T.V → Bool} {word : Fin j → Bool} {c : Bool}

def paid (T : PeriodicTriangulation) (φ : ℝ) (H : Set ℂ) (x : ℂ)
    (I J : Fin j → AngleArc) (U V : Ends j) (word : Fin j → Bool) (δ a : ℝ) (i : Fin j) :=
  piece T H x (word i) (U.axis i) (V.axis i) δ a (lane T φ H x I J a i)

def Rates (T : PeriodicTriangulation) (η δ q s : ℝ) : Prop :=
  ∀ {j : ℕ} {φ a : ℝ} {H : Set ℂ} {x : ℂ} {I J : Fin j → AngleArc} {U V : Ends j},
    Pair φ H x η I J U V → s ≤ a → ∀ (word : Fin j → Bool) (i : Fin j),
      Bound halfParam (word i) (paid T φ H x I J U V word δ a i) q

theorem rates (hBR : BollobasRiordanLR T) (hd : 0 < δ)
    (hs : δ ≤ 1/128) (hw : δ ≤ η/128) :
    ∃ q s : ℝ, 0 < q ∧ 1 ≤ s ∧ Rates T η δ q s := by
  have : IsProbabilityMeasure (T.percMeasure halfParam) := by unfold percMeasure; infer_instance
  obtain ⟨r₀,f,_,hf,hbox⟩ := critical_uniform_rsw_of_br T hBR
  obtain ⟨_,r₁,d,_,_,_,hd',_,hc⟩ := thm_thm_2_13_all_scales_rsw T hBR
  let b := δ / 200000
  have hb : 0 < b := by unfold b; positivity
  have hb' : 200000*b ≤ δ := by unfold b; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (2057 * 256 / b)
  have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hsize : 2057 * 256 ≤ b*n := by rw [mul_comm b]; exact ((div_lt_iff₀ hb).mp hn).le
  let C := max 1 (max (r₀/b) (max (T.dMax/δ) ((3*r₁ 7)/δ)))
  have hf' := (hf 4 (by norm_num)).1
  refine ⟨(f 4*f 4)^(n+1) * d * d, C, by positivity, le_max_left _ _, ?_⟩
  intro j φ a H x I J U V g ha w i
  unfold C at ha
  simp only [max_le_iff] at ha
  obtain ⟨ha,ha',hm,hg⟩ := ha
  have hp : 0 < a := by linarith
  have hmesh : T.dMax ≤ δ*a := by rw [mul_comm]; exact (div_le_iff₀ hd).mp hm
  have hsc : r₀ ≤ b*(3*a/2) := by
    have h := (div_le_iff₀ hb).mp ha'
    linarith [mul_pos hb hp]
  have hg' : 3*r₁ 7 ≤ δ*a := by rw [mul_comm δ]; exact (div_le_iff₀ hd).mp hg
  have hroad : Chain (road φ x I J δ a i) x (7*a/8) (8*a) (b*(3*a/2)) n := by
    apply chain_from φ x _ _ (by positivity) (by linarith) (by linarith : δ ≤ 1) hb hb' hn' hsize
    linarith [mul_le_mul_of_nonneg_right (hb'.trans hs) hp.le]
  have hrR : 7*a/8 ≤ 8*a := by linarith
  have hp' := hroad.lower_of_rsw (c := w i) hrR (hbox (4*(b*(3*a/2)))) hsc le_rfl
  have gate_bound (θ t : ℝ) (ht : a ≤ t) :
      Bound halfParam (w i) (gate T x (w i) θ δ t) d := by
    apply circuit_bound hd'.le
    rw [show 8*δ*t = 2*(4*δ*t) by ring]
    exact hc _ _ _ (by linarith [mul_le_mul_of_nonneg_left ht hd.le, mul_pos hd hp])
  have h := ((radial_bound hrR (by positivity) hp').inter
    (gate_bound (U.axis i) a le_rfl)).inter (gate_bound (V.axis i) (6*a) (by linarith))
  exact ⟨piece_mono,⟨_,piece_dep⟩,h.nn,h.lower.trans
    (measureReal_mono (piece_of_events g hp hd hs hw hmesh))⟩

theorem gather {E : Fin j → Event T} {S : Fin j → Finset T.V} {q : ℝ}
    (hq : 0 < q) (hb : ∀ i, Bound halfParam (word i) (E i) q)
    (hd : ∀ i, DependsOnFinset (E i) (S i)) (hs : Pairwise fun i k => Disjoint (S i) (S k)) :
    q^j ≤ T.critMeasure.real (⋂ i, E i) := by
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  have dep (A : Finset (Fin j)) : DependsOnFinset (⋂ i ∈ A, E i) (A.biUnion S) := by
    intro ω σ he
    simp only [Set.mem_iInter]
    exact forall₂_congr fun i hi => hd i ω σ fun v hv =>
      he v (Finset.mem_biUnion.mpr ⟨i,hi,hv⟩)
  suffices h : ∀ A : Finset (Fin j), q^A.card ≤ T.critMeasure.real (⋂ i ∈ A, E i) by
    simpa only [Finset.card_univ,Fintype.card_fin,Finset.mem_univ,Set.iInter_true] using h Finset.univ
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have he : Disjoint (S i) (A.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun k hk => hs (fun h => hi (h ▸ hk))
    have heq : (⋂ k ∈ insert i A, E k) = E i ∩ (⋂ k ∈ A, E k) := by ext; simp
    rw [heq,Finset.card_insert_of_notMem hi,pow_succ',critMeasure,
      percMeasure_inter_eq_mul_of_disjoint T halfParam he (hd i) (dep A)]
    exact mul_le_mul (hb i).lower ih (pow_nonneg hq.le _) measureReal_nonneg

theorem combine {A D : Event T} {p : Fin j → Event T} {S : Fin j → Finset T.V} {q : ℝ}
    (hq : 0 < q) (hb : ∀ i, Bound halfParam (word i) (p i) q)
    (hd : ∀ i, DependsOnFinset (p i) (S i)) (hs : Pairwise fun i k => Disjoint (S i) (S k))
    (ha : ∃ P, DependsOnFinset A P) (he : Stable A S word)
    (hg : A ∩ (⋂ i, p i) ⊆ D) :
    ∃ e : ArmSeparation.Corridors T A D, q^j ≤
      T.critMeasure.real e.black * T.critMeasure.real e.white := by
  have hu (i) (h : word i = true) : IsUpperSet (p i) :=
    Preserves.upper (by rw [← h]; exact (hb i).mono)
  have hl (i) (h : word i = false) : IsLowerSet (p i) :=
    Preserves.lower (by rw [← h]; exact (hb i).mono)
  obtain ⟨e,h⟩ := family_harris halfParam p S hs hd hu hl ha he hg
  refine ⟨e,?_⟩
  rw [critMeasure,h]
  exact gather hq hb hd hs

end

end PercolationRSW.Annular.Turn
