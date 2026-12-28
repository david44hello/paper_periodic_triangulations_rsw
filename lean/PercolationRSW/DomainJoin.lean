-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.OneArmWindows
public import PercolationRSW.ArmGluing

@[expose] public section

/-!
# Single-arm gluing inside a domain

The half-plane barrier can have two end sites below the boundary. Splicing
uses a walk between contacts on its interior, hence uses neither of those
sites. All probabilities are for the original site measure.
-/

namespace PercolationRSW.Annular

open MeasureTheory PeriodicTriangulation
open RadialArm (event)

variable {T : PeriodicTriangulation} {H U V : Set ℂ} {x : ℂ} {a b r R s m : ℝ}
  {c : Bool} {ω : T.V → Bool} {word : Fin 1 → Bool}
  {p : unitInterval} {q d K : ℝ}

local notation "P" => Measure.real (PeriodicTriangulation.percMeasure T p)
local notation "A" => unorderedArmEvent T H word x

/-- Splice in H, by painting all sites outside H the opposite color. -/
theorem domain_splice (hr : r + T.dMax < s) (ha : a + T.dMax < s)
    (hb : 2 * s + T.dMax < b) (hR : 2 * s + T.dMax < R)
    (h₁ : ω ∈ A r b) (h₂ : ω ∈ A a R) (hc : ω ∈ transverse T H (word 0) x s) :
    ω ∈ A r R := by
  classical
  obtain ⟨l, nl, _, wl, cl, _, hl, tl⟩ := one_domain.mp h₁
  obtain ⟨k, nk, _, wk, ck, _, hk, tk⟩ := one_domain.mp h₂
  obtain ⟨C, _, wC, cC, iC, hit⟩ := hc
  have hitArm {L : List T.V} {u v : ℝ} (n : 2 ≤ L.length) (hw : IsVertexWalk T.G L)
      (hcol : ∀ z ∈ L, ω z = word 0 ∧ T.pos z ∈ H)
      (hi : ∃ z, (z = L[0] ∨ T.G.Adj z L[0]) ∧ ‖T.pos z - x‖ < u)
      (ho : ∃ z, (z = L[L.length-1] ∨ T.G.Adj z L[L.length-1]) ∧ v ≤ ‖T.pos z - x‖)
      (hu : u + T.dMax < s) (hv : 2 * s + T.dMax < v) : ∃ z ∈ L, z ∈ C := by
    obtain ⟨z, hz, hz'⟩ := hi
    obtain ⟨y, hy, hy'⟩ := ho
    exact hit L n hw (fun w hw => (hcol w hw).2)
      (by linarith [(near_bound hz x).2]) (by linarith [(near_bound hy x).1])
  obtain ⟨y, yl, yC⟩ := hitArm nl wl cl hl tl hr hb
  obtain ⟨z, zk, zC⟩ := hitArm nk wk ck hk tk ha hR
  let τ := fun v => if T.pos v ∈ H then ω v else !(word 0)
  have good {v : T.V} (h : ω v = word 0 ∧ T.pos v ∈ H) : τ v = word 0 :=
    (ite_eq_left h.2).trans h.1
  have left : Link T τ (word 0) l[0] y :=
    link_of_list wl (fun _ hz => good (cl _ hz)) (List.getElem_mem _) yl
  have right : Link T τ (word 0) z k[k.length-1] :=
    link_of_list wk (fun _ hz => good (ck _ hz)) zk (List.getElem_mem _)
  have middle : Link T τ (word 0) y z :=
    link_of_middle wC (fun i hi hj =>
      good ⟨(cC _ (List.getElem_mem _)).1, iC i hi hj⟩) yC zC (good (cl _ yl)) (good (ck _ zk))
  obtain ⟨l', n, hn, hw, hcol, hint, hf, he⟩ :=
    arm_of_link ((left.trans middle).trans right)
      (by linarith [(cC y yC).2.2, norm_nonneg (T.pos y - x)]) hl tk
  refine one_domain.mpr ⟨l', n, hn, hw, ?_, hint, hf, he⟩
  intro v hv
  have h := (hcol v hv).1
  dsimp [τ] at h
  split at h
  · exact ⟨h, by assumption⟩
  · cases h' : word 0 <;> simp [h'] at h

theorem domain_block (hr : T.dMax ≤ r) (hR : 2 * r ≤ R) :
    block x A r R ⊆ A r R := by
  intro ω h
  obtain ⟨a, b, ha, hb, σ, hσ, he⟩ := h hR
  exact (ArmLanding.depends_unordered (by linarith : r + T.dMax ≤ R) ω σ he).mpr
    (unorderedArmEvent_subset ha hb hσ)

theorem domain_join_subset (hr : T.dMax ≤ r) (hm : 64 * T.dMax ≤ m)
    (hrm : r / 2 ≤ m) :
    block x A r (m / 2) ∩ block x A (4 * m) R ∩
      event T H (word 0) x (m / 8) (16 * m) ∩
      transverse T H (word 0) x (m / 6) ∩ transverse T H (word 0) x (6 * m) ⊆ A r R := by
  rintro ω ⟨⟨⟨⟨hi, ho⟩, hmid⟩, hci⟩, hco⟩
  have hd := T.dMax_pos
  obtain ⟨l, hl, _⟩ := hmid
  have mid : ω ∈ A (m / 8) (16 * m) := one_domain.mpr ⟨l, hl⟩
  have hleft : ω ∈ A r (16 * m) := by
    by_cases h : m / 8 ≤ r
    · exact unorderedArmEvent_subset h le_rfl mid
    · have h₁ : ω ∈ A r (m / 2) := domain_block hr (by linarith) hi
      exact domain_splice (by linarith) (by linarith) (by linarith) (by linarith) h₁ mid hci
  by_cases h : R ≤ 16 * m
  · exact unorderedArmEvent_subset le_rfl h hleft
  · have h₂ : ω ∈ A (4 * m) R := domain_block (by linarith) (by linarith) ho
    exact domain_splice (by linarith) (by linarith) (by linarith) (by linarith) hleft h₂ hco

theorem domain_preserves : Preserves (word 0) (A r R) := by
  intro ω σ he h
  obtain ⟨l, hl, hn, hw, hc, hi, hs, ht⟩ := one_domain.mp h
  exact one_domain.mpr ⟨l, hl, hn, hw, fun z hz => ⟨he _ (hc z hz).1, (hc z hz).2⟩, hi, hs, ht⟩

theorem domain_block_bound (p : unitInterval) (hr : T.dMax ≤ r) :
    Bound p (word 0) (block x A r R) ((T.percMeasure p).real (block x A r R)) := by
  refine ⟨?_, ⟨_, dep_block⟩, measureReal_nonneg, le_rfl⟩
  intro ω σ he h hwide
  exact subset_block le_rfl le_rfl (domain_preserves he (domain_block hr hwide h)) hwide

/-- The constants are independent of the center and orientation whenever
the radial and transverse lower bounds are uniform. -/
theorem domain_join (hs : 128 * T.dMax ≤ s) (hq : 0 < q) (hd : 0 < d)
    (hmid : ∀ m : ℝ, s / 2 ≤ m → q ≤ P (event T H (word 0) x (m / 8) (16 * m)))
    (hbar : ∀ a : ℝ, s / 12 ≤ a → d ≤ P (transverse T H (word 0) x a)) :
    Join p x A s (max 1 (q * d ^ 2)⁻¹) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by unfold percMeasure; infer_instance
  intro r R m hr _ hrm _
  have hT := T.dMax_pos
  have hm : 64 * T.dMax ≤ m := by linarith
  have h₁ := domain_block_bound (H := H) (x := x) (word := word) (R := m / 2) p
    (show T.dMax ≤ r by linarith)
  have h₂ := domain_block_bound (H := H) (x := x) (word := word) (R := R) p
    (show T.dMax ≤ 4 * m by linarith)
  have h₃ := radial_bound (by linarith) hq.le (hmid m (by linarith))
  have h₄ := transverse_bound hd.le (hbar (m / 6) (by linarith))
  have h₅ := transverse_bound hd.le (hbar (6 * m) (by linarith))
  have h := ((((h₁.inter h₂).inter h₃).inter h₄).inter h₅).lower
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) measureReal_nonneg)
  rw [le_inv_mul_iff₀ (by positivity : 0 < q * d ^ 2), mul_comm (q * d ^ 2), sq,
    ← mul_assoc q, ← mul_assoc, ← mul_assoc]
  exact h.trans (measureReal_mono (domain_join_subset (by linarith) hm hrm))

theorem Join.window_bound (h : Join p x A s K) (hs : 4 * T.dMax ≤ s)
    (hK : 1 ≤ K) (hr : 2 * s ≤ r) (hR : 2 * r ≤ R)
    (hU : U ⊆ H) (hV : V ⊆ H) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hi : q ≤ P (event T U (word 0) x r (2 * r)))
    (ho : q ≤ P (event T V (word 0) x (R / 2) R))
    (hc : d ≤ P (transverse T H (word 0) x r))
    (he : d ≤ P (transverse T H (word 0) x (R / 2))) :
    ((K ^ 2)⁻¹ * q ^ 2 * d ^ 2) * P (A r R) ≤
      P (event T (windows x r R H U V) (word 0) x r R) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by unfold percMeasure; infer_instance
  have hT := T.dMax_pos
  have hpos : 0 < r := by linarith
  have hmid := (h.extend hs hK hr hR).1.trans
    (measureReal_mono (middle_real_endpoints (by linarith) hR) (measure_ne_top _ _))
  have hk : 0 < K := by linarith
  have h₁ := radial_bound (by linarith) (mul_nonneg (by positivity) measureReal_nonneg) hmid
  have h₂ := radial_bound (by linarith) hq hi
  have h₃ := radial_bound (by linarith) hq ho
  have h₄ := transverse_bound hd hc
  have h₅ := transverse_bound hd he
  have hlow := ((((h₁.inter h₂).inter h₃).inter h₄).inter h₅).lower
  refine le_trans (le_of_eq (by ring)) (hlow.trans (measureReal_mono ?_ (measure_ne_top _ _)))
  rintro ω ⟨⟨⟨⟨hm, hi⟩, ho⟩, hc⟩, he⟩
  exact splice_windows hpos hR hU hV hm hi ho hc he

end PercolationRSW.Annular
