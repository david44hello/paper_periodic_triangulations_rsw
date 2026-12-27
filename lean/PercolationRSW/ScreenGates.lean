-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.GuardAnnuli
public import PercolationRSW.SweepReroute
public import PercolationRSW.PolygonWinding
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Connected.LocallyPathConnected

@[expose] public section

/-!
# Exposed gates for the outer sweep

A path from an outer ray stopped at its first revealed vertex can have
entered the revealed side directly from outside the buffered graph. We
select the arc in a sector, going round the *left* side first. The only
separation data needed at the tip are local statements about primal edges.

`trial_extensions` combines this construction with the ordered sweep and
backward rerouting. Its planar inputs are the candidate drawing,
placement, `Geometry` and `TurnOrder`. The landing box can be centred at
the actual boundary hit of the final crossing suffix, which is distinct
from the nominal projection. No claim of a unique boundary visit is used.
-/

namespace PercolationRSW.ScreenGates

open PeriodicTriangulation GuardAnnuli Metric
noncomputable section

variable {T : PeriodicTriangulation} {ω : T.V → Bool} {c : Bool}
  {x : ℂ} {a b θ : ℝ}

/-! ## A connected crossing of a sector

Pull back the separator by a continuous family of rays. Signed distance to
the component of the centre gives one Miranda coordinate. The other
distinguishes two closed pieces of the putative disconnected barrier.
-/

private abbrev Square := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

private theorem barrier_overlap {S : Set ℂ} (hc : IsClosed S)
    (hx : x ∉ S)
    (hs : ∀ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) → γ 0 = x →
      b ≤ ‖γ 1 - x‖ → ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S)
    (F : ℝ × ℝ → ℂ) (hf : Continuous F)
    (h₀ : ∀ u ∈ Set.Icc (0 : ℝ) 1, F (u, 0) = x)
    (h₁ : ∀ u ∈ Set.Icc (0 : ℝ) 1, b ≤ ‖F (u, 1) - x‖)
    {A B : Set (ℝ × ℝ)} (ha : IsClosed A) (hb : IsClosed B)
    (hl : ∀ y ∈ Set.Icc (0 : ℝ) 1, (0, y) ∈ A)
    (hr : ∀ y ∈ Set.Icc (0 : ℝ) 1, (1, y) ∈ B)
    (hcov : ∀ p ∈ Square, F p ∈ S → p ∈ A ∪ B) :
    ∃ p ∈ Square, F p ∈ S ∧ p ∈ A ∧ p ∈ B := by
  let D := pathComponentIn Sᶜ x
  have hd : IsOpen D := hc.isOpen_compl.pathComponentIn x
  have hxd : x ∈ D := mem_pathComponentIn_self hx
  have hout (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : F (u, 1) ∈ Dᶜ := by
    rintro ⟨γ, hγ⟩
    obtain ⟨t, ht, hit⟩ := hs γ.extend γ.continuous_extend.continuousOn γ.extend_zero
      (by rw [γ.extend_one]; exact h₁ u hu)
    rw [γ.extend_apply ht] at hit
    exact hγ ⟨t, ht⟩ hit
  have hzero : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨p, hp, h, k⟩ := poincare_miranda_2d
    (fun p => infDist p A - infDist p B)
    (fun p => infDist (F p) D - infDist (F p) Dᶜ)
    ((continuous_infDist_pt _).sub (continuous_infDist_pt _)).continuousOn
    (((continuous_infDist_pt _).comp hf).sub ((continuous_infDist_pt _).comp hf)).continuousOn
    (fun y hy => sub_nonpos.mpr ((infDist_zero_of_mem (hl y hy)).le.trans infDist_nonneg))
    (fun y hy => sub_nonneg.mpr ((infDist_zero_of_mem (hr y hy)).le.trans infDist_nonneg))
    (fun u hu => sub_nonpos.mpr ((infDist_zero_of_mem
      (show F (u, 0) ∈ D by rwa [h₀ u hu])).le.trans infDist_nonneg))
    (fun u hu => sub_nonneg.mpr ((infDist_zero_of_mem (hout u hu)).le.trans infDist_nonneg))
  have he := sub_eq_zero.mp k
  have hn : F p ∉ D := by
    intro hm
    exact (hd.isClosed_compl.mem_iff_infDist_zero ⟨_, hout 0 hzero⟩).mpr
      (he.symm.trans (infDist_zero_of_mem hm)) hm
  have hcl : F p ∈ closure D := (mem_closure_iff_infDist_zero ⟨_, hxd⟩).mpr
    (he.trans (infDist_zero_of_mem hn))
  have hit : F p ∈ S := by
    by_contra hns
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.mp hcl (pathComponentIn Sᶜ (F p))
      (hc.isOpen_compl.pathComponentIn _) (mem_pathComponentIn_self hns)
    exact hn (JoinedIn.trans hz' (JoinedIn.symm hz))
  refine ⟨p, hp, hit, ?_⟩
  rcases hcov p hp hit with hm | hm
  · exact ⟨hm, (hb.mem_iff_infDist_zero ⟨_, hr 0 hzero⟩).mpr
      ((sub_eq_zero.mp h).symm.trans (infDist_zero_of_mem hm))⟩
  · exact ⟨(ha.mem_iff_infDist_zero ⟨_, hl 0 hzero⟩).mpr
      ((sub_eq_zero.mp h).trans (infDist_zero_of_mem hm)), hm⟩

private theorem edge_propagation {ι : Type} [Fintype ι] {u v : ι → T.V}
    (hadj : ∀ i, T.G.Adj (u i) (v i))
    (E : ι → Set ℂ) (he : ∀ i, E i = closedSeg (T.pos (u i)) (T.pos (v i)))
    (hx : x ∉ ⋃ i, E i)
    (hs : ∀ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) → γ 0 = x →
      b ≤ ‖γ 1 - x‖ → ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ ⋃ i, E i)
    (F : ℝ × ℝ → ℂ) (hf : Continuous F)
    (h₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, F (t, 0) = x)
    (h₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, b ≤ ‖F (t, 1) - x‖)
    (P : T.V → Prop)
    (hl : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ i, F (0, y) ∈ E i → P (u i))
    (hstep : ∀ p ∈ Square, ∀ i, F p ∈ E i → (P (u i) ↔ P (v i))) :
    ∃ y ∈ Set.Icc (0 : ℝ) 1, ∃ i, F (1, y) ∈ E i ∧ P (u i) := by
  classical
  have hc (i) : IsClosed (E i) := by rw [he]; exact isClosed_closedSeg _ _
  let piece := fun (Q : T.V → Prop) (t : ℝ) =>
    {p : ℝ × ℝ | p.1 = t} ∪ ⋃ i : {i // Q (u i)}, F ⁻¹' E i.val
  have hp (Q t) : IsClosed (piece Q t) :=
    (isClosed_eq continuous_fst continuous_const).union
      (isClosed_iUnion_of_finite fun i => (hc i.val).preimage hf)
  have cover (p) (_ : p ∈ Square) (h : F p ∈ ⋃ i, E i) :
      p ∈ piece P 0 ∪ piece (fun w => ¬ P w) 1 := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    by_cases h' : P (u i)
    · exact .inl (.inr (Set.mem_iUnion.mpr ⟨⟨i, h'⟩, hi⟩))
    · exact .inr (.inr (Set.mem_iUnion.mpr ⟨⟨i, h'⟩, hi⟩))
  obtain ⟨⟨t, y⟩, hty, hit, hA, hB⟩ := barrier_overlap (isClosed_iUnion_of_finite hc)
    hx hs F hf h₀ h₁ (hp P 0) (hp (fun w => ¬ P w) 1)
    (fun _ _ => .inl rfl) (fun _ _ => .inl rfl) cover
  obtain ⟨i, hi, hi'⟩ : ∃ i, F (t, y) ∈ E i ∧ P (u i) := by
    rcases hA with h | h
    · change t = 0 at h
      subst t
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hit
      exact ⟨i, hi, hl _ hty.2 i hi⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      exact ⟨i.val, hi, i.property⟩
  rcases hB with h | h
  · change t = 1 at h
    subst t
    exact ⟨y, hty.2, i, hi, hi'⟩
  obtain ⟨⟨j, hj'⟩, hj⟩ := Set.mem_iUnion.mp h
  change F (t, y) ∈ E j at hj
  have hi'' := (hstep _ hty i hi).mp hi'
  have hj'' := mt (hstep _ hty j hj).mpr hj'
  have hne {a b : T.V} (ha : P a) (hb : ¬ P b) : a ≠ b := fun e => hb (e ▸ ha)
  rw [he] at hi hj
  exact (Set.disjoint_left.mp
    (T.disjoint_closedSeg_of_disjoint_endpoints (hadj i) (hadj j)
      (hne hi' hj') (hne hi' hj'') (hne hi'' hj') (hne hi'' hj'')) hi hj).elim

/-- Outward normal coordinate. The tangent is positive towards the left
along the counterclockwise boundary. -/
def normal (θ : ℝ) (z : ℂ) : ℝ := (Complex.exp (-(θ * Complex.I)) * z).re

def tangent (θ : ℝ) (z : ℂ) : ℝ := (Complex.exp (-(θ * Complex.I)) * z).im

def turn (θ : ℝ) (u v : ℝ) : ℂ :=
  Complex.exp (θ * Complex.I) * ((u : ℂ) + (v : ℂ) * Complex.I)

private theorem turn_coord (θ u v : ℝ) :
    normal θ (turn θ u v) = u ∧ tangent θ (turn θ u v) = v := by
  unfold normal tangent turn
  rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  simp

theorem coord_bounds (θ : ℝ) (z : ℂ) :
    |normal θ z| ≤ ‖z‖ ∧ |tangent θ z| ≤ ‖z‖ ∧
    ‖z‖ ≤ |normal θ z| + |tangent θ z| := by
  let w := Complex.exp (-(θ * Complex.I)) * z
  have hw : ‖w‖ = ‖z‖ := by simp [w, Complex.norm_exp]
  rw [← hw]
  exact ⟨Complex.abs_re_le_norm w, Complex.abs_im_le_norm w, Complex.norm_le_abs_re_add_abs_im w⟩

@[simp] theorem normal_sub (θ : ℝ) (z w : ℂ) :
    normal θ (z - w) = normal θ z - normal θ w := by simp [normal, mul_sub]

@[simp] theorem tangent_sub (θ : ℝ) (z w : ℂ) :
    tangent θ (z - w) = tangent θ z - tangent θ w := by simp [tangent, mul_sub]

private def dn (t : ℝ) : ℝ := min 1 (max (-1) (max (2 - 8*t) (8*t - 7)))
private def dt (t : ℝ) : ℝ := min 1 (max (-1) (min (8*t) (4 - 8*t)))

private theorem dir_cases {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (dn t = 1 ∨ dt t = 1 ∨ dn t = -1 ∨ dt t = -1) ∧
      (0 ≤ dt t ∨ dn t = -1 ∨ dt t = -1) := by
  obtain ⟨ht, hu⟩ := ht
  unfold dn dt
  simp only [min_def, max_def]
  split_ifs <;> (first | linarith | grind)

private def fan (θ : ℝ) (x : ℂ) (b : ℝ) (p : ℝ × ℝ) : ℂ :=
  x + turn θ (b*p.2*dn p.1) (b*p.2*dt p.1)

private theorem fan_coord (θ : ℝ) (x : ℂ) (b : ℝ) (p : ℝ × ℝ) :
    normal θ (fan θ x b p - x) = b*p.2*dn p.1 ∧
    tangent θ (fan θ x b p - x) = b*p.2*dt p.1 := by
  unfold fan
  rw [add_sub_cancel_left]
  exact turn_coord _ _ _

private theorem fan_far (θ : ℝ) (x : ℂ) (b : ℝ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    b ≤ ‖fan θ x b (t, 1) - x‖ := by
  obtain ⟨hn, ht'⟩ := fan_coord θ x b (t, 1)
  obtain ⟨h₁, h₂, _⟩ := coord_bounds θ (fan θ x b (t, 1) - x)
  rw [hn] at h₁
  rw [ht'] at h₂
  simp only [mul_one, abs_le] at h₁ h₂
  rcases (dir_cases ht).1 with h | h | h | h <;> simp only [h] at h₁ h₂ <;> linarith

private theorem edge_bound {u v : T.V} {z : ℂ} (h : T.G.Adj u v)
    (hz : z ∈ closedSeg (T.pos u) (T.pos v)) :
    ‖T.pos u - z‖ ≤ T.dMax ∧ ‖T.pos v - z‖ ≤ T.dMax := by
  obtain ⟨t, ht, hu, rfl⟩ := hz
  constructor
  · rw [show T.pos u - (((1-t : ℝ) : ℂ)*T.pos u + (t : ℂ)*T.pos v) =
        (t : ℂ)*(T.pos u - T.pos v) by push_cast; ring, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg ht]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (T.edge_dist_le_dMax h)
  · rw [show T.pos v - (((1-t : ℝ) : ℂ)*T.pos u + (t : ℂ)*T.pos v) =
        ((1-t : ℝ) : ℂ)*(T.pos v - T.pos u) by push_cast; ring, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans (T.edge_dist_le_dMax h.symm)

private def Sector (θ d : ℝ) (z : ℂ) : Prop :=
  -d ≤ tangent θ z ∨ normal θ z ≤ -4*d ∨ tangent θ z ≤ -4*d

private theorem fan_close {p : ℝ × ℝ} {z : ℂ} {d : ℝ}
    (hp : p ∈ Square) (ha : 16*d ≤ a) (hb : 0 < b)
    (hz : a ≤ ‖z-x‖) (he : ‖z - fan θ x b p‖ ≤ d) :
    Sector θ d (z-x) ∧
    (p.1 = 0 → a - 2*d ≤ normal θ (z-x) ∧ -d ≤ tangent θ (z-x)) ∧
    (p.1 = 1 → 4*d ≤ normal θ (z-x) ∧ tangent θ (z-x) ≤ -4*d) := by
  have hd := (norm_nonneg _).trans he
  have hρ := mul_nonneg hb.le hp.2.1
  have hd₁ : |dn p.1| ≤ 1 := by
    unfold dn
    exact abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have hd₂ : |dt p.1| ≤ 1 := by
    unfold dt
    exact abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  obtain ⟨hn, ht⟩ := fan_coord θ x b p
  have hw := (coord_bounds θ (fan θ x b p - x)).2.2
  rw [hn, ht, abs_mul (b*p.2), abs_mul (b*p.2) (dt p.1), abs_of_nonneg hρ] at hw
  have hs := norm_add_le (z - fan θ x b p) (fan θ x b p - x)
  rw [sub_add_sub_cancel] at hs
  have h₁ := (coord_bounds θ ((z-x) - (fan θ x b p - x))).1
  have h₂ := (coord_bounds θ ((z-x) - (fan θ x b p - x))).2.1
  rw [normal_sub, hn, sub_sub_sub_cancel_right] at h₁
  rw [tangent_sub, ht, sub_sub_sub_cancel_right] at h₂
  have h₃ := abs_le.mp (h₁.trans he)
  have h₄ := abs_le.mp (h₂.trans he)
  have hl : a ≤ d + 2 * (b*p.2) := by
    linarith [mul_le_of_le_one_right hρ hd₁, mul_le_of_le_one_right hρ hd₂]
  refine ⟨?_, ?_, ?_⟩
  · rcases (dir_cases hp.1).2 with h | h | h
    · exact .inl (by linarith [mul_nonneg hρ h])
    · rw [h] at h₃
      exact .inr (.inl (by linarith))
    · rw [h] at h₄
      exact .inr (.inr (by linarith))
  · intro h
    rw [h] at h₃ h₄ hw
    norm_num [dn, dt] at h₃ h₄ hw
    rw [normal_sub, tangent_sub]
    constructor <;> linarith
  · intro h
    rw [h] at h₃ h₄
    norm_num [dn, dt] at h₃ h₄
    rw [normal_sub, tangent_sub]
    constructor <;> linarith

private def Shell (T : PeriodicTriangulation) (x : ℂ) (a b : ℝ) (v : T.V) : Prop :=
  a ≤ ‖T.pos v - x‖ ∧ ‖T.pos v - x‖ < b

private theorem sector_walk (h : ω ∈ AnnulusCircuitEvent T c x a b) (θ : ℝ)
    (ha : 16*T.dMax ≤ a) (hb : 0 < b) :
    ∃ y z : T.V, a - 2*T.dMax ≤ normal θ (T.pos y - x) ∧
      -T.dMax ≤ tangent θ (T.pos y - x) ∧
      4*T.dMax ≤ normal θ (T.pos z - x) ∧ tangent θ (T.pos z - x) ≤ -4*T.dMax ∧
      ∃ w : T.G.Walk y z, ∀ j ∈ w.support,
        ω j = c ∧ Shell T x a b j ∧ Sector θ T.dMax (T.pos j - x) := by
  obtain ⟨l, hn, _, hw, hc, hs⟩ := h
  let u := fun i : Fin l.length => l[i.val]
  let v := fun i : Fin l.length => l[(i.val+1)%l.length]'(Nat.mod_lt _ (by omega))
  let E := fun i => closedSeg (T.pos (u i)) (T.pos (v i))
  have hu (i) : ω (u i) = c ∧ Shell T x a b (u i) := hc _ (List.getElem_mem _)
  have hv (i) : ω (v i) = c ∧ Shell T x a b (v i) := hc _ (List.getElem_mem _)
  have hx : x ∉ ⋃ i, E i := by
    intro he
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp he
    have h₀ : ‖T.pos (u i) - x‖ ≤ T.dMax := (edge_bound (hw i) hi).1
    linarith [(hu i).2.1, T.dMax_pos]
  let Q := fun j => ω j = c ∧ Shell T x a b j ∧ Sector θ T.dMax (T.pos j - x)
  let P := fun j => ∃ y, a - 2*T.dMax ≤ normal θ (T.pos y - x) ∧
    -T.dMax ≤ tangent θ (T.pos y - x) ∧ ∃ w : T.G.Walk j y, ∀ k ∈ w.support, Q k
  have step {j k} (hjk : T.G.Adj j k) (hj : Q j) (hk : P k) : P j := by
    obtain ⟨y, hy, hy', w, hm⟩ := hk
    refine ⟨y, hy, hy', w.cons hjk, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | h'
    · exact hj
    · exact hm _ h'
  have left (y) (hy : y ∈ Set.Icc (0 : ℝ) 1) (i) (hi : fan θ x b (0,y) ∈ E i) :
      P (u i) := by
    have h₀ := fan_close (p := (0,y)) ⟨⟨le_rfl, zero_le_one⟩, hy⟩ ha hb
      (hu i).2.1 (edge_bound (hw i) hi).1
    obtain ⟨h₁, h₂⟩ := h₀.2.1 rfl
    exact ⟨_, h₁, h₂, .nil, by simpa [Q] using And.intro (hu i).1 (And.intro (hu i).2 h₀.1)⟩
  have along (p) (hp : p ∈ Square) (i) (hi : fan θ x b p ∈ E i) : P (u i) ↔ P (v i) := by
    have h₀ := edge_bound (hw i) hi
    exact ⟨step (hw i).symm ⟨(hv i).1, (hv i).2, (fan_close hp ha hb (hv i).2.1 h₀.2).1⟩,
      step (hw i) ⟨(hu i).1, (hu i).2, (fan_close hp ha hb (hu i).2.1 h₀.1).1⟩⟩
  have hsep (γ : ℝ → ℂ) (hγ : ContinuousOn γ (Set.Icc 0 1)) (h₀ : γ 0 = x)
      (h₁ : b ≤ ‖γ 1 - x‖) : ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ ⋃ i, E i := by
    obtain ⟨t, ht, i, hi⟩ := hs γ hγ
      (by change ‖γ 0 - x‖ < a; rw [h₀, sub_self, norm_zero]; linarith [T.dMax_pos])
      (not_lt.mpr h₁)
    exact ⟨t, ht, Set.mem_iUnion.mpr ⟨i, hi⟩⟩
  obtain ⟨t, ht, i, hi, y, hy, hy', w, hm⟩ :=
    edge_propagation (T := T) (u := u) (v := v) hw E (fun _ => rfl) hx hsep
      (fan θ x b) (by unfold fan turn dn dt; fun_prop)
      (by intro t _; simp [fan, turn]) (fan_far θ x b) P left along
  obtain ⟨h₁, h₂⟩ := (fan_close (p := (1,t)) ⟨⟨zero_le_one, le_rfl⟩, ht⟩ ha hb
    (hu i).2.1 (edge_bound (hw i) hi).1).2.2 rfl
  refine ⟨y, u i, hy, hy', h₁, h₂, w.reverse, fun j hj => hm j ?_⟩
  simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hj

/-! ## The local side data

The buffered boundary is the straight line `normal θ = R` in the part of
the plane used here. `S` is the closed right side on vertices, including
the crossing `C`. In applications it is the revealed set. `boundary`
only concerns edges crossing that line, and allows a two-mesh error in
comparing a foot with the tip. No arm, contact or circuit is an input.
-/

structure Screen (T : PeriodicTriangulation) (x : ℂ) (θ R b : ℝ)
    (S : Set T.V) (C : List T.V) : Prop where
  tip : normal θ x ∈ Set.Icc (R - T.dMax) R
  visible : ∀ v ∈ C, v ∈ S
  inside : ∀ v ∈ S, normal θ (T.pos v) ≤ R
  separate : ∀ {u v}, T.G.Adj u v → ‖T.pos u - x‖ < b → normal θ (T.pos u) ≤ R →
    u ∉ S → v ∈ S → v ∈ C
  boundary : ∀ {u v}, T.G.Adj u v → ‖T.pos v - x‖ < b →
    normal θ (T.pos u) ≤ R → R < normal θ (T.pos v) →
    (u ∈ S → tangent θ (T.pos v - x) ≤ 2*T.dMax) ∧
    (u ∉ S → -2*T.dMax ≤ tangent θ (T.pos v - x))

variable {R : ℝ} {C : List T.V} {S : Set T.V} {u v : T.V}

theorem normal_edge (h : T.G.Adj u v) (θ : ℝ) :
    normal θ (T.pos u) ≤ normal θ (T.pos v) + T.dMax := by
  have h₀ := abs_le.mp ((coord_bounds θ _).1.trans (T.edge_dist_le_dMax h))
  rw [normal_sub] at h₀
  linarith

private def Left (T : PeriodicTriangulation) (x : ℂ) (θ R : ℝ) (S : Set T.V)
    (v : T.V) : Prop :=
  v ∉ S ∧ (R < normal θ (T.pos v) → -T.dMax ≤ tangent θ (T.pos v - x))

private theorem Screen.inside_adjacent (H : Screen T x θ R b S C)
    (ha : 16*T.dMax ≤ a) (h : T.G.Adj u v) (hu : Shell T x a b u)
    (hl : Left T x θ R S u) (hs : v ∈ S) :
    normal θ (T.pos u) ≤ R := by
  have hd := T.dMax_pos
  have hx := H.tip
  by_contra! he
  have ht := (H.boundary h.symm hu.2 (H.inside _ hs) he).1 hs
  have hn : |normal θ (T.pos u - x)| ≤ 2*T.dMax := by
    rw [normal_sub, abs_le]
    constructor <;> linarith [normal_edge h θ, H.inside _ hs, hx.1, hx.2]
  have ht' : |tangent θ (T.pos u - x)| ≤ 2*T.dMax :=
    abs_le.mpr ⟨by linarith [hl.2 he], ht⟩
  linarith [hu.1, (coord_bounds θ (T.pos u - x)).2.2]

/-- The only way out of the exposed portion of the sector, at a circuit
edge, is through a crossing vertex. In particular an entry directly from
the exterior into the revealed region cannot be used as the contact. -/
private theorem Screen.first_barrier (H : Screen T x θ R b S C)
    (ha : 16*T.dMax ≤ a) (h : T.G.Adj u v) (hu : Shell T x a b u)
    (hv : Shell T x a b v) (hv' : Sector θ T.dMax (T.pos v - x))
    (hl : Left T x θ R S u) (hr : ¬ Left T x θ R S v) :
    normal θ (T.pos u) ≤ R ∧ v ∈ C := by
  have hd := T.dMax_pos
  have hx := H.tip
  by_cases ho : R < normal θ (T.pos v)
  · have hbad : tangent θ (T.pos v - x) ≤ -4*T.dMax := by
      rcases hv' with h' | h' | h'
      · exact (hr ⟨fun hs => ho.not_ge (H.inside v hs), fun _ => h'⟩).elim
      · rw [normal_sub] at h'
        linarith [hx.2]
      · exact h'
    by_cases hi : normal θ (T.pos u) ≤ R
    · linarith [(H.boundary h hv.2 hi ho).2 hl.1]
    have ht := abs_le.mp ((coord_bounds θ _).2.1.trans (T.edge_dist_le_dMax h))
    have h' := hl.2 (lt_of_not_ge hi)
    simp only [tangent_sub] at hbad ht h'
    linarith
  have hs : v ∈ S := by
    by_contra hn
    exact hr ⟨hn, fun h' => (ho h').elim⟩
  have hi := H.inside_adjacent ha h hu hl hs
  exact ⟨hi, H.separate h hu.2 hi hl.1 hs⟩

private theorem stop_before {P Q : T.V → Prop} (w : T.G.Walk u v)
    (hu : P u) (hv : ¬ P v) (hw : ∀ z ∈ w.support, Q z) :
    ∃ d z, T.G.Adj d z ∧ ¬ P z ∧ Q z ∧ ∃ q : T.G.Walk u d,
      ∀ j ∈ q.support, P j ∧ Q j := by
  induction w with
  | nil => exact (hv hu).elim
  | @cons a b c h w ih =>
    have ha := hw a List.mem_cons_self
    have hm (j) (hj : j ∈ w.support) := hw j (List.mem_cons_of_mem _ hj)
    by_cases hb : P b
    · obtain ⟨d, z, hadj, hn, hz, q, hq⟩ := ih hb hv hm
      refine ⟨d, z, hadj, hn, hz, q.cons h, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | h'
      · exact ⟨hu, ha⟩
      · exact hq _ h'
    · exact ⟨a, b, h, hb, hm _ w.start_mem_support, .nil, by simpa using And.intro hu ha⟩

/-- Trim at the first site with a neighbour on C. -/
private theorem stop_adjacent {P : T.V → Prop} (w : T.G.Walk u v)
    (hw : ∀ z ∈ w.support, P z) (hv : ∃ z ∈ C, T.G.Adj z v) :
    ∃ d, (∃ z ∈ C, T.G.Adj z d) ∧ ∃ q : T.G.Walk u d,
      ∀ j ∈ q.support, P j ∧ (∀ z ∈ C, T.G.Adj z j → j = d) := by
  classical
  induction w with
  | nil => exact ⟨_, hv, .nil, by simpa using hw⟩
  | @cons a b c h w ih =>
    have ha := hw a List.mem_cons_self
    by_cases he : ∃ z ∈ C, T.G.Adj z a
    · exact ⟨_, he, .nil, by simpa using ha⟩
    obtain ⟨d, hd, q, hq⟩ := ih (fun j hj => hw j (List.mem_cons_of_mem _ hj)) hv
    refine ⟨d, hd, q.cons h, fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | h'
    · exact ⟨ha, fun z hz hz' => (he ⟨z, hz, hz'⟩).elim⟩
    · exact hq _ h'

private theorem first_exit (w : T.G.Walk u v) (P : T.V → Prop) (hv : P v) :
    ∃ y, P y ∧ ∃ q : T.G.Walk u y,
      ∀ j ∈ q.support, j ∈ w.support ∧ (P j → j = y) := by
  classical
  induction w with
  | nil => exact ⟨_, hv, .nil, by simp⟩
  | @cons a b c h w ih =>
    by_cases ha : P a
    · exact ⟨_, ha, .nil, by simp⟩
    obtain ⟨y, hy, q, hq⟩ := ih hv
    refine ⟨y, hy, q.cons h, fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact ⟨List.mem_cons_self, fun h' => (ha h').elim⟩
    · exact ⟨List.mem_cons_of_mem _ (hq _ hj').1, (hq _ hj').2⟩

variable {t : Trace T} {s L η M ε : ℝ} {n : ℕ}
  {p : unitInterval} {f : ℝ → ℝ}

/-- The contact `z` belongs to the selected crossing. The extension
`q` runs from its neighbour `d` to the first site beyond the landing box.
Only `d` can be adjacent to any part of the selected crossing. -/
structure Gate (t : Trace T) (C : List T.V) (θ R η M : ℝ) (ω : T.V → Bool) where
  z : T.V
  d : T.V
  y : T.V
  q : T.G.Walk d y
  contact : z ∈ C
  attach : T.G.Adj z d
  start : normal θ (T.pos d) ≤ R
  finish : M + η*M < normal θ (T.pos y)
  simple : q.IsPath
  unseen : ∀ j ∈ q.support, j ∉ t.seen
  color : ∀ j ∈ q.support, ω j = t.color
  radius : ∀ j ∈ q.support, 4.4*η*M ≤ ‖T.pos j - T.pos t.site‖ ∧
    ‖T.pos j - T.pos t.site‖ < 0.9 * rad η M (3/4)
  left : ∀ j ∈ q.support, R < normal θ (T.pos j) →
    -T.dMax ≤ tangent θ (T.pos j - T.pos t.site)
  last : ∀ j ∈ q.support, ∀ z' ∈ C, T.G.Adj z' j → j = d
  first : ∀ j ∈ q.support, M + η*M < normal θ (T.pos j) → j = y

/-- The third circuit alone gives the exposed extension. The sector
argument replaces an arbitrary first hit of the revealed set in
`Trace.exit_path`. No prescribed walk through the revealed region is needed. -/
theorem gate_of_guarded (h : Scales s L η M n)
    (hR : HasUniformEuclideanRSW T p s L f) (he : ε ≤ T.dMax)
    (H : Screen T (T.pos t.site) θ (outer T ε M) (0.9 * rad η M (1/4)) t.seen C)
    (hg : ω ∈ t.guarded η M) : Nonempty (Gate t C θ (outer T ε M) η M ω) := by
  classical
  let x := T.pos t.site
  let R := outer T ε M
  let a := 4.4*η*M
  let b := 0.9 * rad η M (3/4)
  let B := 0.9 * rad η M (1/4)
  have hd := T.dMax_pos
  have hm := (h.mesh hR).1
  have ha : 16*T.dMax ≤ a := by unfold a; linarith
  have hb : 0 < b := by unfold b; linarith [h.rad_pos (3/4)]
  have hB : b ≤ B := by
    unfold b B
    linarith [h.rad_mono (show (1/4 : ℝ) ≤ 3/4 by norm_num)]
  obtain ⟨τ, hτ, heq⟩ := hg
  have hcir : τ ∈ AnnulusCircuitEvent T t.color x a b := by
    have ha' : a = 1.1 * (4 * rad η M 1) := by
      unfold a rad
      rw [Real.rpow_one]
      ring
    rw [ha']
    exact band_subset hτ.2
  obtain ⟨y, y', hy, hy', hz, hz', w, hw⟩ := sector_walk hcir θ ha hb
  rw [normal_sub] at hy hz
  have hx : normal θ x ∈ Set.Icc (R-T.dMax) R := H.tip
  have ho : M + η*M < normal θ (T.pos y) := by
    have h₀ := hx.1
    unfold R outer at h₀
    unfold a at hy
    linarith
  have hl : Left T x θ R t.seen y :=
    ⟨fun hs => (show R < normal θ (T.pos y) by linarith [hx.1]).not_ge (H.inside _ hs),
      fun _ => hy'⟩
  have hr : ¬ Left T x θ R t.seen y' := fun h' => by
    linarith [h'.2 (by linarith [hx.1])]
  have hall (j) (hj : j ∈ w.support) :
      τ j = t.color ∧ Shell T x a B j ∧ Shell T x a b j ∧ Sector θ T.dMax (T.pos j - x) := by
    obtain ⟨hc, hrad, hsec⟩ := hw j hj
    exact ⟨hc, ⟨hrad.1, hrad.2.trans_le hB⟩, hrad, hsec⟩
  obtain ⟨d, z, hadj, hn, hz₁, q, hq⟩ := stop_before w hl hr hall
  have hq' := hq _ q.end_mem_support
  have hc := (H.first_barrier ha hadj hq'.2.2.1 hz₁.2.1 hz₁.2.2.2 hq'.1 hn).2
  obtain ⟨d', ⟨z', hz₂, hadj'⟩, q', hq''⟩ :=
    stop_adjacent q hq (C := C) ⟨z, hc, hadj.symm⟩
  have hstart := hq'' _ q'.end_mem_support
  have hi := H.inside_adjacent ha hadj'.symm hstart.1.2.2.1 hstart.1.1 (H.visible _ hz₂)
  obtain ⟨y₁, hy₁, r, hr⟩ := first_exit q'.reverse (fun j => M + η*M < normal θ (T.pos j)) ho
  have sub (j) (hj : j ∈ r.bypass.support) : j ∈ q'.support := by
    simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using
      (hr j (r.support_bypass_subset_support hj)).1
  refine ⟨⟨z', d', y₁, r.bypass, hz₂, hadj', hi, hy₁, r.bypass_isPath,
    fun j hj => (hq'' _ (sub j hj)).1.1.1, ?_,
    fun j hj => (hq'' _ (sub j hj)).1.2.2.2.1,
    fun j hj => (hq'' _ (sub j hj)).1.1.2,
    fun j hj => (hq'' _ (sub j hj)).2,
    fun j hj => (hr _ (r.support_bypass_subset_support hj)).2⟩⟩
  intro j hj
  have hj' := (hq'' _ (sub j hj)).1
  exact (heq j hj'.1.1).trans hj'.2.1

/-! ## Other arms can leave and re-enter the buffered graph

From an unseen site walk towards a far site. The first departure from
the small disk has to be on unseen sites, since a change of side inside
the disk would hit the selected crossing. This allows both colours, even
when most of the walk is in the previously revealed region. -/

private theorem between {l : List T.V} (hw : IsVertexWalk T.G l) (hu : u ∈ l) (hv : v ∈ l) :
    ∃ w : T.G.Walk u v, ∀ z ∈ w.support, z ∈ l := by
  obtain ⟨q, hq⟩ := walk_of_isVertexWalk l (List.ne_nil_of_mem hu) hw
  have hu' : u ∈ q.support := hq.symm ▸ hu
  have hv' : v ∈ q.support := hq.symm ▸ hv
  refine ⟨(q.takeUntil u hu').reverse.append (q.takeUntil v hv'), fun z hz => ?_⟩
  rw [← hq]
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with hm | hm
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hm
    exact q.support_takeUntil_subset_support hu' hm
  · exact q.support_takeUntil_subset_support hv' hm

theorem rad_gap (h : Scales s L η M n) {u v : ℝ} (hu : u + 1/32 ≤ v) :
    rad η M v ≤ rad η M u / 8 := by
  have hn := h.count
  have hη := Real.rpow_pos_of_pos h.pos (1/32 : ℝ)
  have hle : η^(1/32 : ℝ) ≤ 1/8 := by
    linarith [mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := n)) hη.le]
  refine (h.rad_mono hu).trans ?_
  rw [show rad η M (u+1/32) = rad η M u * η^(1/32 : ℝ) by
    unfold rad; rw [Real.rpow_add h.pos]; ring]
  linarith [mul_le_mul_of_nonneg_left hle (h.rad_pos u).le]

/-- The first two circuits protect against *all* excursions starting far
away. No visibility assumption on the whole competing arm is needed. -/
theorem no_return (h : Scales s L η M n)
    (H : Screen T (T.pos t.site) θ R (0.9 * rad η M (1/4)) t.seen C)
    (hg : ω ∈ t.guarded η M) {l : List T.V}
    (hw : IsVertexWalk T.G l) (hc : ∀ z ∈ l, ω z = c)
    (hi : ∀ z ∈ l, normal θ (T.pos z) ≤ R) (hd : l.Disjoint C)
    (hv : v ∈ l) (hf : 0.9 * rad η M (1/4) ≤ ‖T.pos v - T.pos t.site‖) :
    ∀ u ∈ l, u ∉ t.seen → 1.1 * rad η M (1/2) ≤ ‖T.pos u - T.pos t.site‖ := by
  intro u hu hseen
  let x := T.pos t.site
  let b := 0.9 * rad η M (1/4)
  by_cases hu' : ‖T.pos u - x‖ < b
  · obtain ⟨w, hm⟩ := between hw hu hv
    let P := fun z => z ∉ t.seen ∧ ‖T.pos z - x‖ < b
    have hp : ¬ P v := fun h' => hf.not_gt h'.2
    obtain ⟨d, z, hadj, hn, hz, q, hq⟩ := stop_before w (P := P) ⟨hseen, hu'⟩ hp hm
    have hq' := hq _ q.end_mem_support
    have hs : z ∉ t.seen := fun he => hd hz
      (H.separate hadj hq'.1.2 (hi _ hq'.2) hq'.1.1 he)
    have hfar : b ≤ ‖T.pos z - x‖ := le_of_not_gt (fun h' => hn ⟨hs, h'⟩)
    let r := q.concat hadj
    have hr (a) (ha : a ∈ r.support) : a ∈ l ∧ a ∉ t.seen := by
      rw [show r = q.concat hadj by rfl, SimpleGraph.Walk.support_concat] at ha
      rcases List.mem_append.mp ha with h' | h'
      · exact ⟨(hq _ h').2, (hq _ h').1.1⟩
      · obtain rfl := List.mem_singleton.mp h'
        exact ⟨hz, hs⟩
    exact triple_excludes h hg r.support c (isVertexWalk_of_walk r)
      (fun j hj => hc j (hr j hj).1) (fun j hj => (hr j hj).2)
      z r.end_mem_support hfar u r.start_mem_support
  · refine le_trans ?_ (not_lt.mp hu')
    unfold b
    linarith [rad_gap h (by norm_num : (1/4 : ℝ) + 1/32 ≤ 1/2), h.rad_pos (1/4)]

theorem Gate.avoids (g : Gate t C θ R η M ω) (h : Scales s L η M n)
    (H : Screen T (T.pos t.site) θ R (0.9 * rad η M (1/4)) t.seen C)
    (hg : ω ∈ t.guarded η M) {l : List T.V}
    (hw : IsVertexWalk T.G l) (hc : ∀ z ∈ l, ω z = c)
    (hi : ∀ z ∈ l, normal θ (T.pos z) ≤ R) (hd : l.Disjoint C)
    (hv : v ∈ l) (hf : 0.9 * rad η M (1/4) ≤ ‖T.pos v - T.pos t.site‖) :
    g.q.support.Disjoint l := by
  intro u hu hu'
  have hn := no_return h H hg hw hc hi hd hv hf u hu' (g.unseen u hu)
  linarith [(g.radius u hu).2, h.rad_mono (show (1/2 : ℝ) ≤ 3/4 by norm_num),
    h.rad_pos (1/2)]

open ArmSweep

/-- Direct specialization to the actual union of seen sets recorded by
the ordered sweep, with no new probability input. -/
theorem gate_of_trial {k m : ℕ} {F : Family T.V n} {run : History n k}
    {i : Fin k} {N : ℝ} {l : ℕ}
    (h : Scales s L η (2*N) l) (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ≤ T.dMax) (ho : ω ∈ trial T F m N ε η)
    (hr : F.Run ω run) (hk : k ≤ m)
    (H : Screen T (T.pos (F.tip (run i).1)) θ (outer T ε (2*N))
      (0.9 * rad η (2*N) (1/4)) (record T F run i).seen (F.path (run i).1)) :
    Nonempty (Gate (record T F run i) (F.path (run i).1) θ (outer T ε (2*N)) η (2*N) ω) :=
  gate_of_guarded h hR he H (guarded ho hr hk i)

/-! ## The exact external landing rectangle -/

@[simp] theorem normal_add (θ : ℝ) (z w : ℂ) :
    normal θ (z + w) = normal θ z + normal θ w := by simp [normal, mul_add]

@[simp] theorem tangent_add (θ : ℝ) (z w : ℂ) :
    tangent θ (z + w) = tangent θ z + tangent θ w := by simp [tangent, mul_add]

/-- Orthogonal projection to the line containing an outer face of the
square. For the three choices of normal, the corner estimates below
ensure that the foot actually belongs to that face. -/
def foot (θ M : ℝ) (x : ℂ) : ℂ := x + turn θ (M - normal θ x) 0

def center (θ η M : ℝ) (x : ℂ) : ℂ := foot θ M x + turn θ (η*M/2) 0

theorem foot_coord (θ M : ℝ) (x : ℂ) :
    normal θ (foot θ M x) = M ∧ tangent θ (foot θ M x) = tangent θ x := by
  unfold foot
  rw [normal_add, tangent_add, (turn_coord _ _ _).1, (turn_coord _ _ _).2]
  constructor <;> ring

theorem center_coord (θ η M : ℝ) (x : ℂ) :
    normal θ (center θ η M x) = M + η*M/2 ∧
    tangent θ (center θ η M x) = tangent θ x := by
  unfold center
  rw [normal_add, tangent_add, (turn_coord _ _ _).1, (turn_coord _ _ _).2,
    (foot_coord _ _ _).1, (foot_coord _ _ _).2, add_zero]
  exact ⟨rfl, rfl⟩

theorem Screen.foot_near (H : Screen T x θ (outer T ε M) b S C)
    (he : ε ∈ Set.Icc 0 T.dMax) : ‖foot θ M x - x‖ ≤ 6*T.dMax := by
  have hx := H.tip
  unfold outer at hx
  have h := (coord_bounds θ (foot θ M x - x)).2.2
  rw [normal_sub, tangent_sub, (foot_coord _ _ _).1, (foot_coord _ _ _).2,
    sub_self, abs_zero, abs_of_nonneg (by linarith [hx.2, he.1, T.dMax_pos] :
      0 ≤ M - normal θ x)] at h
  linarith [hx.1, he.2]

private theorem mesh_rad (h : Scales s L η M n)
    (hR : HasUniformEuclideanRSW T p s L f) {u : ℝ} (hu : u ≤ 1) :
    200 * T.dMax ≤ rad η M u := by
  have hm := h.rad_mono hu
  rw [show rad η M 1 = η*M by rw [rad, Real.rpow_one]] at hm
  exact (h.mesh hR).1.trans hm

theorem Gate.in_ball (g : Gate t C θ (outer T ε M) η M ω)
    (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ∈ Set.Icc 0 T.dMax)
    (H : Screen T (T.pos t.site) θ (outer T ε M) b t.seen C) :
    ∀ v ∈ g.q.support, ‖T.pos v - foot θ M (T.pos t.site)‖ < rad η M (3/4) := by
  intro v hv
  have hb := norm_sub_le (T.pos v - T.pos t.site) (foot θ M (T.pos t.site) - T.pos t.site)
  rw [sub_sub_sub_cancel_right] at hb
  linarith [(g.radius _ hv).2, H.foot_near he,
    mesh_rad h hR (by norm_num : (3/4 : ℝ) ≤ 1), T.dMax_pos]

private theorem normal_hit {z w : ℂ} {r : ℝ}
    (hz : normal θ z ≤ a) (hw : a ≤ normal θ w)
    (hz' : |tangent θ (z-x)| ≤ r) (hw' : |tangent θ (w-x)| ≤ r) :
    ∃ p ∈ closedSeg z w, normal θ p = a ∧ |tangent θ (p-x)| ≤ r := by
  let γ := fun t : ℝ => ((1-t : ℝ) : ℂ) * z + (t : ℂ) * w
  have hc : ContinuousOn (fun t => normal θ (γ t)) (Set.Icc 0 1) := by
    unfold normal γ
    fun_prop
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc zero_le_one hc
    (show a ∈ Set.Icc (normal θ (γ 0)) (normal θ (γ 1)) by simpa [γ] using And.intro hz hw)
  refine ⟨γ t, ⟨t, ht.1, ht.2, rfl⟩, h, ?_⟩
  have he : tangent θ (γ t - x) = (1-t)*tangent θ (z-x) + t*tangent θ (w-x) := by
    unfold γ tangent
    simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [he]
  have h₁ := mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr ht.2)
  have h₂ := mul_le_mul_of_nonneg_left hw' ht.1
  have h₃ := abs_add_le ((1-t)*tangent θ (z-x)) (t*tangent θ (w-x))
  rw [abs_mul, abs_mul t, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1] at h₃
  linarith

/-- Membership data for a *specific* list crossing the rectangle. They
keep the connection to the extending arm when using `HasColorCrossing`. -/
def Across (T : PeriodicTriangulation) (θ η M : ℝ) (x : ℂ) (l : List T.V) : Prop :=
  ∃ hl : 2 ≤ l.length,
    normal θ (T.pos l[0]) ≤ M ∧ M + η*M < normal θ (T.pos l[l.length-1]) ∧
    (∀ v ∈ l, |tangent θ (T.pos v - x)| < rad η M (3/4)) ∧
    ∀ i : ℕ, 0 < i → ∀ hi : i+1 < l.length,
      M < normal θ (T.pos l[i]) ∧ normal θ (T.pos l[i]) ≤ M + η*M

theorem Across.crossing {l : List T.V} (ha : Across T θ η M x l)
    (hw : IsVertexWalk T.G l) (hc : ∀ v ∈ l, ω v = c) (hη : 0 ≤ η*M) :
    HasColorCrossing T c (rotatedRect θ (center θ η M x) (η*M) (2*rad η M (3/4)))
      (rectLeftSide θ (center θ η M x) (η*M) (2*rad η M (3/4)))
      (rectRightSide θ (center θ η M x) (η*M) (2*rad η M (3/4))) ω := by
  obtain ⟨hl, h₀, h₁, ht, hm⟩ := ha
  have hleft : M ≤ normal θ (T.pos l[1]) := by
    by_cases h : 1 + 1 < l.length
    · exact (hm 1 (by norm_num) h).1.le
    rw [show l[1] = l[l.length-1] by congr 1; omega]
    linarith
  have hright : normal θ (T.pos l[l.length-2]) ≤ M + η*M := by
    by_cases h : 0 < l.length - 2
    · exact (hm _ h (by omega)).2
    rw [show l[l.length-2] = l[0] by congr 1; omega]
    linarith
  have hy := center_coord θ η M x
  have htan (z : ℂ) (hz : |tangent θ (z-x)| ≤ rad η M (3/4)) :
      |tangent θ (z - center θ η M x)| ≤ 2 * rad η M (3/4) / 2 := by
    rw [tangent_sub, hy.2, ← tangent_sub]
    linarith
  refine ⟨l, hl, hw, hc, ?_, ?_, ?_⟩
  · intro i hi hi'
    obtain ⟨h, h'⟩ := hm i hi hi'
    refine ⟨?_, htan _ (ht _ (List.getElem_mem _)).le⟩
    change |normal θ (_ - center θ η M x)| ≤ _
    rw [normal_sub, hy.1, abs_le]
    constructor <;> linarith
  · obtain ⟨z, hz, he, ht'⟩ := normal_hit h₀ hleft
      (ht _ (List.getElem_mem _)).le (ht _ (List.getElem_mem _)).le
    refine ⟨z, hz, ?_, htan z ht'⟩
    change normal θ (z - center θ η M x) = _
    rw [normal_sub, hy.1, he]
    ring
  · obtain ⟨z, hz, he, ht'⟩ := normal_hit hright h₁.le
      (ht _ (List.getElem_mem _)).le (ht _ (List.getElem_mem _)).le
    refine ⟨z, hz, ?_, htan z ht'⟩
    change normal θ (z - center θ η M x) = _
    rw [normal_sub, hy.1, he]
    ring

/-- Start at the last visit to the inner half-space. The suffix has
internal vertices strictly outside the original square and never touches
either lateral face. -/
theorem Gate.across (g : Gate t C θ R η M ω) (hR : R ≤ M) (hη : 0 ≤ η*M) :
    ∃ l, l <:+ g.q.support ∧ Across T θ η M (T.pos t.site) l := by
  classical
  let w := g.q.support
  have hn : 0 < w.length := List.length_pos_of_ne_nil g.q.support_ne_nil
  have h₀ : w[0] = g.d := by simp [w]
  have h₁ : w[w.length-1] = g.y := by
    have hy := g.q.getLast_support
    rw [List.getLast_eq_getElem] at hy
    exact hy
  let A := Finset.univ.filter fun i : Fin w.length => normal θ (T.pos w[i.val]) ≤ M
  have hA : A.Nonempty := by
    refine ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change normal θ (T.pos w[0]) ≤ M
    rw [h₀]
    exact g.start.trans hR
  let a := A.max' hA
  have ha : normal θ (T.pos w[a.val]) ≤ M :=
    (Finset.mem_filter.mp (A.max'_mem hA)).2
  have ha' : a.val + 1 < w.length := by
    by_contra h
    have he : w[a.val] = w[w.length-1] := by congr 1; omega
    rw [he, h₁] at ha
    linarith [g.finish]
  have hl : 2 ≤ (w.drop a.val).length := by rw [List.length_drop]; omega
  refine ⟨w.drop a.val, List.drop_suffix _ _, hl, ?_, ?_, ?_, ?_⟩
  · simpa only [List.getElem_drop, Nat.add_zero] using ha
  · have he : a.val + ((w.drop a.val).length - 1) = w.length - 1 := by
      rw [List.length_drop]; omega
    simpa only [List.getElem_drop, he, h₁] using g.finish
  · intro v hv
    have h := (g.radius v (List.mem_of_mem_drop hv)).2
    have hd := (coord_bounds θ (T.pos v - T.pos t.site)).2.1
    linarith [norm_nonneg (T.pos v - T.pos t.site)]
  · intro i hi hi'
    rw [List.length_drop] at hi'
    rw [List.getElem_drop]
    constructor
    · by_contra! h
      let k : Fin w.length := ⟨a.val+i, by omega⟩
      have hk : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      have hle : a.val+i ≤ a.val := Finset.le_max' A k hk
      omega
    · by_contra! h
      have he := (g.first _ (List.getElem_mem _) h).trans h₁.symm
      have hnd : w.Nodup := g.simple.support_nodup
      have he' := hnd.getElem_inj_iff.mp he
      omega

theorem Gate.crossing (g : Gate t C θ R η M ω) (hR : R ≤ M) (hη : 0 ≤ η*M) :
    HasColorCrossing T t.color
      (rotatedRect θ (center θ η M (T.pos t.site)) (η*M) (2*rad η M (3/4)))
      (rectLeftSide θ (center θ η M (T.pos t.site)) (η*M) (2*rad η M (3/4)))
      (rectRightSide θ (center θ η M (T.pos t.site)) (η*M) (2*rad η M (3/4))) ω := by
  obtain ⟨l, hl, ha⟩ := g.across hR hη
  refine ha.crossing ?_ (fun v hv => g.color v (hl.subset hv)) hη
  have hw : g.q.support.IsChain T.G.Adj := by
    rw [List.isChain_iff_getElem]
    exact isVertexWalk_of_walk _
  exact fun i hi => (hw.suffix hl).getElem i hi

/-! ## The side of the rerouted arm

`U` is the open right side of a full arm `A`. The two edge rules are
local. An edge from that side cannot cross the full arm in the interior.
An exit edge on that side has its inner vertex on the revealed side of
the buffered cut (alignment of the two outer feet).
-/

structure Bank (T : PeriodicTriangulation) (x : ℂ) (θ R b : ℝ)
    (S : Set T.V) (A : List T.V) (U : Set T.V) : Prop where
  inside : ∀ u ∈ U, normal θ (T.pos u) ≤ R
  barrier : ∀ {u v}, u ∈ U → T.G.Adj u v → ‖T.pos v - x‖ < b →
    normal θ (T.pos v) ≤ R → v ∉ A → v ∈ U
  exit : ∀ {u v}, u ∈ U → T.G.Adj u v → ‖T.pos u - x‖ < b →
    R < normal θ (T.pos v) → u ∈ S

variable {U : Set T.V} {A : List T.V}

/-- No unseen part of a gate disjoint from a full arm can be on its right.
In particular the contact itself cannot be strictly on the right. -/
theorem Gate.left_of_arm (g : Gate t C θ R η M ω)
    (B : Bank T (T.pos t.site) θ R (0.9 * rad η M (3/4)) t.seen A U)
    (hR : R ≤ M) (hη : 0 ≤ η*M) (hd : g.q.support.Disjoint A) :
    (∀ v ∈ g.q.support, v ∉ U) ∧ g.z ∉ U := by
  have hout : g.y ∉ U := fun hy => by linarith [g.finish, B.inside _ hy]
  have all (v) (hv : v ∈ g.q.support) : v ∉ U := by
    intro hu
    obtain ⟨w, hw⟩ := between (isVertexWalk_of_walk g.q) hv g.q.end_mem_support
    obtain ⟨d, z, hadj, hn, hz, q, hq⟩ := stop_before w (P := fun j => j ∈ U) hu hout hw
    have h := hq _ q.end_mem_support
    by_cases hi : normal θ (T.pos z) ≤ R
    · exact hn (B.barrier h.1 hadj (g.radius _ hz).2 hi (hd hz))
    · exact g.unseen _ h.2 (B.exit h.1 hadj (g.radius _ h.2).2 (lt_of_not_ge hi))
  have h := g.q.start_mem_support
  exact ⟨all, fun hz => all _ h (B.barrier hz g.attach (g.radius _ h).2 g.start (hd h))⟩

/-- The open incoming prefix may have visited the revealed region.
Its far endpoint is enough. The remaining side requirement concerns
only the part of the original crossing discarded at the junction. -/
theorem Gate.retained (g : Gate t C θ R η M ω)
    (h : Scales s L η M n) (hR : R ≤ M)
    (H : Screen T (T.pos t.site) θ R (0.9 * rad η M (1/4)) t.seen C)
    (hg : ω ∈ t.guarded η M)
    (B : Bank T (T.pos t.site) θ R (0.9 * rad η M (3/4)) t.seen A U)
    {pre old tail : List T.V} (hC : C = old ++ tail) (hA : A = pre ++ tail)
    (hw : IsVertexWalk T.G pre) (hc : ∀ v ∈ pre, ω v = c)
    (hi : ∀ v ∈ pre, normal θ (T.pos v) ≤ R) (hd : pre.Disjoint C)
    (hv : v ∈ pre) (hf : 0.9 * rad η M (1/4) ≤ ‖T.pos v - T.pos t.site‖)
    (hold : ∀ v ∈ old, v ∈ U) :
    g.z ∈ tail ∧ g.q.support.Disjoint A ∧ ∀ j ∈ g.q.support, j ∉ U := by
  have hpre := g.avoids h H hg hw hc hi hd hv hf
  have hdis : g.q.support.Disjoint A := by
    intro j hj hj'
    rw [hA] at hj'
    rcases List.mem_append.mp hj' with hp | hp
    · exact hpre hj hp
    · exact g.unseen j hj (H.visible j (hC.symm ▸ List.mem_append_right _ hp))
  obtain ⟨hl, hz⟩ := g.left_of_arm B hR (mul_nonneg h.pos.le h.M_pos.le) hdis
  have hm : g.z ∈ old ++ tail := (congrArg (fun l => g.z ∈ l) hC).mp g.contact
  exact ⟨(List.mem_append.mp hm).resolve_left (fun he => hz (hold _ he)), hdis, hl⟩

/-- A list and the actual landing suffix built by cutting an arm at the
contact. The starting site and colour are unchanged. -/
structure Extended (T : PeriodicTriangulation) (ω : T.V → Bool) (c : Bool)
    (θ η M : ℝ) (x : ℂ) (A l : List T.V) : Prop where
  simple : l.Nodup
  walk : IsVertexWalk T.G l
  color : ∀ v ∈ l, ω v = c
  start : l.head? = A.head?
  landing : ∃ w, w <:+ l ∧ Across T θ η M x w

theorem Gate.splice (g : Gate t C θ R η M ω) (hR : R ≤ M) (hη : 0 ≤ η*M)
    (hs : A.Nodup) (hw : IsVertexWalk T.G A) (hc : ∀ v ∈ A, ω v = t.color)
    (hz : g.z ∈ A) (hd : g.q.support.Disjoint A) :
    ∃ l, Extended T ω t.color θ η M (T.pos t.site) A l ∧
      (∃ pre, pre ++ [g.z] <+: A ∧ l = (pre ++ [g.z]) ++ g.q.support) ∧
      ∀ v ∈ l, v ∈ A ∨ v ∈ g.q.support := by
  obtain ⟨a, b, he⟩ := List.mem_iff_append.mp hz
  have hp : a ++ [g.z] <+: A := ⟨b, by simp [he]⟩
  have h₁ : (a ++ [g.z]).Nodup := hs.sublist hp.sublist
  have h₂ : (a ++ [g.z]).Disjoint g.q.support := fun _ h h' => hd h' (hp.subset h)
  have h₃ : A.IsChain T.G.Adj := by rw [List.isChain_iff_getElem]; exact hw
  have h₄ : g.q.support.IsChain T.G.Adj := by
    rw [List.isChain_iff_getElem]; exact isVertexWalk_of_walk _
  have happ : ((a ++ [g.z]) ++ g.q.support).IsChain T.G.Adj := by
    rw [List.append_assoc, List.singleton_append]
    apply List.isChain_split.mpr
    refine ⟨h₃.prefix hp, List.isChain_cons.mpr ⟨?_, h₄⟩⟩
    intro d hd
    have he : d = g.d := Option.some.inj (hd.symm.trans (by
      rw [List.head?_eq_some_head g.q.support_ne_nil, g.q.head_support]))
    exact he.symm ▸ g.attach
  obtain ⟨l, hl, ha⟩ := g.across hR hη
  have sub (v) (hv : v ∈ (a ++ [g.z]) ++ g.q.support) : v ∈ A ∨ v ∈ g.q.support :=
    (List.mem_append.mp hv).imp (fun h => hp.subset h) id
  refine ⟨_, ⟨h₁.append g.simple.support_nodup h₂,
    fun i hi => happ.getElem _ hi, fun v hv => (sub v hv).elim (hc v) (g.color v), ?_,
    ⟨l, hl.trans (List.suffix_append _ _), ha⟩⟩, ⟨a, hp, rfl⟩, sub⟩
  rw [he]
  cases a <;> rfl

/-! ## Square faces, marks and separation -/

/-- A coordinate frame aligned with the square. -/
def Aligned (θ : ℝ) : Prop :=
  ∀ z, box z = max |normal θ z| |tangent θ z|

theorem Aligned.le (ha : Aligned θ) (z : ℂ) : normal θ z ≤ box z := by
  rw [ha]
  exact (le_abs_self _).trans (le_max_left _ _)

theorem aligned_face (hx : 0 ≤ x.im) :
    ∃ θ, Aligned θ ∧ normal θ x = box x := by
  have htop (z : ℂ) :
      normal (Real.pi/2) z = z.im ∧ tangent (Real.pi/2) z = -z.re := by
    simp [normal, tangent, Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im]
  have hleft (z : ℂ) : normal Real.pi z = -z.re ∧ tangent Real.pi z = -z.im := by
    simp [normal, tangent]
  rcases le_total |x.re| |x.im| with h | h
  · refine ⟨Real.pi/2, fun z => ?_, ?_⟩
    · rw [(htop z).1, (htop z).2, abs_neg, max_comm]
      rfl
    · rw [(htop x).1, box, max_eq_right h, abs_of_nonneg hx]
  · unfold box
    rw [max_eq_left h]
    rcases le_total 0 x.re with he | he
    · exact ⟨0, fun z => by simp [normal, tangent, box], by simp [normal, abs_of_nonneg he]⟩
    · refine ⟨Real.pi, fun z => ?_, by rw [(hleft x).1, abs_of_nonpos he]⟩
      rw [(hleft z).1, (hleft z).2, abs_neg, abs_neg]
      rfl

theorem foot_box (ha : Aligned θ) (hx : box x ≤ M) : box (foot θ M x) = M := by
  have h := ha x
  have ht := (le_max_right |normal θ x| |tangent θ x|).trans (h.ge.trans hx)
  rw [ha, (foot_coord _ _ _).1, (foot_coord _ _ _).2,
    abs_of_nonneg ((abs_nonneg _).trans ht), max_eq_left ht]

private theorem distance_chain (x y z w : ℂ) :
    ‖x-w‖ ≤ ‖x-y‖ + ‖y-z‖ + ‖z-w‖ := by
  have h₁ := norm_add_le (x-y) (y-z)
  have h₂ := norm_add_le (x-z) (z-w)
  rw [sub_add_sub_cancel] at h₁ h₂
  linarith

theorem feet_separated {y : ℂ} {φ : ℝ} {D : List T.V} {V : Set T.V}
    (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ∈ Set.Icc 0 T.dMax)
    (H : Screen T x θ (outer T ε M) b S C) (K : Screen T y φ (outer T ε M) b V D)
    (hd : 1.1 * rad η M (1/2) ≤ ‖x-y‖) :
    rad η M (1/2) < ‖foot θ M x - foot φ M y‖ := by
  have hh := distance_chain x (foot θ M x) (foot φ M y) y
  rw [norm_sub_rev x (foot θ M x)] at hh
  linarith [H.foot_near he, K.foot_near he,
    mesh_rad h hR (by norm_num : (1/2 : ℝ) ≤ 1), T.dMax_pos]

theorem Gate.disjoint {t' : Trace T} {φ : ℝ} {D : List T.V}
    (g : Gate t C θ R η M ω) (g' : Gate t' D φ R η M ω)
    (h : Scales s L η M n)
    (hd : 1.1 * rad η M (1/2) ≤ ‖T.pos t.site - T.pos t'.site‖) :
    g.q.support.Disjoint g'.q.support := by
  intro v hv hv'
  have ht := norm_sub_le (T.pos v - T.pos t'.site) (T.pos v - T.pos t.site)
  rw [sub_sub_sub_cancel_left] at ht
  linarith [(g.radius _ hv).2, (g'.radius _ hv').2,
    rad_gap h (by norm_num : (1/2 : ℝ) + 1/32 ≤ 3/4), h.rad_pos (1/2)]

theorem box_near (h : Scales s L η M n) {z : ℂ}
    (hz : z ∈ rotatedRect θ (center θ η M x) (η*M) (2*rad η M (3/4))) :
    ‖z - foot θ M x‖ ≤ 2*rad η M (3/4) := by
  change |normal θ (z - center θ η M x)| ≤ η*M / 2 ∧
    |tangent θ (z - center θ η M x)| ≤ 2 * rad η M (3/4) / 2 at hz
  rw [normal_sub, tangent_sub, (center_coord _ _ _ _).1, (center_coord _ _ _ _).2] at hz
  have hn := abs_le.mp hz.1
  have ht := (coord_bounds θ (z - foot θ M x)).2.2
  rw [normal_sub, tangent_sub, (foot_coord _ _ _).1, (foot_coord _ _ _).2,
    abs_of_nonneg (by linarith : 0 ≤ normal θ z - M)] at ht
  have hr := h.rad_mono (by norm_num : (3/4 : ℝ) ≤ 1)
  rw [show rad η M 1 = η*M by rw [rad, Real.rpow_one]] at hr
  linarith [hz.2]

/-- Points anywhere in distinct landing boxes are separated, even at
their outer corners. -/
theorem boxes_separated {y z w : ℂ} {φ : ℝ}
    (h : Scales s L η M n) (hd : rad η M (1/2) ≤ ‖foot θ M x - foot φ M y‖)
    (hz : z ∈ rotatedRect θ (center θ η M x) (η*M) (2*rad η M (3/4)))
    (hw : w ∈ rotatedRect φ (center φ η M y) (η*M) (2*rad η M (3/4))) :
    rad η M (1/2) / 2 ≤ ‖z-w‖ := by
  have ht := distance_chain (foot θ M x) z w (foot φ M y)
  rw [norm_sub_rev (foot θ M x) z] at ht
  linarith [box_near h hz, box_near h hw, rad_gap h (by norm_num : (1/2 : ℝ) + 1/32 ≤ 3/4)]

private theorem mark_shift (T : PeriodicTriangulation) (M : ℝ) (he : ε ∈ Set.Icc 0 T.dMax)
    (i : Bool × Bool) : ‖mark M i - mark (outer T ε M) i‖ ≤ 10*T.dMax := by
  have hd := T.dMax_pos
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp [mark, outer] <;> grind [abs_of_nonneg, abs_of_nonpos]

theorem foot_marks (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ∈ Set.Icc 0 T.dMax)
    (H : Screen T x θ (outer T ε M) b S C) (i : Bool × Bool)
    (hi : 1.1 * rad η M (1/8) ≤ ‖x - mark (outer T ε M) i‖) :
    rad η M (1/8) < ‖foot θ M x - mark M i‖ := by
  have hd := T.dMax_pos
  have hm := mark_shift T M he i
  have hh := distance_chain x (foot θ M x) (mark M i) (mark (outer T ε M) i)
  rw [norm_sub_rev x (foot θ M x)] at hh
  linarith [H.foot_near he, mesh_rad h hR (by norm_num : (1/8 : ℝ) ≤ 1)]

/-- Uniform height of the whole local disk. Low points force a landing
near one of the two feet. -/
theorem disk_height (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ∈ Set.Icc 0 T.dMax) (ht : nearOuter T ε M x) (hx : 0 ≤ x.im)
    (hi : ∀ i, 1.1 * rad η M (1/8) ≤ ‖x - mark (outer T ε M) i‖)
    {z : ℂ} (hz : ‖z - x‖ ≤ 2 * rad η M (1/4)) :
    rad η M (1/8) / 2 < z.im := by
  have hd := T.dMax_pos
  have hr := rad_gap h (by norm_num : (1/8 : ℝ) + 1/32 ≤ 1/4)
  have hm := mesh_rad h hR (by norm_num : (1/8 : ℝ) ≤ 1)
  have him := abs_le.mp ((Complex.abs_im_le_norm _).trans hz)
  rw [Complex.sub_im] at him
  by_contra! hlo
  have hy : x.im < outer T ε M - T.dMax := by
    unfold outer
    linarith [he.2, h.rad_small (by norm_num : (1/16 : ℝ) ≤ 1/8), h.M_pos]
  unfold nearOuter box at ht
  rw [abs_of_nonneg hx, max_eq_left
    (show x.im ≤ |x.re| from hy.le.trans ((le_max_iff.mp ht.1).resolve_right hy.not_ge))] at ht
  have hb (s : Bool) :
      1.1 * rad η M (1/8) ≤ |x.re - (if s then outer T ε M else -outer T ε M)| + x.im := by
    simpa [mark, abs_of_nonneg hx] using
      (hi (s, false)).trans (Complex.norm_le_abs_re_add_abs_im _)
  unfold outer at hb ht
  rcases le_total 0 x.re with h' | h'
  · rw [abs_of_nonneg h'] at ht
    have h₀ := hb true
    simp only [ite_true] at h₀
    rcases le_total 0 (x.re - (M-4*T.dMax-ε)) with h₁ | h₁
    · rw [abs_of_nonneg h₁] at h₀
      linarith [he.2, ht.2]
    · rw [abs_of_nonpos h₁] at h₀
      linarith [ht.1]
  · rw [abs_of_nonpos h'] at ht
    have h₀ := hb false
    simp only [Bool.false_eq_true, ite_false] at h₀
    rcases le_total 0 (x.re - -(M-4*T.dMax-ε)) with h₁ | h₁
    · rw [abs_of_nonneg h₁] at h₀
      linarith [ht.1]
    · rw [abs_of_nonpos h₁] at h₀
      linarith [he.2, ht.2]

theorem trial_marks {k m : ℕ} {F : Family T.V n} {run : History n k}
    {N : ℝ} {l : ℕ} (g : Fits T N ε F)
    (h : Scales s L η (2*N) l) (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ∈ Set.Icc 0 T.dMax) (ho : ω ∈ trial T F m N ε η) (hr : F.Run ω run)
    (i : Fin k) (j : Bool × Bool) :
    1.1 * rad η (2*N) (1/8) ≤ ‖T.pos (record T F run i).site - mark (outer T ε (2*N)) j‖ := by
  obtain ⟨u, hu, hi⟩ := g.base (run i).1
  obtain ⟨_, hw, _⟩ := g.crossing _ _ (hr i).1.1
  exact corner_clearance h hR he ho.1.2 hw (hr i).1.1 hu hi j _ (F.onPath _)

/-! ## Reduction to side order in the actual buffered square -/

/-- The disk lies above the bottom and outside the inner
square. Throughout the disk the outer test uses one linear coordinate. -/
structure Patch (T : PeriodicTriangulation) (x : ℂ) (θ ε η M : ℝ) : Prop where
  frame : Aligned θ
  tip : normal θ x ∈ Set.Icc (outer T ε M - T.dMax) (outer T ε M)
  face : ∀ z, ‖z-x‖ ≤ 2 * rad η M (1/4) →
    box z = normal θ z ∧ M/2 + 4*T.dMax + ε < box z ∧ rad η M (1/8) / 2 < z.im

private theorem frame_of_gap {r : ℝ} (h : box x ∈ Set.Icc (R-r) R) (hx : 0 ≤ x.im)
    (hr : 0 < r) (hm : ∀ i, 10*r < ‖x - mark R i‖) :
    ∃ θ, Aligned θ ∧ normal θ x = box x ∧ |tangent θ x| ≤ R-5*r := by
  have hbox : R-r ≤ max |x.re| x.im ∧ max |x.re| x.im ≤ R := by
    simpa [Set.mem_Icc, box, abs_of_nonneg hx] using h
  have hb (s : Bool) : 10*r < |x.re - (if s then R else -R)| + |x.im - R| := by
    simpa [mark] using (hm (s, true)).trans_le (Complex.norm_le_abs_re_add_abs_im _)
  obtain ⟨hx₁, hx₂⟩ := max_le_iff.mp hbox.2
  have hgap : |x.re| ≤ R-5*r ∨ x.im ≤ R-5*r := by
    by_contra! h'
    rcases le_total 0 x.re with he | he
    · have hh := hb true
      simp only [ite_true, abs_of_nonpos (sub_nonpos.mpr hx₂),
        abs_of_nonpos (sub_nonpos.mpr ((le_abs_self _).trans hx₁))] at hh
      rw [abs_of_nonneg he] at h'
      linarith
    · have hh := hb false
      rw [abs_of_nonpos he] at h' hx₁
      simp only [Bool.false_eq_true, ite_false, abs_of_nonpos (sub_nonpos.mpr hx₂),
        abs_of_nonneg (show 0 ≤ x.re - -R by linarith)] at hh
      linarith
  rcases hgap with ht | ht
  · have hi := (le_max_iff.mp hbox.1).resolve_left (by linarith)
    have ht' (z : ℂ) :
        normal (Real.pi/2) z = z.im ∧ tangent (Real.pi/2) z = -z.re := by
      simp [normal, tangent, Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im]
    refine ⟨Real.pi/2, fun z => ?_, ?_, by rw [(ht' x).2, abs_neg]; exact ht⟩
    · rw [(ht' z).1, (ht' z).2, abs_neg, max_comm]; rfl
    · rw [(ht' x).1, box, abs_of_nonneg hx, max_eq_right (by linarith)]
  · have hi := (le_max_iff.mp hbox.1).resolve_right (by linarith)
    have he : box x = |x.re| := by rw [box, abs_of_nonneg hx, max_eq_left (by linarith)]
    rcases le_total 0 x.re with hx' | hx'
    · exact ⟨0, fun z => by simp [normal, tangent, box], by simp [normal, he, abs_of_nonneg hx'],
        by simpa [tangent, abs_of_nonneg hx] using ht⟩
    · exact ⟨Real.pi, fun z => by simp [normal, tangent, box],
        by simp [normal, he, abs_of_nonpos hx'], by simpa [tangent, abs_of_nonneg hx] using ht⟩

theorem patch_of_marks (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ∈ Set.Icc 0 T.dMax) (ht : nearOuter T ε M x)
    (hu : box x ≤ outer T ε M) (hx : 0 ≤ x.im)
    (hi : ∀ i, 1.1 * rad η M (1/8) ≤ ‖x - mark (outer T ε M) i‖) :
    ∃ θ, Patch T x θ ε η M := by
  let r := rad η M (1/4)
  have hr : 0 < r := h.rad_pos _
  have hd : 200*T.dMax ≤ r := mesh_rad h hR (by norm_num : (1/4 : ℝ) ≤ 1)
  have hgap : r ≤ rad η M (1/8) / 64 := by
    have h₁ := rad_gap h (by norm_num : (1/8 : ℝ) + 1/32 ≤ 3/16)
    have h₂ := rad_gap h (by norm_num : (3/16 : ℝ) + 1/32 ≤ 1/4)
    unfold r
    linarith
  obtain ⟨θ, ha, hn, hb⟩ := frame_of_gap
    (show box x ∈ Set.Icc (outer T ε M - r) (outer T ε M) from
      ⟨by linarith [ht.1, T.dMax_pos], hu⟩) hx hr (fun i => by linarith [hi i])
  refine ⟨θ, ha, by rw [hn]; exact ⟨ht.1, hu⟩, fun z hz => ?_⟩
  have hheight := disk_height h hR he ht hx hi hz
  change ‖z-x‖ ≤ 2*r at hz
  have hn' := abs_le.mp ((coord_bounds θ _).1.trans hz)
  have hb' := abs_le.mp ((coord_bounds θ _).2.1.trans hz)
  rw [normal_sub, hn] at hn'
  rw [tangent_sub] at hb'
  have hm : r < M/8 := h.rad_small (by norm_num : (1/16 : ℝ) ≤ 1/4)
  have hl : M/2 + 4*T.dMax + ε < normal θ z := by
    have h₁ := ht.1
    unfold outer at h₁
    linarith [he.2, T.dMax_pos]
  have htan : |tangent θ z| ≤ normal θ z := by
    rw [abs_le] at hb ⊢
    constructor <;> linarith [ht.1, T.dMax_pos]
  have he' : box z = normal θ z := by
    rw [ha, abs_of_nonneg ((abs_nonneg _).trans htan), max_eq_left htan]
  exact ⟨he', he' ▸ hl, hheight⟩

/-- Geometric interior of the buffered graph. In particular an edge
clipping a reflex inner corner need not belong to it. -/
def Buffered (T : PeriodicTriangulation) (ε M : ℝ) (z : ℂ) : Prop :=
  0 < z.im ∧ M/2 + 4*T.dMax + ε < box z ∧ box z < outer T ε M

/-- Geometric inputs for a counterclockwise-oriented outer face. The
visibility rule is only for edges whose *entire* segment is buffered.
`order` compares actual boundary intersections to the foot of the tip.
The tip itself can have several exit edges. -/
structure SideOrder (T : PeriodicTriangulation) (tip : T.V) (θ ε η M : ℝ)
    (S : Set T.V) (C : List T.V) : Prop where
  visible : ∀ v ∈ C, v ∈ S
  inside : ∀ v ∈ S, Buffered T ε M (T.pos v)
  generic : ∀ v : T.V, (∃ w, T.G.Adj v w) → 0 < (T.pos v).im → box (T.pos v) ≠ outer T ε M
  separate : ∀ {u v}, T.G.Adj u v →
    (∀ z ∈ closedSeg (T.pos u) (T.pos v), Buffered T ε M z) →
    u ∉ S → v ∈ S → v ∈ C
  order : ∃ p : ℂ, ‖p - T.pos tip‖ ≤ T.dMax ∧ box p = outer T ε M ∧
    ∀ {u v}, T.G.Adj u v → Buffered T ε M (T.pos u) →
      0 < (T.pos v).im → outer T ε M < box (T.pos v) →
      ∀ z ∈ closedSeg (T.pos u) (T.pos v), box z = outer T ε M →
      ‖z - T.pos tip‖ ≤ 2*rad η M (1/4) →
      (u ∈ S → u ≠ tip → tangent θ z ≤ tangent θ p) ∧
      (u ∉ S → tangent θ p ≤ tangent θ z)

private theorem near_add {z w : ℂ} (h : Scales s L η M n)
    (hR : HasUniformEuclideanRSW T p s L f)
    (hz : ‖z - x‖ < 0.9 * rad η M (1/4)) (hw : ‖z - w‖ ≤ T.dMax) :
    ‖w - x‖ ≤ 2*rad η M (1/4) := by
  have hi := norm_sub_le (z-x) (z-w)
  rw [sub_sub_sub_cancel_left] at hi
  linarith [mesh_rad h hR (by norm_num : (1/4 : ℝ) ≤ 1), T.dMax_pos]

private theorem normal_convex {z w y : ℂ} (hz : normal θ z < R) (hw : normal θ w < R)
    (hy : y ∈ closedSeg z w) : normal θ y < R := by
  obtain ⟨t, ht, hu, rfl⟩ := hy
  have he : normal θ (((1-t : ℝ) : ℂ) * z + (t : ℂ) * w) =
      (1-t)*normal θ z + t*normal θ w := by
    unfold normal
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [he]
  rcases le_or_gt t 0 with h | h
  · rw [le_antisymm h ht]
    simpa
  · linarith [mul_lt_mul_of_pos_left hw h,
      mul_le_mul_of_nonneg_left hz.le (sub_nonneg.mpr hu)]

theorem SideOrder.screen {tip : T.V} (D : SideOrder T tip θ ε η M S C)
    (P : Patch T (T.pos tip) θ ε η M)
    (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f) :
    Screen T (T.pos tip) θ (outer T ε M) (0.9 * rad η M (1/4)) S C := by
  let x := T.pos tip
  have hp := h.rad_pos (1/8)
  have hr := h.rad_pos (1/4)
  have hbuf (v : T.V) (hv' : ∃ w, T.G.Adj v w) (hv : ‖T.pos v - x‖ ≤ 2*rad η M (1/4))
      (hi : normal θ (T.pos v) ≤ outer T ε M) : Buffered T ε M (T.pos v) := by
    obtain ⟨he, hl, hu⟩ := P.face _ hv
    have ha : 0 < (T.pos v).im := by linarith
    exact ⟨ha, hl, lt_of_le_of_ne (he.le.trans hi) (D.generic v hv' ha)⟩
  refine ⟨P.tip, D.visible,
    fun v hv => (P.frame.le _).trans (D.inside v hv).2.2.le, ?_, ?_⟩
  · intro u v hadj hu h₁ h₂ h₃
    refine D.separate hadj ?_ h₂ h₃
    intro z hz
    obtain ⟨he, hl, hy⟩ := P.face z (near_add h hR hu (edge_bound hadj hz).1)
    have ha := hbuf u ⟨_, hadj⟩ (by unfold x; linarith) h₁
    exact ⟨by linarith, hl, he.trans_lt (normal_convex
      ((P.frame.le _).trans_lt ha.2.2)
      ((P.frame.le _).trans_lt (D.inside v h₃).2.2) hz)⟩
  · intro u v hadj hv hu hv'
    have hi := hbuf u ⟨_, hadj⟩ (near_add h hR hv (T.edge_dist_le_dMax hadj.symm)) hu
    have hoj := P.face (T.pos v) (by linarith)
    have ho : outer T ε M < box (T.pos v) := hv'.trans_le (P.frame.le _)
    obtain ⟨p₀, h₀, _, horder⟩ := D.order
    obtain ⟨z, hz, he, _⟩ := normal_hit (x := x) (r := 2*rad η M (1/4)) hu hv'.le
      (((coord_bounds θ _).2.1).trans (near_add h hR hv (T.edge_dist_le_dMax hadj.symm)))
      (((coord_bounds θ _).2.1).trans (by unfold x; linarith))
    have hdist := edge_bound hadj hz
    have hnear := near_add h hR hv hdist.2
    have hord := horder hadj hi (by linarith [hoj.2.2]) ho z hz
      ((P.face _ hnear).1.trans he) hnear
    have ha := abs_le.mp ((coord_bounds θ _).2.1.trans h₀)
    have hb := abs_le.mp ((coord_bounds θ _).2.1.trans hdist.2)
    rw [tangent_sub] at ha hb ⊢
    constructor
    · intro hs
      by_cases he : u = tip
      · subst u
        have hc := abs_le.mp ((coord_bounds θ _).2.1.trans (T.edge_dist_le_dMax hadj.symm))
        rw [tangent_sub] at hc
        linarith [T.dMax_pos]
      · linarith [hord.1 hs he]
    · intro hs
      linarith [hord.2 hs]

/-- The two side rules for a full cut, stated in the original square.
The exit rule aligns the right-hand arc at the common tip. -/
structure FullSide (T : PeriodicTriangulation) (ε M : ℝ)
    (S : Set T.V) (A : List T.V) (U : Set T.V) : Prop where
  inside : ∀ u ∈ U, box (T.pos u) ≤ outer T ε M
  barrier : ∀ {u v}, u ∈ U → T.G.Adj u v → Buffered T ε M (T.pos v) → v ∉ A → v ∈ U
  exit : ∀ {u v}, u ∈ U → T.G.Adj u v → Buffered T ε M (T.pos u) →
    0 < (T.pos v).im → outer T ε M < box (T.pos v) → u ∈ S

theorem FullSide.bank {tip : T.V} (B : FullSide T ε M S A U)
    (D : SideOrder T tip θ ε η M S C) (P : Patch T (T.pos tip) θ ε η M)
    (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f) :
    Bank T (T.pos tip) θ (outer T ε M) (0.9 * rad η M (3/4)) S A U := by
  have hr := h.rad_mono (by norm_num : (1/4 : ℝ) ≤ 3/4)
  have hi := h.rad_pos (1/8)
  have hx := h.rad_pos (1/4)
  have buf (u : T.V) (hu' : ∃ w, T.G.Adj u w) (hu : ‖T.pos u - T.pos tip‖ < 0.9 * rad η M (3/4))
      (hn : normal θ (T.pos u) ≤ outer T ε M) : Buffered T ε M (T.pos u) := by
    obtain ⟨he, hl, hy⟩ := P.face (T.pos u) (by linarith)
    have hp : 0 < (T.pos u).im := by linarith
    exact ⟨hp, hl, lt_of_le_of_ne (he.le.trans hn) (D.generic u hu' hp)⟩
  refine ⟨fun u hu => (P.frame.le _).trans (B.inside u hu),
    fun hu e hv hn => B.barrier hu e (buf _ ⟨_, e.symm⟩ hv hn), ?_⟩
  intro u v hu hadj h₁ h₂
  have h₃ := buf u ⟨_, hadj⟩ h₁ ((P.frame.le _).trans (B.inside u hu))
  have h₄ := P.face (T.pos v) (near_add h hR (by linarith : ‖T.pos u - T.pos tip‖ <
    0.9 * rad η M (1/4)) (T.edge_dist_le_dMax hadj))
  exact B.exit hu hadj h₃ (by linarith [h₄.2.2]) (h₂.trans_le (P.frame.le _))

/-- A single local orientation at the splice suffices. Starting at the
old predecessor of the junction, follow the discarded arc backwards.
Simplicity and the open-prefix avoidance keep it off the new cut. -/
theorem FullSide.discarded (B : FullSide T ε M S A U) {pre old tail : List T.V}
    (hC : C = old ++ tail) (hA : A = pre ++ tail)
    (hs : C.Nodup) (hw : IsVertexWalk T.G C)
    (hi : ∀ v ∈ C, Buffered T ε M (T.pos v)) (hd : pre.Disjoint C)
    (hturn : ∀ v ∈ old.getLast?, v ∈ U) : ∀ v ∈ old, v ∈ U := by
  have hp : old <+: C := ⟨tail, hC.symm⟩
  have hsep : old.Disjoint tail := by
    rw [hC] at hs
    exact hs.disjoint
  have hfree (v) (hv : v ∈ old) : v ∉ A := by
    rw [hA]
    exact fun ha => (List.mem_append.mp ha).elim
      (fun h' => hd h' (hp.subset hv)) (hsep hv)
  have hc : C.IsChain T.G.Adj := by rw [List.isChain_iff_getElem]; exact hw
  have hr : old.reverse.IsChain T.G.Adj :=
    List.isChain_reverse.mpr ((hc.prefix hp).imp fun _ _ h => h.symm)
  have hm : old.reverse.IsChain (fun u v => u ∈ U → v ∈ U) := by
    refine hr.imp_of_mem_imp ?_
    intro u v _ hv e hu
    have hv' := List.mem_reverse.mp hv
    exact B.barrier hu e (hi _ (hp.subset hv')) (hfree v hv')
  have h' : ∀ v ∈ old.reverse, v ∈ U := by
    refine hm.induction _ _ (fun _ _ he h => he h) ?_
    intro hn
    apply hturn
    rw [← List.head?_reverse, List.head?_eq_some_head hn]
    rfl
  exact fun v hv => h' v (List.mem_reverse.mpr hv)

/-- A start anywhere up to the original inner radius is far enough for
the no-return argument, independently of the intermediate excursions. -/
theorem far_of_start (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ≤ T.dMax) (ht : nearOuter T ε M x)
    (hv : box (T.pos v) ≤ M/2 + 2*T.dMax) :
    0.9 * rad η M (1/4) ≤ ‖T.pos v - x‖ := by
  have hx := ht.1
  unfold outer at hx
  have hl := box_le x (T.pos v)
  rw [norm_sub_rev] at hl
  linarith [h.rad_small (by norm_num : (1/16 : ℝ) ≤ 1/4), (h.mesh hR).2, T.dMax_pos]

/-! ## Simultaneous application after backward rerouting -/

/-- Data for a single splice at the first hit, before applying the third
circuit. The only turn information is at the vertex immediately preceding
the hit on the selected crossing. In particular this does not say where on
either list the new contact will occur. -/
structure Junction (T : PeriodicTriangulation) (C A : List T.V) (U : Set T.V) : Prop where
  simple : C.Nodup
  walk : IsVertexWalk T.G C
  split : ∃ pre old tail, C = old ++ tail ∧ A = pre ++ tail ∧ pre ≠ [] ∧
    pre.Disjoint C ∧ ∀ v ∈ old.getLast?, v ∈ U

/-- The input arm runs to the buffered face and starts well inside it. -/
structure Incoming (T : PeriodicTriangulation) (ω : T.V → Bool) (c : Bool)
    (ε M : ℝ) (A : List T.V) : Prop where
  simple : A.Nodup
  walk : IsVertexWalk T.G A
  color : ∀ v ∈ A, ω v = c
  inside : ∀ v ∈ A, box (T.pos v) ≤ outer T ε M
  start : ∃ v ∈ A.head?, box (T.pos v) ≤ M/2 + 2*T.dMax

/-- From a local turn to the actual contact on the common terminal arc. -/
theorem Gate.at_junction (g : Gate t C θ (outer T ε M) η M ω)
    (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ∈ Set.Icc 0 T.dMax) (ht : nearOuter T ε M (T.pos t.site))
    (hg : ω ∈ t.guarded η M) (P : Patch T (T.pos t.site) θ ε η M)
    (D : SideOrder T t.site θ ε η M t.seen C)
    (B : FullSide T ε M t.seen A U) (J : Junction T C A U)
    (I : Incoming T ω t.color ε M A) :
    g.z ∈ A ∧ g.q.support.Disjoint A ∧ ∀ j ∈ g.q.support, j ∉ U := by
  obtain ⟨pre, old, tail, hC, hA, hne, hd, hturn⟩ := J.split
  have hp : pre <+: A := ⟨tail, hA.symm⟩
  have hold := B.discarded hC hA J.simple J.walk
    (fun j hj => D.inside j (D.visible j hj)) hd hturn
  obtain ⟨v, hv, hbase⟩ := I.start
  have hv' : v ∈ pre := by
    apply List.mem_of_mem_head?
    rw [hA] at hv
    cases pre with
    | nil => contradiction
    | cons => exact hv
  have hw : A.IsChain T.G.Adj := by rw [List.isChain_iff_getElem]; exact I.walk
  have hle : outer T ε M ≤ M := by unfold outer; linarith [he.1, T.dMax_pos]
  obtain ⟨hz, hdis, hleft⟩ := g.retained h hle (D.screen P h hR) hg (B.bank D P h hR)
    hC hA (fun i hi => (hw.prefix hp).getElem i hi)
    (fun j hj => I.color j (hp.subset hj))
    (fun j hj => (P.frame.le _).trans (I.inside j (hp.subset hj))) hd hv'
    (far_of_start h hR he.2 ht hbase) hold
  exact ⟨hA.symm ▸ List.mem_append_right _ hz, hdis, hleft⟩

/-- All assumptions about the other arms are before landing. In the
paper `right` is (I1), `free` follows from (I0), and `turn` is the local
orientation at the splice. -/
structure Layout {m : ℕ} (T : PeriodicTriangulation) (ω : T.V → Bool) (ε η M : ℝ)
    (tr : Fin m → Trace T) (cuts arms : Fin m → List T.V)
    (side : Fin m → Set T.V) (angle : Fin m → ℝ) : Prop where
  arm : ∀ i, Incoming T ω (tr i).color ε M (arms i)
  disjoint : ∀ i j, i ≠ j → (arms i).Disjoint (arms j)
  right : ∀ i j, i < j → ∀ v ∈ arms i, v ∈ side j
  free : ∀ i j, i < j → (arms j).Disjoint (cuts i)
  turn : ∀ i, Junction T (cuts i) (arms i) (side i)
  patch : ∀ i, Patch T (T.pos (tr i).site) (angle i) ε η M
  order : ∀ i, SideOrder T (tr i).site (angle i) ε η M (tr i).seen (cuts i)
  bank : ∀ i, FullSide T ε M (tr i).seen (arms i) (side i)

variable {m : ℕ} {tr : Fin m → Trace T} {cuts arms : Fin m → List T.V}
  {side : Fin m → Set T.V} {angle : Fin m → ℝ}

/-- The data of a simultaneous extension include the actual gates. Each
extension is a prefix through its gate contact followed by that gate's
whole simple walk. -/
structure Landings (T : PeriodicTriangulation) (ω : T.V → Bool) (ε η M : ℝ)
    (tr : Fin m → Trace T) (cuts arms : Fin m → List T.V)
    (angle : Fin m → ℝ) where
  gate : ∀ i, Gate (tr i) (cuts i) (angle i) (outer T ε M) η M ω
  paths : Fin m → List T.V
  same : ∀ i, Extended T ω (tr i).color (angle i) η M (T.pos (tr i).site) (arms i) (paths i)
  cut : ∀ i, ∃ pre, pre ++ [(gate i).z] <+: arms i ∧
    paths i = (pre ++ [(gate i).z]) ++ (gate i).q.support
  clear : ∀ i j, (gate i).q.support.Disjoint (arms j)
  disjoint : ∀ i j, i ≠ j → (paths i).Disjoint (paths j)
  ball : ∀ i, ∀ v ∈ (gate i).q.support,
    ‖T.pos v - foot (angle i) M (T.pos (tr i).site)‖ < rad η M (3/4) ∧
    rad η M (1/8) / 2 < (T.pos v).im ∧ M/2 + 4*T.dMax + ε < box (T.pos v)
  projected : ∀ i, box (foot (angle i) M (T.pos (tr i).site)) = M ∧
    rad η M (1/8) / 2 < (foot (angle i) M (T.pos (tr i).site)).im
  marked : ∀ i j, rad η M (1/8) <
    ‖foot (angle i) M (T.pos (tr i).site) - mark M j‖
  spaced : ∀ i j, i ≠ j → rad η M (1/2) <
    ‖foot (angle i) M (T.pos (tr i).site) - foot (angle j) M (T.pos (tr j).site)‖

theorem Layout.landings (G : Layout T ω ε η M tr cuts arms side angle)
    (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ∈ Set.Icc 0 T.dMax)
    (ht : ∀ i, nearOuter T ε M (T.pos (tr i).site))
    (hg : ∀ i, ω ∈ (tr i).guarded η M)
    (hm : ∀ i j, 1.1 * rad η M (1/8) ≤ ‖T.pos (tr i).site - mark (outer T ε M) j‖)
    (hd : ∀ i j, i ≠ j → 1.1 * rad η M (1/2) ≤ ‖T.pos (tr i).site - T.pos (tr j).site‖) :
    Nonempty (Landings T ω ε η M tr cuts arms angle) := by
  classical
  have H (i) := (G.order i).screen (G.patch i) h hR
  let g := fun i => Classical.choice (gate_of_guarded h hR he.2 (H i) (hg i))
  have junc (i) := (g i).at_junction h hR he (ht i) (hg i) (G.patch i)
    (G.order i) (G.bank i) (G.turn i) (G.arm i)
  have clear (i j) : (g i).q.support.Disjoint (arms j) := by
    rcases lt_trichotomy i j with hij | hij | hij
    · obtain ⟨v, hv, hb⟩ := (G.arm j).start
      exact (g i).avoids h (H i) (hg i) (G.arm j).walk (G.arm j).color
        (fun a ha => ((G.patch i).frame.le _).trans ((G.arm j).inside a ha))
        (G.free i j hij) (List.mem_of_mem_head? hv) (far_of_start h hR he.2 (ht i) hb)
    · subst j
      exact (junc i).2.1
    · exact fun v hv hv' => (junc i).2.2 v hv (G.right j i hij v hv')
  have hle : outer T ε M ≤ M := by unfold outer; linarith [he.1, T.dMax_pos]
  choose paths hpaths using fun i => (g i).splice hle (mul_nonneg h.pos.le h.M_pos.le)
    (G.arm i).simple (G.arm i).walk (G.arm i).color (junc i).1 (clear i i)
  refine ⟨⟨g, paths, fun i => (hpaths i).1, fun i => (hpaths i).2.1, clear, ?_, ?_, ?_,
    fun i j => foot_marks h hR he (H i) j (hm i j),
    fun i j hij => feet_separated h hR he (H i) (H j) (hd i j hij)⟩⟩
  · intro i j hij v hi hj
    rcases (hpaths i).2.2 v hi with hi' | hi' <;> rcases (hpaths j).2.2 v hj with hj' | hj'
    · exact G.disjoint i j hij hi' hj'
    · exact clear j i hj' hi'
    · exact clear i j hi' hj'
    · exact (g i).disjoint (g j) h (hd i j hij) hi' hj'
  · intro i v hv
    have hdist := ((g i).radius _ hv).2
    obtain ⟨_, hl, hy⟩ := (G.patch i).face (T.pos v) (by
      linarith [h.rad_mono (by norm_num : (1/4 : ℝ) ≤ 3/4), h.rad_pos (1/4)])
    exact ⟨(g i).in_ball h hR he (H i) v hv, hy, hl⟩
  · intro i
    refine ⟨foot_box (G.patch i).frame (ht i).2, ?_⟩
    exact ((G.patch i).face _ ((H i).foot_near he |>.trans
      (by linarith [mesh_rad h hR (by norm_num : (1/4 : ℝ) ≤ 1), T.dMax_pos]))).2.2

variable {k count : ℕ} {F : Family T.V n} {run : History n k} {N : ℝ}

/-- The direction of the patch can be chosen after observing the tip.
The upper buffered bound is needed since `Fits.near` only gives the upper
bound by the *unbuffered* size. -/
theorem trial_patch {l : ℕ} (fit : Fits T N ε F)
    (h : Scales s L η (2*N) l) (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ∈ Set.Icc 0 T.dMax) (ho : ω ∈ trial T F count N ε η) (hr : F.Run ω run)
    (i : Fin k) (hb : box (T.pos (record T F run i).site) ≤ outer T ε (2*N)) :
    ∃ θ, Patch T (T.pos (record T F run i).site) θ ε η (2*N) := by
  obtain ⟨_, _, hc, _⟩ := fit.crossing _ _ (hr i).1.1
  exact patch_of_marks h hR he (fit.near (run i).1) hb
    (hc _ (F.onPath _)).2.1 (trial_marks fit h hR he ho hr i)

/-- Apply to an increasing subsequence of the actual successful run.
Uniform over the number of arms and over the incoming paths. -/
theorem landings_of_trial {l : ℕ} (fit : Fits T N ε F)
    (h : Scales s L η (2*N) l) (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ∈ Set.Icc 0 T.dMax) (ho : ω ∈ trial T F count N ε η)
    (hr : F.Run ω run) (hk : k ≤ count)
    {index : Fin m → Fin k} (hidx : StrictMono index)
    (G : Layout T ω ε η (2*N) (fun i => record T F run (index i))
      (fun i => F.path (run (index i)).1) arms side angle) :
    Nonempty (Landings T ω ε η (2*N) (fun i => record T F run (index i))
      (fun i => F.path (run (index i)).1) arms angle) :=
  G.landings h hR he (fun i => fit.near (run (index i)).1)
    (fun i => guarded ho hr hk (index i)) (fun i => trial_marks fit h hR he ho hr (index i))
    (fun _ _ hij => tip_clearance fit h hR he.2 ho hr hk (hidx.injective.ne hij.symm))

/-- For a sweep with nested revealed regions, only the current one
needs to be labelled geometrically. -/
theorem seen_current (i : Fin k)
    (hnest : ∀ j ≤ i, F.seen (run j).1 ⊆ F.seen (run i).1) :
    (record T F run i).seen = F.seen (run i).1 := by
  ext v
  rw [mem_seen]
  exact ⟨fun ⟨j, hj, h⟩ => hnest j hj h, fun h => ⟨i, le_rfl, h⟩⟩

/-- The actual crossing used by the extended list is a suffix of that
list. Restricting the colours off the list has no effect. -/
theorem Extended.crossing {l : List T.V} (e : Extended T ω c θ η M x A l)
    (hη : 0 ≤ η*M) {σ : T.V → Bool} (he : ∀ v ∈ l, σ v = ω v) :
    HasColorCrossing T c
      (rotatedRect θ (center θ η M x) (η*M) (2*rad η M (3/4)))
      (rectLeftSide θ (center θ η M x) (η*M) (2*rad η M (3/4)))
      (rectRightSide θ (center θ η M x) (η*M) (2*rad η M (3/4))) σ := by
  obtain ⟨w, hw, ha⟩ := e.landing
  have hc : l.IsChain T.G.Adj := by rw [List.isChain_iff_getElem]; exact e.walk
  exact ha.crossing (fun i hi => (hc.suffix hw).getElem i hi)
    (fun v hv => (he _ (hw.subset hv)).trans (e.color _ (hw.subset hv))) hη

/-! ## Actual boundary intersections

The centre of the inner face of the box is the orthogonal projection.
The crossing of that face by the gate occurs elsewhere. In fact the
inner radius of the third annulus gives a strict lower bound on the
distance to the centre. Both points enjoy the required clearances. -/

theorem Patch.landing_box (P : Patch T x θ ε η M)
    (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ∈ Set.Icc 0 T.dMax) (H : Screen T x θ (outer T ε M) b S C)
    {z : ℂ} (hz : z ∈ rotatedRect θ (center θ η M x) (η*M) (2*rad η M (3/4))) :
    M ≤ box z ∧ box z ≤ M + η*M ∧ rad η M (1/8) / 2 < z.im := by
  have hd := norm_add_le (z - foot θ M x) (foot θ M x - x)
  rw [sub_add_sub_cancel] at hd
  have hnear : ‖z-x‖ ≤ 2*rad η M (1/4) := by
    linarith [box_near h hz, H.foot_near he, mesh_rad h hR (by norm_num : (1/4 : ℝ) ≤ 1),
      rad_gap h (by norm_num : (1/4 : ℝ) + 1/32 ≤ 3/4), T.dMax_pos]
  obtain ⟨heq, _, hheight⟩ := P.face z hnear
  have hn : |normal θ (z - center θ η M x)| ≤ η*M / 2 := hz.1
  rw [normal_sub, (center_coord _ _ _ _).1, abs_le] at hn
  exact ⟨by linarith, by linarith, hheight⟩

/-- A specified first edge of an actual landing suffix. -/
structure FaceHit (T : PeriodicTriangulation) (θ η M : ℝ) (x z : ℂ) (l : List T.V) : Prop where
  edge : ∃ w, w <:+ l ∧ Across T θ η M x w ∧
    ∃ hl : 2 ≤ w.length, z ∈ closedSeg (T.pos w[0]) (T.pos w[1])
  face : normal θ z = M
  boundary : box z = M
  height : rad η M (1/8) / 2 < z.im
  near : ‖z - x‖ < rad η M (3/4)
  ball : ‖z - foot θ M x‖ < rad η M (3/4)
  offset : 4*η*M < ‖z - foot θ M x‖

theorem Gate.face_hit (g : Gate t C θ (outer T ε M) η M ω)
    (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ∈ Set.Icc 0 T.dMax) (P : Patch T (T.pos t.site) θ ε η M)
    (H : Screen T (T.pos t.site) θ (outer T ε M) b t.seen C) :
    ∃ z, FaceHit T θ η M (T.pos t.site) z g.q.support := by
  have hd := T.dMax_pos
  have hm := (h.mesh hR).1
  obtain ⟨w, hw, ha⟩ := g.across (by unfold outer; linarith [he.1]) (by linarith)
  have ha' := ha
  obtain ⟨hl, h₀, h₁, ht, hi⟩ := ha'
  have hleft : M ≤ normal θ (T.pos w[1]) := by
    by_cases h' : 1 + 1 < w.length
    · exact (hi 1 (by norm_num) h').1.le
    rw [show w[1] = w[w.length-1] by congr 1; omega]
    linarith
  obtain ⟨z, hz, heq, _⟩ := normal_hit h₀ hleft
    (ht _ (List.getElem_mem _)).le (ht _ (List.getElem_mem _)).le
  have hc : g.q.support.IsChain T.G.Adj := by
    rw [List.isChain_iff_getElem]; exact isVertexWalk_of_walk _
  have hb := (edge_bound (T := T) ((hc.suffix hw).getElem 0 (by omega)) hz).1
  have hr := g.radius w[0] (hw.subset (List.getElem_mem _))
  let x := T.pos t.site
  have h₃ := norm_sub_le (T.pos w[0] - x) (T.pos w[0] - z)
  rw [sub_sub_sub_cancel_left] at h₃
  have h₄ := norm_add_le (T.pos w[0] - z) (z - x)
  rw [sub_add_sub_cancel] at h₄
  have hmesh := mesh_rad h hR (by norm_num : (3/4 : ℝ) ≤ 1)
  have hrad : ‖z-x‖ < rad η M (3/4) := by unfold x at *; linarith [hr.2]
  obtain ⟨hbox, _, hheight⟩ := P.face z (hrad.le.trans (by
    linarith [h.rad_mono (by norm_num : (1/4 : ℝ) ≤ 3/4), h.rad_pos (1/4)]))
  have hfoot : ‖foot θ M x - x‖ ≤ 6*T.dMax := H.foot_near he
  have h₅ := norm_sub_le (z - x) (foot θ M x - x)
  have h₆ := norm_add_le (z - foot θ M x) (foot θ M x - x)
  rw [sub_sub_sub_cancel_right] at h₅
  rw [sub_add_sub_cancel] at h₆
  refine ⟨z, ⟨w, hw, ha, hl, hz⟩, heq, hbox.trans heq, hheight, hrad, ?_, ?_⟩
  · unfold x at *
    linarith [hr.2]
  · unfold x at *
    linarith [hr.1]

private theorem gap64 (h : Scales s L η M n) :
    rad η M (3/4) ≤ rad η M (1/2) / 64 := by
  linarith [rad_gap h (by norm_num : (1/2 : ℝ) + 1/32 ≤ 5/8),
    rad_gap h (by norm_num : (5/8 : ℝ) + 1/32 ≤ 3/4)]

theorem FaceHit.separated {y z w : ℂ} {φ : ℝ} {l l' : List T.V}
    (a : FaceHit T θ η M x z l) (b : FaceHit T φ η M y w l')
    (h : Scales s L η M n) (hd : 1.1 * rad η M (1/2) ≤ ‖x-y‖) :
    rad η M (1/2) < ‖z-w‖ := by
  have hh := distance_chain x z w y
  rw [norm_sub_rev x z] at hh
  linarith [a.near, b.near, gap64 h, h.rad_pos (1/2)]

theorem FaceHit.marked {z : ℂ} {l : List T.V}
    (a : FaceHit T θ η M x z l) (h : Scales s L η M n)
    (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ∈ Set.Icc 0 T.dMax) (i : Bool × Bool)
    (hi : 1.1 * rad η M (1/8) ≤ ‖x - mark (outer T ε M) i‖) :
    rad η M (1/8) < ‖z - mark M i‖ := by
  have hd := T.dMax_pos
  have hm := mark_shift T M he i
  have hh := distance_chain x z (mark M i) (mark (outer T ε M) i)
  rw [norm_sub_rev x z] at hh
  linarith [a.near, gap64 h, h.rad_mono (by norm_num : (1/8 : ℝ) ≤ 1/2),
    mesh_rad h hR (by norm_num : (1/8 : ℝ) ≤ 1)]

/-! ## Recentering the box at the actual hit

The full disk bound alone would lose a factor of two under recentering.
Every vertex of the final suffix, even the one just before crossing the
face, is exterior to the buffered square. The one-sided tangent bound
therefore applies on the entire suffix.
-/

private theorem Gate.overshoot (g : Gate t C θ R η M ω) (hR : R ≤ M) (hη : 0 ≤ η*M)
    (v) (hv : v ∈ g.q.support) : normal θ (T.pos v) ≤ M + η*M + T.dMax := by
  by_cases hh : M + η*M < normal θ (T.pos v)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    cases i with
    | zero =>
      have h₀ : g.q.support[0] = g.d := by simp
      rw [h₀] at hh
      linarith [g.start]
    | succ i =>
      have he := isVertexWalk_of_walk g.q i hi
      have hn : normal θ (T.pos g.q.support[i]) ≤ M + η*M := by
        by_contra! h'
        exact he.ne ((g.first _ (List.getElem_mem _) h').trans
          (g.first _ (List.getElem_mem _) hh).symm)
      exact (normal_edge he.symm θ).trans (by linarith)
  · linarith [T.dMax_pos]

private theorem Gate.recenter (g : Gate t C θ (outer T ε M) η M ω)
    (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (he : 0 ≤ ε) {w : List T.V} {z : ℂ} (hw : w <:+ g.q.support)
    (ha : Across T θ η M (T.pos t.site) w)
    (hl : 2 ≤ w.length) (hz : z ∈ closedSeg (T.pos w[0]) (T.pos w[1]))
    (hn : normal θ z = M) :
    Across T θ η M z w ∧ ∀ v ∈ w, ‖T.pos v - z‖ < rad η M (3/4) := by
  have hd := T.dMax_pos
  have hm := (h.mesh hR).1
  have hc : g.q.support.IsChain T.G.Adj := by
    rw [List.isChain_iff_getElem]; exact isVertexWalk_of_walk _
  have hb := (edge_bound (T := T) ((hc.suffix hw).getElem 0 (by omega)) hz).1
  obtain ⟨_, h₀, h₁, _, hi⟩ := ha
  have hlow (v) (hv : v ∈ w) : M-T.dMax ≤ normal θ (T.pos v) := by
    obtain ⟨i, hlen, rfl⟩ := List.getElem_of_mem hv
    by_cases hi₀ : i = 0
    · subst i
      have hdist := abs_le.mp ((coord_bounds θ _).1.trans hb)
      rw [normal_sub, hn] at hdist
      linarith
    by_cases hi' : i+1 < w.length
    · linarith [(hi _ (by omega : 0 < i) hi').1]
    rw [show w[i] = w[w.length-1] by congr 1; omega]
    linarith
  have bounds (v) (hv : v ∈ w) :
      -T.dMax ≤ tangent θ (T.pos v) - tangent θ (T.pos t.site) ∧
      tangent θ (T.pos v) - tangent θ (T.pos t.site) ≤ 0.9*rad η M (3/4) := by
    rw [← tangent_sub]
    exact ⟨g.left _ (hw.subset hv) (by unfold outer; linarith [hlow v hv]),
      (le_abs_self _).trans (((coord_bounds θ _).2.1).trans (g.radius v (hw.subset hv)).2.le)⟩
  have hshift := abs_le.mp ((coord_bounds θ _).2.1.trans hb)
  rw [tangent_sub] at hshift
  have hfirst := bounds w[0] (List.getElem_mem _)
  have hmesh := mesh_rad h hR (by norm_num : (3/4 : ℝ) ≤ 1)
  have hthick : η*M ≤ rad η M (3/4) / 64 := by
    have h' := rad_gap h (by norm_num : (7/8 : ℝ) + 1/32 ≤ 1)
    rw [show rad η M 1 = η*M by rw [rad, Real.rpow_one]] at h'
    linarith [rad_gap h (by norm_num : (3/4 : ℝ) + 1/32 ≤ 7/8)]
  have ball (v) (hv : v ∈ w) : ‖T.pos v - z‖ < rad η M (3/4) := by
    have ht : |tangent θ (T.pos v - z)| ≤ 0.9*rad η M (3/4) + 2*T.dMax := by
      rw [tangent_sub, abs_le]
      constructor <;> linarith [bounds v hv]
    have hy : |normal θ (T.pos v - z)| ≤ η*M + T.dMax := by
      rw [normal_sub, hn, abs_le]
      constructor
      · linarith [hlow v hv]
      · linarith [g.overshoot (by unfold outer; linarith) (by linarith) v (hw.subset hv)]
    linarith [(coord_bounds θ (T.pos v-z)).2.2]
  exact ⟨⟨hl, h₀, h₁, fun v hv => (coord_bounds θ _).2.1.trans_lt (ball v hv), hi⟩, ball⟩

theorem foot_fixed {z : ℂ} (hz : normal θ z = M) : foot θ M z = z := by
  simp [foot, hz, turn]

/-- The actual boundary point is a valid centre for the box with the
*same* η. This includes a connected suffix lying in the re-centred ball. -/
structure Actual (T : PeriodicTriangulation) (θ η M : ℝ) (x z : ℂ) (l : List T.V) : Prop
    extends FaceHit T θ η M x z l where
  suffix : ∃ w, w <:+ l ∧ Across T θ η M z w ∧
    (∀ v ∈ w, ‖T.pos v - z‖ < rad η M (3/4)) ∧
    ∃ hl : 2 ≤ w.length, z ∈ closedSeg (T.pos w[0]) (T.pos w[1])

theorem Gate.actual (g : Gate t C θ (outer T ε M) η M ω)
    (h : Scales s L η M n) (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ∈ Set.Icc 0 T.dMax) (P : Patch T (T.pos t.site) θ ε η M)
    (H : Screen T (T.pos t.site) θ (outer T ε M) b t.seen C) :
    ∃ z, Actual T θ η M (T.pos t.site) z g.q.support := by
  obtain ⟨z, hz⟩ := g.face_hit h hR he P H
  obtain ⟨w, hw, ha, hl, he'⟩ := hz.edge
  obtain ⟨hw', hb⟩ := g.recenter h hR he.1 hw ha hl he' hz.face
  exact ⟨z, hz, w, hw, hw', hb, hl, he'⟩

theorem Actual.of_suffix {l w : List T.V} {z : ℂ}
    (a : Actual T θ η M x z w) (hw : w <:+ l) : Actual T θ η M x z l := by
  obtain ⟨v, hv, ha⟩ := a.edge
  obtain ⟨u, hu, hb⟩ := a.suffix
  exact ⟨⟨⟨v, hv.trans hw, ha⟩, a.face, a.boundary, a.height, a.near, a.ball, a.offset⟩,
    u, hu.trans hw, hb⟩

/-! ## Interface to the backward sweep

The remaining inputs below are uncoloured. They do not mention the
realised history, a protected annulus, the new contact, or an extension.
The right-predecessor conclusion at a chosen splice will use *both* the
local order of incident edges and the priority argument in
`Drawing.right_contact_hit`.
-/

open ArmSweep.Reroute

variable {D : Domain T.V} {drawing : Drawing D F} {start : Fin m → T.V}
  {place : Placement drawing start}

/-- Identification of the two abstract graphs and the buffered cut sides
with the planar drawing. `outerOrder` is local to one face. It is void
when that face misses the tip. -/
structure Geometry (T : PeriodicTriangulation) (ε M : ℝ) {D : Domain T.V}
    {F : Family T.V n} (drawing : Drawing D F) : Prop where
  ambient : D.G ≤ T.G
  region : ∀ v ∈ D.region, box (T.pos v) ≤ outer T ε M
  /-- Only vertices incident to an edge participate in the finite sweep. -/
  belt : ∀ v, v ∈ D.belt ↔ Buffered T ε M (T.pos v) ∧ ∃ w, T.G.Adj v w
  interior : ∀ {u v}, T.G.Adj u v →
    (∀ z ∈ closedSeg (T.pos u) (T.pos v), Buffered T ε M z) → D.H.Adj u v
  back : ∀ {u v}, u ∈ D.region → v ∈ D.belt → T.G.Adj u v → D.G.Adj u v
  outside : ∀ {u v}, u ∈ D.belt → T.G.Adj u v → 0 < (T.pos v).im →
    outer T ε M < box (T.pos v) → u ∈ D.outer
  generic : ∀ v, (∃ w, T.G.Adj v w) → 0 < (T.pos v).im → box (T.pos v) ≠ outer T ε M
  seen : ∀ i v, v ∈ F.seen i ↔ v ∈ drawing.right i ∨ v ∈ F.path i
  nested : ∀ i j, i < j → (F.path i).Disjoint (F.path j) → F.seen i ⊆ F.seen j
  outerOrder : ∀ i θ, Aligned θ → normal θ (T.pos (F.tip i)) = box (T.pos (F.tip i)) →
    ∃ p : ℂ, ‖p - T.pos (F.tip i)‖ ≤ T.dMax ∧ box p = outer T ε M ∧
      ∀ {u v}, u ∈ D.outer → u ≠ F.tip i → T.G.Adj u v →
        0 < (T.pos v).im → outer T ε M < box (T.pos v) →
        ∀ z ∈ closedSeg (T.pos u) (T.pos v), box z = outer T ε M →
        normal θ z = outer T ε M →
        (u ∈ drawing.right i → tangent θ z ≤ tangent θ p) ∧
        (u ∉ drawing.right i → tangent θ p ≤ tangent θ z)

/-- At a common terminal arc, if the incoming edge comes from the left
of the buffered path, the old incoming edge lies on the right of the
full cut. This is just the local cyclic order at the junction. -/
def TurnOrder (place : Placement drawing start) : Prop :=
  ∀ {j : Fin m} {i : Fin n} {p q r : List T.V} {y z x : T.V},
    Full D (start j) ((p ++ [y]) ++ x :: r) →
    F.path i = (q ++ [z]) ++ x :: r → D.H.Adj y x →
    y ∉ F.path i → y ∉ drawing.right i →
    z ∈ place.right ((p ++ [y]) ++ x :: r)

theorem Geometry.seen_run (G : Geometry T ε M drawing)
    (hr : F.Run ω run) (i : Fin k) :
    (record T F run i).seen = F.seen (run i).1 := by
  refine seen_current _ ?_
  intro j hj
  rcases hj.eq_or_lt with h | h
  · subst j
    exact fun _ hv => hv
  · exact G.nested _ _ (hr.ordered h) (fun _ hv => hr.disjoint _ _ h.ne _ hv)

theorem Geometry.sideOrder (G : Geometry T ε M drawing)
    (hr : F.Run ω run) (i : Fin k) (h : Scales s L η M count)
    (P : Patch T (T.pos (record T F run i).site) θ ε η M) :
    SideOrder T (record T F run i).site θ ε η M
      (record T F run i).seen (F.path (run i).1) := by
  let j := (run i).1
  let x := T.pos (F.tip j)
  rw [G.seen_run hr i, record_site]
  have hp := drawing.proper j
  have hx : normal θ x = box x := ((P.face x (by
    change ‖x-x‖ ≤ _
    rw [sub_self, norm_zero]; linarith [h.rad_pos (1/4)])).1).symm
  refine ⟨F.visible j, ?_, G.generic, ?_, ?_⟩
  · intro v hv
    exact ((G.belt v).mp (((G.seen j v).mp hv).elim
      (fun h' => drawing.buffered j h') (hp.inside v))).1
  · intro u v hadj hint hu hv
    rcases (G.seen j v).mp hv with hb | hb
    · exact (hu ((G.seen j u).mpr (drawing.barrier j (G.interior hadj hint) hb))).elim
    · exact hb
  · obtain ⟨p, hp', houter, hord⟩ := G.outerOrder j θ P.frame hx
    refine ⟨p, hp', houter, ?_⟩
    intro u v hadj hu hv ho z hz hbox hnear
    have hub := (G.belt u).mpr ⟨hu, _, hadj⟩
    have hu' := G.outside hub hadj hv ho
    have hz' := (P.face z hnear).1.symm.trans hbox
    constructor
    · intro hs hne
      apply (hord hu' hne hadj hv ho z hz hbox hz').1
      rcases (G.seen j u).mp hs with hb | hb
      · exact hb
      · exact (hne (Option.some.inj ((hp.last u hb hu').symm.trans (drawing.tip j)))).elim
    · intro hs
      have hn : u ≠ F.tip j := fun he => hs (he.symm ▸ F.visible j _ (F.onPath j))
      exact (hord hu' hn hadj hv ho z hz hbox hz').2
        (fun hb => hs ((G.seen j u).mpr (.inl hb)))

theorem Geometry.fullSide (G : Geometry T ε M drawing)
    (hr : F.Run ω run) (i : Fin k) {j : Fin m} (ha : Full D (start j) A)
    (ht : A.getLast? = some (F.tip (run i).1)) :
    FullSide T ε M (record T F run i).seen A (place.right A ∩ D.region) := by
  refine ⟨fun u hu => G.region u hu.2, ?_, ?_⟩
  · intro u v hu hadj hv hne
    have hb := (G.belt v).mpr ⟨hv, _, hadj.symm⟩
    exact ⟨place.barrier ha hu.1 (G.back hu.2 hb hadj) (D.inside hb) hne, D.inside hb⟩
  · intro u v hu hadj hbuf hv ho
    rw [G.seen_run hr i]
    exact (G.seen _ _).mpr (.inl (place.foot ha ht
      (G.outside ((G.belt u).mpr ⟨hbuf, _, hadj⟩) hadj hv ho) hu.1))

variable {word : Fin m → Bool} {original : Fin m → List T.V}
  {index : Fin m → Fin k}

/-- A right-hand arrival at a noninitial vertex would produce an earlier
eligible candidate. At an initial vertex there is no discarded arc. -/
theorem Geometry.junction (G : Geometry T ε M drawing) (hturn : TurnOrder place)
    (hr : F.Run ω run)
    (r : Routes place (fun i => (run i).1) ω word original index arms) (j : Fin m) :
    Junction T (F.path (run (index j)).1) (arms j) (place.right (arms j) ∩ D.region) := by
  let i := (run (index j)).1
  have hc := drawing.proper i
  have hj : (index j).val < limit index j := by
    unfold limit
    split
    · exact r.strict (show j < ⟨j.val+1, by assumption⟩ by exact Nat.lt_succ_self _)
    · exact (index j).isLt
  obtain ⟨pre, x, _, old, tail, _, hC, hA, hpre⟩ := r.splice j
  change F.path i = old ++ x :: tail at hC
  have hd : pre.Disjoint (F.path i) := fun v hv hv' => hpre v hv ⟨index j, hj, hv'⟩
  have hxmem : x ∈ F.path i := by rw [hC]; simp
  have hne : pre ≠ [] := by
    intro he
    have hh := (r.arm j).start
    rw [hA, he, List.nil_append, List.head?_cons] at hh
    exact (r.arm j).outside ((Option.some.inj hh) ▸ hc.inside x hxmem)
  refine ⟨hc.simple, fun b hb => G.ambient (D.sub (hc.walk b hb)),
    pre, old, x :: tail, hC, hA, hne, hd, ?_⟩
  intro z hz
  have hzo : z ∈ old := List.mem_of_mem_getLast? hz
  have hzmem : z ∈ F.path i := by rw [hC]; exact List.mem_append_left _ hzo
  refine ⟨?_, D.inside (hc.inside _ hzmem)⟩
  have hx : x ∉ D.entry := by
    intro hx
    have hh := hc.first x hxmem hx
    have hs := hc.simple
    rw [hC] at hs hh
    have hxo : x ∈ old := by
      cases old with
      | nil => simp at hzo
      | cons => exact List.mem_of_mem_head? hh
    exact hs.disjoint hxo List.mem_cons_self
  obtain ⟨p, y, rfl⟩ : ∃ p y, pre = p ++ [y] := by
    cases hy : pre.getLast? with
    | none => exact (hne (List.getLast?_eq_none_iff.mp hy)).elim
    | some y =>
      obtain ⟨p, hp⟩ := List.getLast?_eq_some_iff.mp hy
      exact ⟨p, y, hp⟩
  have ha := r.arm j
  rw [hA] at ha ⊢
  have he : D.G.Adj y x := by
    have hchain : ((p ++ [y]) ++ x :: tail).IsChain D.G.Adj := by
      rw [List.isChain_iff_getElem]; exact ha.walk
    rw [List.append_assoc, List.singleton_append] at hchain
    exact List.isChain_cons_cons.mp (List.isChain_split.mp hchain).2 |>.1
  have hym : y ∈ p ++ [y] := by simp
  have hybelt := D.back (ha.inside y (List.mem_append_left _ hym)) he
    (hc.inside x hxmem) hx
  have htail : (p ++ [y]).Disjoint (x :: tail) :=
    fun v hv hv' => hd hv (by rw [hC]; exact List.mem_append_right _ hv')
  have hnot : y ∉ drawing.right i := by
    intro hy
    obtain ⟨v, hv, a, ha', hv'⟩ :=
      drawing.right_contact_hit (hr (index j)).1 ha hC htail hx hy
    exact hpre v hv ⟨a, lt_trans ha' hj, hv'⟩
  obtain ⟨q, hq⟩ := List.getLast?_eq_some_iff.mp hz
  rw [hq] at hC
  exact hturn ha.toFull hC hybelt.1 (hd hym) hnot

theorem Geometry.layout (G : Geometry T ε M drawing) (hturn : TurnOrder place)
    (hs : ∀ j, box (T.pos (start j)) ≤ M/2 + 2*T.dMax)
    (hr : F.Run ω run)
    (r : Routes place (fun i => (run i).1) ω word original index arms)
    (h : Scales s L η M count)
    (hp : ∀ j, Patch T (T.pos (record T F run (index j)).site) (angle j) ε η M) :
    Layout T ω ε η M (fun i => record T F run (index i))
      (fun i => F.path (run (index i)).1) arms
      (fun i => place.right (arms i) ∩ D.region) angle := by
  refine ⟨?_, fun i j hij v hv => r.disjoint i j hij v hv, ?_, ?_,
    G.junction hturn hr r, hp, fun i => G.sideOrder hr (index i) h (hp i),
    fun i => G.fullSide hr (index i) (r.arm i).toFull (r.tip i)⟩
  · intro i
    have ha := r.arm i
    have he : (record T F run (index i)).color = word i :=
      (hr (index i)).2.symm.trans (r.colors i)
    exact ⟨ha.simple, ha.toFull.walk_of_le G.ambient,
      fun v hv => (ha.color v hv).trans he.symm,
      fun v hv => G.region v (ha.inside v hv), start i, ha.start, hs i⟩
  · intro i j hij v hv
    exact ⟨r.right i j hij v hv, (r.arm i).inside _ hv⟩
  · intro i j hij v hv hv'
    exact r.free j v ⟨index i, r.strict hij, hv'⟩ hv

/-- Re-centred boxes are still outside the square and above the
horizontal boundary. -/
theorem Actual.box_bounds {l : List T.V} {z w : ℂ} (a : Actual T θ η M x z l)
    (h : Scales s L η M n) (P : Patch T x θ ε η M)
    (hw : w ∈ rotatedRect θ (center θ η M z) (η*M) (2*rad η M (3/4))) :
    M ≤ box w ∧ box w ≤ M + η*M ∧ rad η M (1/8) / 2 < w.im := by
  have hb := box_near h hw
  rw [foot_fixed a.face] at hb
  have hn := norm_add_le (w-z) (z-x)
  rw [sub_add_sub_cancel] at hn
  have hnear : ‖w-x‖ ≤ 2*rad η M (1/4) := by
    linarith [a.near, rad_gap h (by norm_num : (1/4 : ℝ) + 1/32 ≤ 3/4), h.rad_pos (1/4)]
  obtain ⟨heq, _, hheight⟩ := P.face w hnear
  have hnormal : |normal θ (w - center θ η M z)| ≤ η*M / 2 := hw.1
  rw [normal_sub, (center_coord _ _ _ _).1, abs_le] at hnormal
  exact ⟨by linarith, by linarith, hheight⟩

/-- Complete deterministic output. The buffered rerouting data remain
available for comparing the original arms, their retained prefixes and
the new gates. All final landing data refer to the actual intersection
of the final suffix with the face of the square. -/
structure Realization (T : PeriodicTriangulation) (ω : T.V → Bool) (ε η M : ℝ)
    {D : Domain T.V} {F : Family T.V n} {drawing : Drawing D F}
    {start : Fin m → T.V} (place : Placement drawing start)
    (run : History n k) (word : Fin m → Bool) (original : Fin m → List T.V) where
  index : Fin m → Fin k
  buffered : Fin m → List T.V
  routes : Routes place (fun u => (run u).1) ω word original index buffered
  angle : Fin m → ℝ
  patch : ∀ i, Patch T (T.pos (record T F run (index i)).site) (angle i) ε η M
  ext : Landings T ω ε η M (fun i => record T F run (index i))
    (fun i => F.path (run (index i)).1) buffered angle
  endpoint : Fin m → ℂ
  starts : ∀ i, (ext.paths i).head? = some (start i)
  extended : ∀ i, Extended T ω (word i) (angle i) η M (endpoint i) (buffered i) (ext.paths i)
  actual : ∀ i, Actual T (angle i) η M (T.pos (record T F run (index i)).site)
    (endpoint i) (ext.paths i)
  spaced : ∀ i j, i ≠ j → rad η M (1/2) < ‖endpoint i - endpoint j‖
  marked : ∀ i j, rad η M (1/8) < ‖endpoint i - mark M j‖
  boxes : ∀ i, ∀ z ∈ rotatedRect (angle i) (center (angle i) η M (endpoint i))
    (η*M) (2*rad η M (3/4)), M ≤ box z ∧ box z ≤ M + η*M ∧ rad η M (1/8) / 2 < z.im

theorem Realization.crossing (E : Realization T ω ε η M place run word original)
    (hη : 0 ≤ η*M) (i : Fin m) :
    HasColorCrossing T (word i)
      (rotatedRect (E.angle i) (center (E.angle i) η M (E.endpoint i)) (η*M) (2*rad η M (3/4)))
      (rectLeftSide (E.angle i) (center (E.angle i) η M (E.endpoint i)) (η*M) (2*rad η M (3/4)))
      (rectRightSide (E.angle i) (center (E.angle i) η M (E.endpoint i)) (η*M) (2*rad η M (3/4)))
      ω :=
  (E.extended i).crossing hη (fun _ _ => rfl)

theorem Realization.box_separation (E : Realization T ω ε η M place run word original)
    (h : Scales s L η M count) (i j : Fin m) (hij : i ≠ j) {z w : ℂ}
    (hz : z ∈ rotatedRect (E.angle i) (center (E.angle i) η M (E.endpoint i))
      (η*M) (2*rad η M (3/4)))
    (hw : w ∈ rotatedRect (E.angle j) (center (E.angle j) η M (E.endpoint j))
      (η*M) (2*rad η M (3/4))) :
    rad η M (1/2) / 2 ≤ ‖z-w‖ := by
  refine boxes_separated h ?_ hz hw
  rw [foot_fixed (E.actual i).face, foot_fixed (E.actual j).face]
  exact (E.spaced i j hij).le

/-- The modification cannot introduce a vertex near the original inner
boundary. The only overshoot allowed beyond the landing box is one
mesh-length on the last edge. -/
theorem Realization.support (E : Realization T ω ε η M place run word original)
    (G : Geometry T ε M drawing) (h : Scales s L η M count) (he : 0 ≤ ε)
    (i : Fin m) (v : T.V) (hv : v ∈ E.ext.paths i) :
    v ∈ original i ∨ (0 < (T.pos v).im ∧ M/2 + 4*T.dMax + ε < box (T.pos v) ∧
      box (T.pos v) ≤ M + η*M + T.dMax) := by
  have hη := mul_pos h.pos h.M_pos
  have hd := T.dMax_pos
  have hle : outer T ε M ≤ M := by unfold outer; linarith
  obtain ⟨pre, hp, ha⟩ := E.ext.cut i
  rw [ha] at hv
  rcases List.mem_append.mp hv with hv' | hv'
  · rcases (E.routes.splice i).support v (hp.subset hv') with ho | hc
    · exact .inl ho.1
    · have hb := ((G.belt v).mp ((drawing.proper _).inside _ hc)).1
      exact .inr ⟨hb.1, hb.2.1, by linarith [hb.2.2]⟩
  · obtain ⟨_, hy, hi⟩ := E.ext.ball i v hv'
    have hr := ((E.ext.gate i).radius _ hv').2
    have hf := ((E.patch i).face (T.pos v) (by
      linarith [h.rad_mono (by norm_num : (1/4 : ℝ) ≤ 3/4), h.rad_pos (1/4)])).1
    exact .inr ⟨by linarith [h.rad_pos (1/8)], hi,
      hf.le.trans ((E.ext.gate i).overshoot hle hη.le _ hv')⟩

/-- Realize a given rerouting with the same arm labels. -/
theorem Geometry.realize {l : ℕ} (G : Geometry T ε (2*N) drawing) (hturn : TurnOrder place)
    (hs : ∀ j, box (T.pos (start j)) ≤ N + 2*T.dMax)
    (fit : Fits T N ε F)
    (h : Scales s L η (2*N) l) (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ∈ Set.Icc 0 T.dMax) (ho : ω ∈ trial T F count N ε η)
    (hr : F.Run ω run) (hk : k ≤ count)
    (r : Routes place (fun i => (run i).1) ω word original index arms) :
    Nonempty (Realization T ω ε η (2*N) place run word original) := by
  classical
  have hb (i : Fin k) : box (T.pos (record T F run i).site) ≤ outer T ε (2*N) :=
    G.region _ (D.inside ((drawing.proper (run i).1).inside _ (F.onPath _)))
  choose angle hp using fun i => trial_patch fit h hR he ho hr (index i) (hb (index i))
  have hstart (j) : box (T.pos (start j)) ≤ 2*N/2 + 2*T.dMax := by linarith [hs j]
  have layout := G.layout hturn hstart hr r h hp
  obtain ⟨E⟩ := landings_of_trial fit h hR he ho hr hk r.strict layout
  have hit (i) : ∃ z, Actual T (angle i) η (2*N) (T.pos (record T F run (index i)).site)
      z (E.paths i) := by
    obtain ⟨z, hz⟩ := (E.gate i).actual h hR he (hp i) ((layout.order i).screen (hp i) h hR)
    obtain ⟨a, _, ha⟩ := E.cut i
    exact ⟨z, hz.of_suffix ⟨_, ha.symm⟩⟩
  choose z hz using hit
  refine ⟨⟨index, arms, r, angle, hp, E, z, fun i => (E.same i).start.trans (r.arm i).start,
    ?_, hz, ?_, ?_, fun i _ hw => (hz i).box_bounds h (hp i) hw⟩⟩
  · intro i
    obtain ⟨w, hw, ha, _⟩ := (hz i).suffix
    have heq : (record T F run (index i)).color = word i :=
      (hr (index i)).2.symm.trans (r.colors i)
    exact ⟨(E.same i).simple, (E.same i).walk, fun v hv => ((E.same i).color v hv).trans heq,
      (E.same i).start, w, hw, ha⟩
  · intro i j hij
    exact (hz i).toFaceHit.separated (hz j).toFaceHit h
      (tip_clearance fit h hR he.2 ho hr hk (r.strict.injective.ne hij.symm))
  · intro i j
    exact (hz i).toFaceHit.marked h hR he j (trial_marks fit h hR he ho hr (index i) j)

/-- Step 5b with the geometric hypotheses exposed. One realised sweep
works simultaneously for every compatible full domain, ordered tuple
of starts and given disjoint input arms. -/
theorem trial_extensions {l : ℕ} (fit : Fits T N ε F)
    (h : Scales s L η (2*N) l) (hR : HasUniformEuclideanRSW T p s L f)
    (he : ε ∈ Set.Icc 0 T.dMax) (ho : ω ∈ trial T F count N ε η) :
    ∃ k < count, ∃ run : History n k, F.Run ω run ∧
      ∀ {D : Domain T.V} {drawing : Drawing D F} {m : ℕ} {start : Fin m → T.V}
        (place : Placement drawing start) {word : Fin m → Bool} {original : Fin m → List T.V},
        Geometry T ε (2*N) drawing → TurnOrder place →
        (∀ j, box (T.pos (start j)) ≤ N + 2*T.dMax) →
        Arms D ω start word original →
        Nonempty (Realization T ω ε η (2*N) place run word original) := by
  obtain ⟨k, hk, run, hr, serve⟩ := reroute_of_no_overflow ho.1.1
  refine ⟨k, hk, run, hr, ?_⟩
  intro D drawing m start place word original G ht hs ha
  obtain ⟨index, arms, r, _⟩ := serve place ha
  exact G.realize ht hs fit h hR he ho hr hk.le r

end

end PercolationRSW.ScreenGates
