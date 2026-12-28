-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FourArmGrid

@[expose] public section

/-!
# Ordering two exits from an unordered family of half-plane arms

At the first edge crossing an intermediate circle, either endpoint can end a
prefix. If every choice on two arms gave the same angle, both closed edges
would contain the same point on the circle. The third arm can therefore be
kept at full length as a disjoint witness.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PercolationRSW.Garban.Grid

variable {T : PeriodicTriangulation} {φ a b R : ℝ} {x : ℂ} {U : Set ℂ}
  {c d : Bool} {ω : T.V → Bool} {l m : List T.V}

namespace TwoExits

/-- The prefix ending at this particular vertex is itself a valid arm. -/
def CanEndAt (T : PeriodicTriangulation) (U : Set ℂ) (c : Bool) (x : ℂ) (a R : ℝ)
    (ω : T.V → Bool) (l : List T.V) (u : T.V) : Prop :=
  ∃ p, p <+: l ∧ IsArmIn T U c x a R ω p ∧ p.getLast? = some u

theorem CanEndAt.mem {u : T.V} (h : CanEndAt T U c x a R ω l u) : u ∈ l := by
  obtain ⟨p, hp, _, hu⟩ := h
  exact hp.subset (List.mem_of_mem_getLast? hu)

private theorem step {u v : T.V} (h : u = v ∨ T.G.Adj u v) (x : ℂ) :
    ‖T.pos u - x‖ ≤ ‖T.pos v - x‖ + T.dMax := by
  rcases h with rfl | h
  · exact le_add_of_nonneg_right T.dMax_nonneg
  have ht := norm_add_le (T.pos u - T.pos v) (T.pos v - x)
  rw [sub_add_sub_cancel] at ht
  linarith [T.edge_dist_le_dMax h]

/-- The first exit edge at radius R gives two possible last vertices.
The inner margin ensures even the shorter prefix has at least two vertices. -/
theorem exit_edge (h : IsArmIn T U c x a b ω l)
    (hin : a + 2 * T.dMax ≤ R) (hout : R + T.dMax ≤ b) :
    ∃ u v, T.G.Adj u v ∧ ‖T.pos u - x‖ < R ∧ R ≤ ‖T.pos v - x‖ ∧
      CanEndAt T U c x a R ω l u ∧ CanEndAt T U c x a R ω l v := by
  classical
  obtain ⟨hn, hnd, hw, hc, hint, hstart, w, hw', hbw⟩ := h
  have hfirst : ‖T.pos (l[1]'(by omega)) - x‖ < R := by
    obtain ⟨z, hz, haz⟩ := hstart
    have h₀ := step (T := T) (hz.imp Eq.symm SimpleGraph.Adj.symm) x
    have h₁ := step (T := T) (Or.inr (hw 0 (by omega)).symm) x
    linarith
  have hlast : R ≤ ‖T.pos (l[l.length - 1]'(by omega)) - x‖ := by
    linarith [step hw' x]
  let S := Finset.univ.filter fun i : Fin l.length => 0 < i.val ∧ R ≤ ‖T.pos l[i.val] - x‖
  have hS : S.Nonempty :=
    ⟨⟨l.length - 1, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, show 0 < l.length - 1 by omega, hlast⟩⟩
  let k := S.min' hS
  have hk : 0 < k.val ∧ R ≤ ‖T.pos l[k.val] - x‖ :=
    (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hk₂ : 1 < k.val := by
    by_contra! hle
    have heq : k.val = 1 := by omega
    exact (not_le.mpr hfirst) (by simpa only [heq] using hk.2)
  have before (i : ℕ) (hi : 0 < i) (hik : i < k.val) :
      ‖T.pos (l[i]'(hik.trans k.isLt)) - x‖ < R := by
    by_contra! hR
    let j : Fin l.length := ⟨i, hik.trans k.isLt⟩
    have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hR⟩
    exact (not_le.mpr hik) (Finset.min'_le S j hj)
  have cut (j : ℕ) (hj : 0 < j) (hjk : j ≤ k.val)
      (he : l[k.val] = l[j]'(hjk.trans_lt k.isLt) ∨
        T.G.Adj l[k.val] (l[j]'(hjk.trans_lt k.isLt))) :
      CanEndAt T U c x a R ω l (l[j]'(hjk.trans_lt k.isLt)) := by
    have hlen : (l.take (j + 1)).length = j + 1 := by
      rw [List.length_take, min_eq_left (by omega)]
    have hlast' : (l.take (j + 1)).length - 1 = j := by omega
    refine ⟨l.take (j + 1), List.take_prefix _ _,
      ⟨by omega, hnd.take, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      rw [List.getElem_take, List.getElem_take]
      exact hw i (by omega)
    · exact fun v hv => hc v (List.mem_of_mem_take hv)
    · intro i hi₀ hi
      rw [List.getElem_take]
      exact ⟨(hint i hi₀ (by omega)).1, before i hi₀ (by omega)⟩
    · simpa only [List.getElem_take] using hstart
    · simp only [List.getElem_take, hlast']
      exact ⟨l[k.val], he, hk.2⟩
    · simp only [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega) :
          l.take (j + 1) ≠ []),
        List.getLast_eq_getElem, List.getElem_take, hlast']
  have hadj : T.G.Adj (l[k.val - 1]'(by omega)) l[k.val] := by
    simpa only [Nat.sub_add_cancel hk.1] using hw (k.val - 1) (by omega)
  exact ⟨_, _, hadj, before _ (by omega) (by omega), hk.2,
    cut _ (by omega) (by omega) (Or.inr hadj.symm), cut _ hk.1 le_rfl (Or.inl rfl)⟩

private noncomputable def angle (φ : ℝ) (z : ℂ) : ℝ :=
  posAngle (Complex.exp (-(φ * Complex.I)) * z)

private noncomputable def ray (φ θ : ℝ) : ℂ :=
  Complex.exp (φ * Complex.I) * Complex.exp (θ * Complex.I)

private theorem ray_eq (φ : ℝ) (z : ℂ) :
    (‖z‖ : ℂ) * ray φ (angle φ z) = z := by
  have polar (w : ℂ) : (‖w‖ : ℂ) * Complex.exp (posAngle w * Complex.I) = w := by
    unfold posAngle
    split
    · exact Complex.norm_mul_exp_arg_mul_I w
    · push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one,
        Complex.norm_mul_exp_arg_mul_I]
  have h := polar (Complex.exp (-(φ * Complex.I)) * z)
  rw [norm_mul, Complex.exp_neg, norm_inv, Complex.norm_exp_ofReal_mul_I,
    inv_one, one_mul] at h
  unfold ray angle
  rw [mul_left_comm, Complex.exp_neg, h, mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]

/-- A radial edge straddling the circle contains the point at its common angle,
including when the outer endpoint is exactly on the circle. -/
private theorem on_edge {u v : ℂ} {θ : ℝ}
    (hu : ‖u - x‖ < R) (hv : R ≤ ‖v - x‖)
    (hau : angle φ (u - x) = θ) (hav : angle φ (v - x) = θ) :
    x + (R : ℂ) * ray φ θ ∈ closedSeg u v := by
  let t := (R - ‖u - x‖) / (‖v - x‖ - ‖u - x‖)
  have hpos := sub_pos.mpr (hu.trans_le hv)
  have ht : (1 - t) * ‖u - x‖ + t * ‖v - x‖ = R := by
    have h : t * (‖v - x‖ - ‖u - x‖) = R - ‖u - x‖ := div_mul_cancel₀ _ hpos.ne'
    linarith
  refine ⟨t, div_nonneg (sub_nonneg.mpr hu.le) hpos.le,
    (div_le_one hpos).mpr (sub_le_sub_right hv _), ?_⟩
  have eu := ray_eq φ (u - x)
  have ev := ray_eq φ (v - x)
  rw [hau] at eu
  rw [hav] at ev
  rw [← ht]
  push_cast
  rw [add_mul, mul_assoc, mul_assoc (t : ℂ), eu, ev]
  ring

/-- Choose two valid prefixes with different angles in any rotated frame. -/
theorem distinct_exits (φ : ℝ)
    (hl : IsArmIn T U c x a b ω l) (hm : IsArmIn T U d x a b ω m)
    (hd : ∀ v ∈ l, v ∉ m) (hin : a + 2 * T.dMax ≤ R) (hout : R + T.dMax ≤ b) :
    ∃ u v, CanEndAt T U c x a R ω l u ∧ CanEndAt T U d x a R ω m v ∧
      posAngle (Complex.exp (-(φ * Complex.I)) * (T.pos u - x)) ≠
      posAngle (Complex.exp (-(φ * Complex.I)) * (T.pos v - x)) := by
  obtain ⟨u, v, huv, hu, hv, hpu, hpv⟩ := exit_edge hl hin hout
  obtain ⟨w, z, hwz, hw, hz, hqw, hqz⟩ := exit_edge hm hin hout
  have sep {i j : T.V} (hi : i ∈ l) (hj : j ∈ m) : i ≠ j :=
    fun e => hd j (e ▸ hi) hj
  have hseg := T.disjoint_closedSeg_of_disjoint_endpoints huv hwz
    (sep hpu.mem hqw.mem) (sep hpu.mem hqz.mem) (sep hpv.mem hqw.mem) (sep hpv.mem hqz.mem)
  by_contra! h
  have huw : angle φ (T.pos u - x) = angle φ (T.pos w - x) := h u w hpu hqw
  have hvw : angle φ (T.pos v - x) = angle φ (T.pos w - x) := h v w hpv hqw
  have huz : angle φ (T.pos u - x) = angle φ (T.pos z - x) := h u z hpu hqz
  exact Set.disjoint_left.mp hseg (on_edge hu hv huw hvw)
    (on_edge hw hz rfl (huz.symm.trans huw))

private theorem ordered_of_lt {u v : T.V}
    (hl : CanEndAt T (rotHalfPlane φ) c x a R ω l u)
    (hm : CanEndAt T (rotHalfPlane φ) d x a R ω m v)
    (hd : ∀ w ∈ l, w ∉ m) (hcd : c ≠ d)
    (hlt : angle φ (T.pos u - x) < angle φ (T.pos v - x)) :
    ω ∈ halfPlaneArmEvent T φ word2BW x a R ∪ halfPlaneArmEvent T φ word2WB x a R := by
  obtain ⟨p, hp, hpa, hpu⟩ := hl
  obtain ⟨q, hq, hqa, hqv⟩ := hm
  have h : ω ∈ halfPlaneArmEvent T φ ![c, d] x a R := by
    refine ⟨![p, q], ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hpa
      · exact hqa
    · intro i j hij
      have hpair : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by revert i j; decide
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fun w hw hw' => hd w (hp.subset hw) (hq.subset hw')
      · exact fun w hw hw' => hd w (hp.subset hw') (hq.subset hw)
    · intro i j hij
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by revert i j; decide
      change ∀ u' ∈ p.getLast?, ∀ v' ∈ q.getLast?,
        angle φ (T.pos u' - x) < angle φ (T.pos v' - x)
      simpa [hpu, hqv] using hlt
  cases c <;> cases d
  · exact (hcd rfl).elim
  · exact Or.inr h
  · exact Or.inl h
  · exact (hcd rfl).elim

private theorem transfer {U' : Set ℂ} {ω' : T.V → Bool}
    (h : IsArmIn T U c x a b ω l) (hU : U ⊆ U') (he : ∀ v ∈ l, ω' v = ω v) :
    IsArmIn T U' c x a b ω' l := by
  obtain ⟨hn, hnd, hw, hc, hi, hs, ht⟩ := h
  exact ⟨hn, hnd, hw, fun v hv => ⟨(he v hv).trans (hc v hv).1, hU (hc v hv).2⟩, hi, hs, ht⟩

end TwoExits

/-- Two unordered half-plane arms of different colors can be ordered at
any radius with room for the two choices of endpoint. -/
theorem unordered_two_subset {word : Fin 2 → Bool} (hword : word 0 ≠ word 1)
    (hin : a + 2 * T.dMax ≤ R) (hout : R + T.dMax ≤ b) :
    unorderedArmEvent T (rotHalfPlane φ) word x a b ⊆
      halfPlaneArmEvent T φ word2BW x a R ∪ halfPlaneArmEvent T φ word2WB x a R := by
  rintro ω ⟨arms, h, hd⟩
  obtain ⟨u, v, hu, hv, hne⟩ :=
    TwoExits.distinct_exits φ (h 0) (h 1) (hd 0 1 (by decide)) hin hout
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact TwoExits.ordered_of_lt hu hv (hd 0 1 (by decide)) hword hlt
  · exact TwoExits.ordered_of_lt hv hu (hd 1 0 (by decide)) hword.symm hgt

/-- Preserve the third arm at its original radii. The two determining sets
are the union of the first two paths and the full third path, respectively. -/
theorem unordered_three_subset_at (hin : a + 2 * T.dMax ≤ R) (hout : R + T.dMax ≤ b) :
    unorderedArmEvent T (rotHalfPlane φ) (sideWord c) x a b ⊆
      disjointOccur
        (halfPlaneArmEvent T φ word2BW x a R ∪ halfPlaneArmEvent T φ word2WB x a R)
        (armEvent T (fun _ : Fin 1 => !c) x a b) := by
  rintro ω ⟨arms, h, hd⟩
  let K := Finset.univ.biUnion fun i : Fin 2 => (arms i.castSucc).toFinset
  refine ⟨K, (arms 2).toFinset, ?_, ?_, ?_⟩
  · refine Finset.disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
    have hne : ∀ j : Fin 2, j.castSucc ≠ 2 := by decide
    exact hd _ _ (hne i) v (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hv')
  · intro ω' he
    apply unordered_two_subset (word := fun i : Fin 2 => sideWord c i.castSucc)
      (by cases c <;> decide) hin hout
    refine ⟨fun i => arms i.castSucc, ?_, ?_⟩
    · intro i
      apply TwoExits.transfer (h i.castSucc) (Set.Subset.refl _)
      exact fun v hv => he v (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr hv⟩)
    · intro i j hij
      exact hd _ _ (fun heq => hij (Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) heq)))
  · intro ω' he
    rw [armEvent_one_eq_unordered]
    refine ⟨fun _ => arms 2, ?_, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
    intro i
    have hcolor : sideWord c 2 = !c := by cases c <;> rfl
    have h₂ := h 2
    rw [hcolor] at h₂
    exact TwoExits.transfer h₂ (Set.subset_univ _) fun v hv => he v (List.mem_toFinset.mpr hv)

/-- Extract ordered opposite-color half-plane arms up to b/2, disjointly
with a full single arm of the repeated color. The inner radius stays a. -/
theorem unordered_three_subset {T : PeriodicTriangulation} {φ t a b : ℝ} {c : Bool}
    (ha : 10 * T.dMax ≤ a) (hb : 8 * a ≤ b) :
    let x := Complex.exp (φ * Complex.I) * (t : ℂ)
    unorderedArmEvent T (rotHalfPlane φ) (sideWord c) x a b ⊆
      disjointOccur
        (halfPlaneArmEvent T φ word2BW x a (b / 2) ∪ halfPlaneArmEvent T φ word2WB x a (b / 2))
        (armEvent T (fun _ : Fin 1 => !c) x a b) := by
  exact unordered_three_subset_at (by linarith [T.dMax_nonneg]) (by linarith [T.dMax_nonneg])

end PercolationRSW.Garban.Grid
