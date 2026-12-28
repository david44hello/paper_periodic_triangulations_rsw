-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.AnnularBlocks
public import PercolationRSW.ArmLanding

@[expose] public section

/-!
# Gluing a single bulk arm across a buffered gap

A separating circuit meets each arm crossing a slightly larger annulus.
We join the two arms on that circuit and trim a simple path between the
original endpoint neighborhoods. At scale m, one horizontal crossing supplies
a middle arm from m/8 to 16m. We splice in each end block only when it has
enough overlap for a circuit, using the middle arm directly at shorter ends.
-/

namespace PercolationRSW.Annular

open MeasureTheory PeriodicTriangulation

noncomputable section

variable {T : PeriodicTriangulation} {ω : T.V → Bool} {c : Bool}
  {word : Fin 1 → Bool} {x : ℂ} {r R a b m : ℝ}

/-- For a single slot neither angular order nor the cyclic shift restricts the witness. -/
theorem one_iff :
    ω ∈ armEvent T word x r R ↔ ∃ l, IsArmIn T Set.univ (word 0) x r R ω l := by
  rw [armEvent_one_eq_unordered]
  constructor
  · rintro ⟨f, hf, -⟩
    exact ⟨_, hf 0⟩
  · rintro ⟨l, hl⟩
    exact ⟨fun _ => l, fun i => by rwa [Subsingleton.elim i 0],
      fun i j h => (h (Subsingleton.elim i j)).elim⟩

/-- Connectivity by a walk of color c, including both endpoints. -/
def Link (T : PeriodicTriangulation) (ω : T.V → Bool) (c : Bool) (u v : T.V) : Prop :=
  ∃ p : T.G.Walk u v, ∀ z ∈ p.support, ω z = c

variable {u v w : T.V}

theorem Link.trans (hu : Link T ω c u v) (hv : Link T ω c v w) :
    Link T ω c u w := by
  obtain ⟨p, hp⟩ := hu
  obtain ⟨q, hq⟩ := hv
  refine ⟨p.append q, fun z hz => ?_⟩
  exact (SimpleGraph.Walk.mem_support_append_iff p q |>.mp hz).elim (hp z) (hq z)

theorem Link.symm (h : Link T ω c u v) : Link T ω c v u := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.reverse, fun z hz => hp z ?_⟩
  simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hz

/-- Any two sites on a monochromatic vertex walk are linked in that color. -/
theorem link_of_list {l : List T.V} (hw : IsVertexWalk T.G l)
    (hc : ∀ z ∈ l, ω z = c) (hu : u ∈ l) (hv : v ∈ l) : Link T ω c u v := by
  have hn : l ≠ [] := List.ne_nil_of_mem hu
  obtain ⟨p, hp⟩ := walk_of_isVertexWalk l hn hw
  have h : ∀ z ∈ l, Link T ω c (l.head hn) z := by
    intro z hz
    have hzp : z ∈ p.support := hp.symm ▸ hz
    refine ⟨p.takeUntil z hzp, fun y hy => hc y ?_⟩
    rw [← hp]
    exact p.support_takeUntil_subset_support hzp hy
  exact (h u hu).symm.trans (h v hv)

/-- Radial distances of equal or adjacent vertices differ by at most one edge. -/
theorem near_bound (h : u = v ∨ T.G.Adj u v) (x : ℂ) :
    ‖T.pos u - x‖ ≤ ‖T.pos v - x‖ + T.dMax ∧
    ‖T.pos v - x‖ ≤ ‖T.pos u - x‖ + T.dMax := by
  have hd : ‖T.pos u - T.pos v‖ ≤ T.dMax := by
    rcases h with rfl | h
    · simpa using T.dMax_nonneg
    · exact T.edge_dist_le_dMax h
  have h₁ := norm_sub_le (T.pos u - x) (T.pos u - T.pos v)
  have h₂ := norm_add_le (T.pos u - T.pos v) (T.pos v - x)
  rw [sub_sub_sub_cancel_left] at h₁
  rw [sub_add_sub_cancel] at h₂
  constructor <;> linarith

/-- A linked pair of eligible endpoints yields an arm. The two neighbors
witnessing the endpoint tests need not have the arm color. -/
theorem arm_of_link (h : Link T ω c u v) (hgap : r + 2 * T.dMax ≤ R)
    (hin : ∃ y, (y = u ∨ T.G.Adj y u) ∧ ‖T.pos y - x‖ < r)
    (hout : ∃ y, (y = v ∨ T.G.Adj y v) ∧ R ≤ ‖T.pos y - x‖) :
    ∃ l, IsArmIn T Set.univ c x r R ω l := by
  classical
  have hne : u ≠ v := by
    rintro rfl
    obtain ⟨y, hy, hy'⟩ := hin
    obtain ⟨z, hz, hz'⟩ := hout
    linarith [(near_bound hy x).2, (near_bound hz x).1]
  -- Minimize over simple paths with the two endpoint tests. A visit to
  -- either forbidden region in the interior would shorten such a path.
  let P (n : ℕ) := ∃ (l : List T.V) (hlen : 2 ≤ l.length), l.length = n ∧
    l.Nodup ∧ IsVertexWalk T.G l ∧ (∀ z ∈ l, ω z = c) ∧
    (∃ y, (y = l[0]'(by omega) ∨ T.G.Adj y (l[0]'(by omega))) ∧ ‖T.pos y - x‖ < r) ∧
    (∃ y, (y = l[l.length - 1]'(by omega) ∨ T.G.Adj y (l[l.length - 1]'(by omega))) ∧
      R ≤ ‖T.pos y - x‖)
  have hex : ∃ n, P n := by
    obtain ⟨p, hp⟩ := h
    let l := p.bypass.support
    have hpos : 0 < l.length := List.length_pos_of_ne_nil p.bypass.support_ne_nil
    have h₀ : l[0] = u := by simp [l]
    have h₁ : l[l.length - 1] = v := by
      have hh := p.bypass.getLast_support
      rw [List.getLast_eq_getElem] at hh
      exact hh
    have hlen : 2 ≤ l.length := by
      by_contra! hsmall
      apply hne
      simpa only [show l.length - 1 = 0 by omega, h₀] using h₁
    refine ⟨_, l, hlen, rfl, p.bypass_isPath.support_nodup, isVertexWalk_of_walk _,
      fun z hz => hp z (p.support_bypass_subset_support hz), ?_, ?_⟩
    · rwa [h₀]
    · rwa [h₁]
  obtain ⟨l, hlen, heq, hnd, hw, hc, hi, ho⟩ := Nat.find_spec hex
  refine ⟨l, hlen, hnd, hw, fun z hz => ⟨hc z hz, trivial⟩, ?_, hi, ho⟩
  intro i hi₀ hi₁
  constructor
  · by_contra! hbad
    have hlen' : 2 ≤ (l.drop i).length := by rw [List.length_drop]; omega
    have hshort : P (l.drop i).length := by
      refine ⟨l.drop i, hlen', rfl, hnd.drop, ?_, fun z hz => hc z (List.mem_of_mem_drop hz),
        ⟨_, Or.inl rfl, ?_⟩, ?_⟩
      · intro j hj
        rw [List.length_drop] at hj
        rw [List.getElem_drop, List.getElem_drop]
        exact hw (i + j) (by omega)
      · simpa only [List.getElem_drop, Nat.add_zero] using hbad
      · have he : i + ((l.drop i).length - 1) = l.length - 1 := by
          rw [List.length_drop]
          omega
        simpa only [List.getElem_drop, he] using ho
    have := Nat.find_min' hex hshort
    rw [List.length_drop] at this
    omega
  · by_contra! hbad
    have he : (l.take (i + 1)).length = i + 1 := by rw [List.length_take, min_eq_left hi₁.le]
    have hshort : P (l.take (i + 1)).length := by
      refine ⟨l.take (i + 1), by omega, rfl, hnd.take, ?_,
        fun z hz => hc z (List.mem_of_mem_take hz), ?_, ⟨_, Or.inl rfl, ?_⟩⟩
      · intro j hj
        rw [List.getElem_take, List.getElem_take]
        exact hw j (by omega)
      · simpa only [List.getElem_take] using hi
      · simpa only [List.getElem_take, he, Nat.add_sub_cancel] using hbad
    have := Nat.find_min' hex hshort
    omega

/-- Each arm meets the same circuit. Any chosen vertices on the two arms
are therefore connected, before any trimming of their endpoints. -/
theorem link_via_circuit {s t : ℝ} {l k : List T.V}
    (hr : r + T.dMax < s) (ha : a + T.dMax < s)
    (hb : t + T.dMax < b) (hR : t + T.dMax < R)
    (hl : IsArmIn T Set.univ c x r b ω l) (hk : IsArmIn T Set.univ c x a R ω k)
    (hcir : ω ∈ AnnulusCircuitEvent T c x s t) (hu : u ∈ l) (hv : v ∈ k) :
    Link T ω c u v := by
  classical
  obtain ⟨cyc, hlen, hnd, hadj, hcol, hsep⟩ := hcir
  have hwalk : IsVertexWalk T.G cyc := by
    intro i hi
    simpa only [Nat.mod_eq_of_lt hi] using hadj ⟨i, by omega⟩
  -- If the lists were disjoint we could color the arm and the circuit
  -- oppositely, contradicting planar arm-circuit disjointness.
  have hit : ∀ {ρ σ : ℝ} {l : List T.V}, ρ + T.dMax < s → t + T.dMax < σ →
      IsArmIn T Set.univ c x ρ σ ω l → ∃ z ∈ l, z ∈ cyc := by
    intro ρ σ l hρ hσ hl
    by_contra! hdisj
    let η : T.V → Bool := fun z => if z ∈ l then c else !c
    have harm : η ∈ armEvent T (fun _ : Fin 1 => c) x ρ σ := by
      obtain ⟨hn, hd, hw, _, hm, hi, ho⟩ := hl
      exact one_iff.mpr ⟨l, hn, hd, hw, fun z hz => ⟨ite_eq_left hz, trivial⟩, hm, hi, ho⟩
    have hc : η ∈ AnnulusCircuitEvent T (!c) x s t := by
      refine ⟨cyc, hlen, hnd, hadj, fun z hz => ⟨?_, (hcol z hz).2⟩, hsep⟩
      exact ite_eq_right (fun h => hdisj z h hz)
    exact Set.disjoint_left.mp (disjoint_arm_annulusCircuit T c x hρ hσ) harm hc
  obtain ⟨y, hyl, hy⟩ := hit hr hb hl
  obtain ⟨z, hzk, hz⟩ := hit ha hR hk
  obtain ⟨_, _, wl, cl, _⟩ := hl
  obtain ⟨_, _, wk, ck, _⟩ := hk
  have hleft : Link T ω c u y := link_of_list wl (fun v hv => (cl v hv).1) hu hyl
  have hmid : Link T ω c y z := link_of_list hwalk (fun v hv => (hcol v hv).1) hy hz
  have hright : Link T ω c z v := link_of_list wk (fun v hv => (ck v hv).1) hzk hv
  exact (hleft.trans hmid).trans hright

/-- Splice any two one-arm events by a same-color circuit inside their
overlap. The clearance of one edge at each end allows for neighboring
vertices in the endpoint tests. -/
theorem one_arm_splice {s t : ℝ}
    (hr : r + T.dMax < s) (ha : a + T.dMax < s)
    (hb : t + T.dMax < b) (hR : t + T.dMax < R) (hst : s ≤ t)
    (h₁ : ω ∈ armEvent T word x r b) (h₂ : ω ∈ armEvent T word x a R)
    (hcir : ω ∈ AnnulusCircuitEvent T (word 0) x s t) :
    ω ∈ armEvent T word x r R := by
  obtain ⟨l, hl⟩ := one_iff.mp h₁
  obtain ⟨k, hk⟩ := one_iff.mp h₂
  have hj : ∀ {u v : T.V}, u ∈ l → v ∈ k → Link T ω (word 0) u v :=
    fun hu hv => link_via_circuit hr ha hb hR hl hk hcir hu hv
  obtain ⟨nl, _, _, _, _, hi, _⟩ := hl
  obtain ⟨nk, _, _, _, _, _, ho⟩ := hk
  have h : Link T ω (word 0) (l[0]'(by omega)) (k[k.length - 1]'(by omega)) :=
    hj (List.getElem_mem _) (List.getElem_mem _)
  exact one_iff.mpr (arm_of_link h (by linarith) hi ho)

/-- An active block recovers the one-arm event once its width is at least one edge. -/
theorem block_to_one (hwidth : r + T.dMax ≤ R) (hR : 2 * r ≤ R) :
    block x (armEvent T word x) r R ⊆ armEvent T word x r R := by
  intro ω h
  obtain ⟨a, b, ha, hb, σ, hσ, he⟩ := h hR
  exact (ArmLanding.depends_bulk (word := word) (x := x) hwidth ω σ he).mpr
    (armEvent_one_subset ha hb hσ)

/-- The middle arm covers the whole gap. For short blocks its endpoints
already reach the target radii, even when the block is active. -/
theorem one_arm_join_subset (hm : 64 * T.dMax ≤ m)
    (hrm : r / 2 ≤ m) :
    block x (armEvent T word x) r (m / 2) ∩ block x (armEvent T word x) (4 * m) R ∩
      armEvent T word x (m / 8) (16 * m) ∩
      AnnulusCircuitEvent T (word 0) x (m / 6) (2 * (m / 6)) ∩
      AnnulusCircuitEvent T (word 0) x (6 * m) (2 * (6 * m)) ⊆
        armEvent T word x r R := by
  rintro ω ⟨⟨⟨⟨hi, ho⟩, hmid⟩, hci⟩, hco⟩
  have hd := T.dMax_pos
  have hleft : ω ∈ armEvent T word x r (16 * m) := by
    by_cases h : m / 8 ≤ r
    · exact armEvent_one_subset h le_rfl hmid
    · have h₁ : ω ∈ armEvent T word x r (m / 2) :=
        block_to_one (by linarith) (by linarith) hi
      exact one_arm_splice (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) h₁ hmid hci
  by_cases h : R ≤ 16 * m
  · exact armEvent_one_subset le_rfl h hleft
  · have h₂ : ω ∈ armEvent T word x (4 * m) R :=
      block_to_one (by linarith) (by linarith) ho
    exact one_arm_splice (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) hleft h₂ hco

/-- A point on an edge lies within one maximal edge length of each vertex. -/
theorem edge_near {z : ℂ} (h : T.G.Adj u v)
    (hz : z ∈ closedSeg (T.pos u) (T.pos v)) :
    ‖T.pos u - z‖ ≤ T.dMax ∧ ‖T.pos v - z‖ ≤ T.dMax := by
  obtain ⟨t, ht, ht', rfl⟩ := hz
  have hd := T.edge_dist_le_dMax h
  constructor
  · have he : T.pos u - (((1 - t : ℝ) : ℂ) * T.pos u + (t : ℂ) * T.pos v) =
        (t : ℂ) * (T.pos u - T.pos v) := by push_cast; ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans hd
  · have he : T.pos v - (((1 - t : ℝ) : ℂ) * T.pos u + (t : ℂ) * T.pos v) =
        ((1 - t : ℝ) : ℂ) * (T.pos v - T.pos u) := by push_cast; ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht'),
      norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hd

/-- The left side passes through the center of the annulus. Allow a full
edge at either end because the crossing definition constrains segments. -/
theorem one_arm_of_radial_crossing {L H : ℝ}
    (hin : H / 2 + T.dMax < r) (hout : R + T.dMax ≤ L) (hrR : r < R)
    (h : let y := x + ((L / 2 : ℝ) : ℂ)
      HasColorCrossing T (word 0) (rotatedRect 0 y L H)
        (rectLeftSide 0 y L H) (rectRightSide 0 y L H) ω) :
    ω ∈ armEvent T word x r R := by
  obtain ⟨l, hlen, hw, hc, _, ⟨z, hz, hL⟩, ⟨w, hw', hR⟩⟩ := h
  have hleft : (z - x).re = 0 ∧ |(z - x).im| ≤ H / 2 := by
    simp [rectLeftSide] at hL
    simp only [Complex.sub_re, Complex.sub_im]
    exact ⟨by linarith [hL.1], hL.2⟩
  have hright : (w - x).re = L := by
    simp [rectRightSide] at hR
    rw [Complex.sub_re]
    linarith [hR.1]
  have hstart : ‖z - x‖ ≤ H / 2 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [hleft.1, abs_zero, zero_add]
    exact hleft.2
  have hend : L ≤ ‖w - x‖ := hright ▸ Complex.re_le_norm (w - x)
  have h₀ := (edge_near (hw 0 (by omega)) hz).1
  have hlast : T.G.Adj (l[l.length - 2]'(by omega)) (l[l.length - 1]'(by omega)) := by
    simpa only [show l.length - 2 + 1 = l.length - 1 by omega] using
      hw (l.length - 2) (by omega)
  have h₁ := (edge_near hlast hw').2
  obtain ⟨p, hp⟩ := walk_of_isVertexWalk l (List.ne_nil_of_length_pos (by omega)) hw
  apply one_iff.mpr
  apply exists_arm_of_monochromatic_walk T Set.univ (word 0) x hrR ω p
  · rw [hp]
    exact fun v hv => ⟨hc v hv, trivial⟩
  · rw [List.head_eq_getElem]
    have ht := norm_add_le (T.pos (l[0]'(by omega)) - z) (z - x)
    rw [sub_add_sub_cancel] at ht
    linarith only [ht, h₀, hstart, hin]
  · rw [List.getLast_eq_getElem]
    have ht := norm_sub_le (T.pos (l[l.length - 1]'(by omega)) - x)
      (T.pos (l[l.length - 1]'(by omega)) - w)
    rw [sub_sub_sub_cancel_left] at ht
    linarith only [ht, h₁, hend, hout]

/-- Aspect ratio 144 gives a rectangle of width 18m and height m/8. -/
theorem middle_arm_lower (p : unitInterval) {q : ℝ} (hm : 64 * T.dMax ≤ m)
    (hrect : ∀ y : ℂ,
      q ≤ (T.percMeasure p).real (horizBlackCross T 0 y (144 * (m / 8)) (m / 8)) ∧
      q ≤ (T.percMeasure p).real (horizWhiteCross T 0 y (144 * (m / 8)) (m / 8))) :
    q ≤ (T.percMeasure p).real (armEvent T word x (m / 8) (16 * m)) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by unfold percMeasure; infer_instance
  let L := 144 * (m / 8)
  let y := x + ((L / 2 : ℝ) : ℂ)
  have hd := T.dMax_pos
  let A : Event T := {ω | HasColorCrossing T (word 0) (rotatedRect 0 y L (m / 8))
    (rectLeftSide 0 y L (m / 8)) (rectRightSide 0 y L (m / 8)) ω}
  have hA : q ≤ (T.percMeasure p).real A := by
    unfold A
    cases word 0
    · exact (hrect y).2
    · exact (hrect y).1
  apply hA.trans
  refine measureReal_mono ?_
  intro ω hω
  exact one_arm_of_radial_crossing (L := L) (H := m / 8)
    (by linarith) (by unfold L; linarith) (by linarith) hω

/-! ## FKG for a fixed color -/

/-- The event persists when the set of sites of color c is enlarged. -/
def Preserves (c : Bool) (A : Event T) : Prop :=
  ∀ ⦃ω σ : T.V → Bool⦄, (∀ z, ω z = c → σ z = c) → ω ∈ A → σ ∈ A

theorem preserves_one :
    Preserves (word 0) (armEvent T word x r R) := by
  intro ω σ he h
  obtain ⟨l, hn, hd, hw, hc, hi, hs, ht⟩ := one_iff.mp h
  exact one_iff.mpr ⟨l, hn, hd, hw, fun v hv => ⟨he v (hc v hv).1, trivial⟩, hi, hs, ht⟩

theorem preserves_block (hr : T.dMax ≤ r) :
    Preserves (word 0) (block x (armEvent T word x) r R) := by
  intro ω σ he h hwide
  have ha : ω ∈ armEvent T word x r R := block_to_one (by linarith) hwide h
  exact subset_block le_rfl le_rfl (preserves_one he ha) hwide

theorem preserves_circuit : Preserves c (AnnulusCircuitEvent T c x r R) := by
  rintro ω σ he ⟨l, hn, hd, hw, hc, hs⟩
  exact ⟨l, hn, hd, hw, fun v hv => ⟨he v (hc v hv).1, (hc v hv).2⟩, hs⟩

/-- A nonnegative lower probability bound for a finite-support event monotone in color c. -/
structure Bound (p : unitInterval) (c : Bool) (A : Event T) (q : ℝ) : Prop where
  mono : Preserves c A
  dep : ∃ S, DependsOnFinset A S
  nn : 0 ≤ q
  lower : q ≤ (T.percMeasure p).real A

variable {p : unitInterval} {A B : Event T} {q d : ℝ}

theorem Preserves.upper (h : Preserves true A) : IsUpperSet A := by
  intro ω σ hle
  apply h
  intro z hz
  exact Bool.eq_true_of_true_le (hz ▸ hle z : true ≤ σ z)

theorem Preserves.lower (h : Preserves false A) : IsLowerSet A := by
  intro ω σ hle
  apply h
  intro z hz
  have hv := hle z
  rw [hz] at hv
  cases he : σ z
  · rfl
  · rw [he] at hv
    cases Bool.le_iff_imp.mp hv rfl

/-- Harris–FKG for events monotone in the same color, with arbitrary finite supports. -/
theorem Bound.inter (ha : Bound p c A q) (hb : Bound p c B d) :
    Bound p c (A ∩ B) (q * d) := by
  obtain ⟨S, hS⟩ := ha.dep
  obtain ⟨U, hU⟩ := hb.dep
  have hA := dependsOnFinset_mono (Finset.subset_union_left (s₂ := U)) hS
  have hB := dependsOnFinset_mono (Finset.subset_union_right (s₁ := S)) hU
  refine ⟨fun _ _ he h => ⟨ha.mono he h.1, hb.mono he h.2⟩,
    ⟨S ∪ U, fun ω σ he => and_congr (hA ω σ he) (hB ω σ he)⟩,
    mul_nonneg ha.nn hb.nn, ?_⟩
  apply (mul_le_mul ha.lower hb.lower hb.nn measureReal_nonneg).trans
  cases c
  · exact harris_fkg_lower T p ha.mono.lower hb.mono.lower hA hB
  · exact harris_fkg_upper T p ha.mono.upper hb.mono.upper hA hB

theorem block_bound (p : unitInterval) (hr : T.dMax ≤ r) :
    Bound p (word 0) (block x (armEvent T word x) r R)
      ((T.percMeasure p).real (block x (armEvent T word x) r R)) :=
  ⟨preserves_block hr, ⟨_, dep_block⟩, measureReal_nonneg, le_rfl⟩

theorem circuit_bound (hd : 0 ≤ d)
    (h : d ≤ (T.percMeasure p).real (AnnulusCircuitEvent T c x r R)) :
    Bound p c (AnnulusCircuitEvent T c x r R) d :=
  ⟨preserves_circuit, ⟨_, dependsOnFinset_annulusCircuit T c x r R⟩, hd, h⟩

/-- Quantitative gluing at a single scale. Both end blocks retain their
original probabilities, including probability one for discarded blocks. -/
theorem one_arm_join_lower (hr : T.dMax ≤ r) (hm : 64 * T.dMax ≤ m)
    (hrm : r / 2 ≤ m) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hmid : q ≤ (T.percMeasure p).real (armEvent T word x (m / 8) (16 * m)))
    (hi : d ≤ (T.percMeasure p).real
      (AnnulusCircuitEvent T (word 0) x (m / 6) (2 * (m / 6))))
    (ho : d ≤ (T.percMeasure p).real
      (AnnulusCircuitEvent T (word 0) x (6 * m) (2 * (6 * m)))) :
    (T.percMeasure p).real (block x (armEvent T word x) r (m / 2)) *
      (T.percMeasure p).real (block x (armEvent T word x) (4 * m) R) * (q * d ^ 2) ≤
      (T.percMeasure p).real (armEvent T word x r R) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by unfold percMeasure; infer_instance
  have h₁ := block_bound (x := x) (word := word) (R := m / 2) p hr
  have h₂ := block_bound (x := x) (word := word) (R := R) p
    (show T.dMax ≤ 4 * m by linarith [T.dMax_nonneg])
  have h₃ : Bound p (word 0) (armEvent T word x (m / 8) (16 * m)) q :=
    ⟨preserves_one, ⟨_, dependsOnFinset_armEvent T word x _ _⟩, hq, hmid⟩
  have h := ((((h₁.inter h₂).inter h₃).inter (circuit_bound hd hi)).inter
    (circuit_bound hd ho)).lower
  rw [sq, ← mul_assoc q, ← mul_assoc, ← mul_assoc]
  exact h.trans (measureReal_mono (one_arm_join_subset hm hrm))

/-! ## Uniform gluing from RSW -/

/-- Only aspect ratio 144 at angle zero and ratio-two circuits are needed.
The thresholds and lower bounds here work for any Bernoulli parameter. -/
theorem one_arm_join_of_crossings {sRect sCirc : ℝ} (hq : 0 < q) (hd : 0 < d)
    (hrect : ∀ (t : ℝ) (y : ℂ), sRect ≤ t →
      q ≤ (T.percMeasure p).real (horizBlackCross T 0 y (144 * t) t) ∧
      q ≤ (T.percMeasure p).real (horizWhiteCross T 0 y (144 * t) t))
    (hcirc : ∀ (c : Bool) (y : ℂ) (t : ℝ), sCirc ≤ t →
      d ≤ (T.percMeasure p).real (AnnulusCircuitEvent T c y t (2 * t)))
    (word : Fin 1 → Bool) (x : ℂ) :
    Join p x (armEvent T word x)
      (max (128 * T.dMax) (max (16 * sRect) (12 * sCirc))) (max 1 (q * d ^ 2)⁻¹) := by
  intro r R m hr _ hrm _
  obtain ⟨hr₁, hr₂⟩ := max_le_iff.mp hr
  obtain ⟨hr₂, hr₃⟩ := max_le_iff.mp hr₂
  have hD := T.dMax_pos
  have hm : 64 * T.dMax ≤ m := by linarith
  have hmid : q ≤ (T.percMeasure p).real (armEvent T word x (m / 8) (16 * m)) :=
    middle_arm_lower p hm (fun y => hrect _ y (by linarith))
  have hj := one_arm_join_lower (R := R) (by linarith) hm hrm hq.le hd.le hmid
    (hcirc _ _ _ (by linarith)) (hcirc _ _ _ (by linarith))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) measureReal_nonneg)
  rw [le_inv_mul_iff₀ (by positivity : 0 < q * d ^ 2), mul_comm (q * d ^ 2)]
  exact hj

/-- The bulk one-arm gluing hypothesis follows at criticality from the
right hand side of `AllScalesRSWStatement`. The same constants apply to
every center and both colors. -/
theorem critical_one_arm_join_of_rsw (T : PeriodicTriangulation)
    (hRSW :
      ∃ (cRSW r₀ : ℝ → ℝ) (c_circ : ℝ),
        (∀ ρ : ℝ, 0 < ρ → 0 < cRSW ρ ∧ cRSW ρ ≤ 1 / 2) ∧
        (∀ ρ : ℝ, 0 < ρ → 10 * (T.dMax + T.dLambda) ≤ r₀ ρ) ∧
        (∀ (ρ θ r : ℝ) (x : ℂ), 0 < ρ → r₀ ρ ≤ r →
          cRSW ρ ≤ (T.critMeasure).real (horizBlackCross T θ x (ρ * r) r) ∧
          (T.critMeasure).real (horizBlackCross T θ x (ρ * r) r) ≤ 1 - cRSW (1 / ρ) ∧
          cRSW ρ ≤ (T.critMeasure).real (horizWhiteCross T θ x (ρ * r) r) ∧
          (T.critMeasure).real (horizWhiteCross T θ x (ρ * r) r) ≤ 1 - cRSW (1 / ρ) ∧
          cRSW ρ ≤ (T.critMeasure).real (vertBlackCross T θ x r (ρ * r)) ∧
          (T.critMeasure).real (vertBlackCross T θ x r (ρ * r)) ≤ 1 - cRSW (1 / ρ) ∧
          cRSW ρ ≤ (T.critMeasure).real (vertWhiteCross T θ x r (ρ * r)) ∧
          (T.critMeasure).real (vertWhiteCross T θ x r (ρ * r)) ≤ 1 - cRSW (1 / ρ)) ∧
        0 < c_circ ∧ c_circ < 1 ∧
        ∀ (b : Bool) (x : ℂ) (r : ℝ), 3 * r₀ 7 ≤ r →
          c_circ ≤ (T.critMeasure).real (AnnulusCircuitEvent T b x r (2 * r))) :
    ∃ s K : ℝ, 4 * T.dMax ≤ s ∧ 1 ≤ K ∧
      ∀ (word : Fin 1 → Bool) (x : ℂ), Join halfParam x (armEvent T word x) s K := by
  obtain ⟨cRSW, r₀, d, hq, _, hrect, hd, _, hcirc⟩ := hRSW
  have h144 : 0 < (144 : ℝ) := by norm_num
  have hcross : ∀ (t : ℝ) (y : ℂ), r₀ 144 ≤ t →
      cRSW 144 ≤ T.critMeasure.real (horizBlackCross T 0 y (144 * t) t) ∧
      cRSW 144 ≤ T.critMeasure.real (horizWhiteCross T 0 y (144 * t) t) := by
    intro t y ht
    have h := hrect 144 0 t y h144 ht
    exact ⟨h.1, h.2.2.1⟩
  refine ⟨_, _, ?_, ?_, one_arm_join_of_crossings (T := T) (p := halfParam)
    (hq _ h144).1 hd hcross hcirc⟩
  · exact le_max_of_le_left (by linarith [T.dMax_nonneg])
  · exact le_max_left _ _

end

end PercolationRSW.Annular
