-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import PercolationRSW.PlanarGeometry

@[expose] public section

/-!
# Trimming annular arms in Proposition 2.16

The endpoints in `IsArmIn` may use adjacent sites as witnesses. Trim only at
interior vertices, retaining the vertex at the cut as a new endpoint. Thus the
two-vertex case needs no width hypothesis. Suffixes preserve outer angles.
For prefixes we keep colors and disjointness but make no claim about new angles.
-/

namespace PercolationRSW

variable {T : PeriodicTriangulation} {U : Set ℂ} {c : Bool} {x : ℂ}
  {r r' R R' : ℝ} {ω : T.V → Bool} {l : List T.V} {D : Finset T.V}

/-! ## Cuts of a single arm -/

/-- Keep a suffix starting at the last interior visit to the new open inner ball.
Index zero is always eligible, since its original witness still works. -/
theorem IsArmInWithDefects.trim_inner (h : IsArmInWithDefects T U c x r R ω D l)
    (hr : r ≤ r') :
    ∃ m, m <:+ l ∧ m.getLast? = l.getLast? ∧ IsArmInWithDefects T U c x r' R ω D m := by
  classical
  obtain ⟨hlen, hnd, hw, hc, hint, hstart, hend⟩ := h
  let S := Finset.univ.filter fun i : Fin l.length =>
    i.val + 1 < l.length ∧ (i.val = 0 ∨ ‖T.pos l[i.val] - x‖ < r')
  have hS : S.Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlen, Or.inl rfl⟩⟩
  let a := S.max' hS
  have ha : a.val + 1 < l.length ∧ (a.val = 0 ∨ ‖T.pos l[a.val] - x‖ < r') :=
    (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hlen' : 2 ≤ (l.drop a.val).length := by rw [List.length_drop]; omega
  refine ⟨l.drop a.val, List.drop_suffix _ _, ?_, hlen', hnd.drop, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.getLast?_drop, ite_eq_right (not_le.mpr a.isLt)]
  · intro i hi
    rw [List.length_drop] at hi
    rw [List.getElem_drop, List.getElem_drop]
    exact hw (a.val + i) (by omega)
  · exact fun v hv => hc v (List.mem_of_mem_drop hv)
  · intro i hi0 hi
    rw [List.length_drop] at hi
    rw [List.getElem_drop]
    refine ⟨?_, (hint (a.val + i) (by omega) (by omega)).2⟩
    by_contra! hbad
    let b : Fin l.length := ⟨a.val + i, by omega⟩
    have hb : b ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, show a.val + i + 1 < l.length by omega,
        Or.inr hbad⟩
    have : a.val + i ≤ a.val := Finset.le_max' S b hb
    omega
  · simp only [List.getElem_drop, Nat.add_zero]
    rcases ha.2 with hzero | hinside
    · obtain ⟨u, hu, hu'⟩ := hstart
      exact ⟨u, by simpa only [hzero] using hu, hu'.trans_le hr⟩
    · exact ⟨_, Or.inl rfl, hinside⟩
  · have hi : a.val + ((l.drop a.val).length - 1) = l.length - 1 := by
      rw [List.length_drop]
      omega
    simpa only [List.getElem_drop, hi] using hend

/-- Keep a prefix ending at the first interior visit to the complement of the
new open outer ball. The original last vertex is always eligible. -/
theorem IsArmInWithDefects.trim_outer (h : IsArmInWithDefects T U c x r R ω D l)
    (hR : R' ≤ R) :
    ∃ m, m <+: l ∧ m.head? = l.head? ∧ IsArmInWithDefects T U c x r R' ω D m := by
  classical
  obtain ⟨hlen, hnd, hw, hc, hint, hstart, hend⟩ := h
  let S := Finset.univ.filter fun i : Fin l.length =>
    0 < i.val ∧ (i.val = l.length - 1 ∨ R' ≤ ‖T.pos l[i.val] - x‖)
  have hS : S.Nonempty :=
    ⟨⟨l.length - 1, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, show 0 < l.length - 1 by omega, Or.inl rfl⟩⟩
  let a := S.min' hS
  have ha : 0 < a.val ∧ (a.val = l.length - 1 ∨ R' ≤ ‖T.pos l[a.val] - x‖) :=
    (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hlen' : (l.take (a.val + 1)).length = a.val + 1 := by
    rw [List.length_take, min_eq_left a.isLt]
  refine ⟨l.take (a.val + 1), List.take_prefix _ _, ?_, by omega, hnd.take, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_take, ite_eq_right (by omega)]
  · intro i hi
    rw [List.getElem_take, List.getElem_take]
    exact hw i (by omega)
  · exact fun v hv => hc v (List.mem_of_mem_take hv)
  · intro i hi0 hi
    rw [List.getElem_take]
    refine ⟨(hint i hi0 (by omega)).1, ?_⟩
    by_contra! hbad
    let b : Fin l.length := ⟨i, by omega⟩
    have hb : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0, Or.inr hbad⟩
    have : a.val ≤ i := Finset.min'_le S b hb
    omega
  · simpa only [List.getElem_take] using hstart
  · have hi : (l.take (a.val + 1)).length - 1 = a.val := by omega
    simp only [List.getElem_take, hi]
    rcases ha.2 with hlast | houtside
    · obtain ⟨w, hw', hw''⟩ := hend
      exact ⟨w, by simpa only [hlast] using hw', hR.trans hw''⟩
    · exact ⟨_, Or.inl rfl, houtside⟩

/-- The two cuts can be composed, keeping a contiguous part of the arm. -/
theorem IsArmInWithDefects.trim (h : IsArmInWithDefects T U c x r R ω D l)
    (hr : r ≤ r') (hR : R' ≤ R) :
    ∃ m, m <:+: l ∧ IsArmInWithDefects T U c x r' R' ω D m := by
  obtain ⟨s, hs, _, hs'⟩ := h.trim_inner hr
  obtain ⟨m, hm, _, hm'⟩ := hs'.trim_outer hR
  exact ⟨m, hm.isInfix.trans hs.isInfix, hm'⟩

theorem isArmInWithDefects_empty_iff :
    IsArmInWithDefects T U c x r R ω ∅ l ↔ IsArmIn T U c x r R ω l := by
  simp [IsArmInWithDefects, IsArmIn]

/-- Increase the inner radius without moving the outer endpoint. -/
theorem IsArmIn.trim_inner (h : IsArmIn T U c x r R ω l) (hr : r ≤ r') :
    ∃ m, m <:+ l ∧ m.getLast? = l.getLast? ∧ IsArmIn T U c x r' R ω m := by
  simpa only [isArmInWithDefects_empty_iff] using
    (isArmInWithDefects_empty_iff.mpr h).trim_inner hr

/-- Decrease the outer radius without moving the inner endpoint. -/
theorem IsArmIn.trim_outer (h : IsArmIn T U c x r R ω l) (hR : R' ≤ R) :
    ∃ m, m <+: l ∧ m.head? = l.head? ∧ IsArmIn T U c x r R' ω m := by
  simpa only [isArmInWithDefects_empty_iff] using
    (isArmInWithDefects_empty_iff.mpr h).trim_outer hR

theorem IsArmIn.trim (h : IsArmIn T U c x r R ω l) (hr : r ≤ r') (hR : R' ≤ R) :
    ∃ m, m <:+: l ∧ IsArmIn T U c x r' R' ω m := by
  simpa only [isArmInWithDefects_empty_iff] using
    (isArmInWithDefects_empty_iff.mpr h).trim hr hR

/-! ## Trimming a family with fixed labels -/

variable {j d : ℕ} {word : Fin j → Bool} {arms : Fin j → List T.V} {φ : ℝ}

private theorem disjoint_arms_of_subset {a : Fin j → List T.V}
    (hd : ∀ i k, i ≠ k → ∀ v ∈ arms i, v ∉ arms k)
    (hs : ∀ i, a i ⊆ arms i) :
    ∀ i k, i ≠ k → ∀ v ∈ a i, v ∉ a k :=
  fun i k hik v hi hk => hd i k hik v (hs i hi) (hs k hk)

/-- Simultaneously trim all arms from the inside, with the same allowed
defects and the same outer endpoints in the same slots. -/
theorem trim_inner_disjoint_arms_with_defects
    (ha : ∀ i, IsArmInWithDefects T U (word i) x r R ω D (arms i))
    (hd : ∀ i k, i ≠ k → ∀ v ∈ arms i, v ∉ arms k) (hr : r ≤ r') :
    ∃ a : Fin j → List T.V,
      (∀ i, IsArmInWithDefects T U (word i) x r' R ω D (a i)) ∧
      (∀ i k, i ≠ k → ∀ v ∈ a i, v ∉ a k) ∧
      (∀ i, a i <:+ arms i) ∧ (∀ i, (a i).getLast? = (arms i).getLast?) := by
  choose a hs hl ha' using fun i => (ha i).trim_inner hr
  exact ⟨a, ha', disjoint_arms_of_subset hd (fun i => (hs i).subset), hs, hl⟩

theorem trim_inner_disjoint_arms
    (ha : ∀ i, IsArmIn T U (word i) x r R ω (arms i))
    (hd : ∀ i k, i ≠ k → ∀ v ∈ arms i, v ∉ arms k) (hr : r ≤ r') :
    ∃ a : Fin j → List T.V,
      (∀ i, IsArmIn T U (word i) x r' R ω (a i)) ∧
      (∀ i k, i ≠ k → ∀ v ∈ a i, v ∉ a k) ∧
      (∀ i, a i <:+ arms i) ∧ (∀ i, (a i).getLast? = (arms i).getLast?) := by
  choose a hs hl ha' using fun i => (ha i).trim_inner hr
  exact ⟨a, ha', disjoint_arms_of_subset hd (fun i => (hs i).subset), hs, hl⟩

/-- Cutting from the outside preserves each original head and color. -/
theorem trim_outer_disjoint_arms
    (ha : ∀ i, IsArmIn T U (word i) x r R ω (arms i))
    (hd : ∀ i k, i ≠ k → ∀ v ∈ arms i, v ∉ arms k) (hR : R' ≤ R) :
    ∃ a : Fin j → List T.V,
      (∀ i, IsArmIn T U (word i) x r R' ω (a i)) ∧
      (∀ i k, i ≠ k → ∀ v ∈ a i, v ∉ a k) ∧
      (∀ i, a i <+: arms i) ∧ (∀ i, (a i).head? = (arms i).head?) := by
  choose a hs hl ha' using fun i => (ha i).trim_outer hR
  exact ⟨a, ha', disjoint_arms_of_subset hd (fun i => (hs i).subset), hs, hl⟩

theorem trim_disjoint_arms_with_defects
    (ha : ∀ i, IsArmInWithDefects T U (word i) x r R ω D (arms i))
    (hd : ∀ i k, i ≠ k → ∀ v ∈ arms i, v ∉ arms k) (hr : r ≤ r') (hR : R' ≤ R) :
    ∃ a : Fin j → List T.V,
      (∀ i, IsArmInWithDefects T U (word i) x r' R' ω D (a i)) ∧
      (∀ i k, i ≠ k → ∀ v ∈ a i, v ∉ a k) ∧ (∀ i, a i <:+: arms i) := by
  choose a hs ha' using fun i => (ha i).trim hr hR
  exact ⟨a, ha', disjoint_arms_of_subset hd (fun i => (hs i).subset), hs⟩

theorem trim_disjoint_arms
    (ha : ∀ i, IsArmIn T U (word i) x r R ω (arms i))
    (hd : ∀ i k, i ≠ k → ∀ v ∈ arms i, v ∉ arms k) (hr : r ≤ r') (hR : R' ≤ R) :
    ∃ a : Fin j → List T.V,
      (∀ i, IsArmIn T U (word i) x r' R' ω (a i)) ∧
      (∀ i k, i ≠ k → ∀ v ∈ a i, v ∉ a k) ∧ (∀ i, a i <:+: arms i) := by
  choose a hs ha' using fun i => (ha i).trim hr hR
  exact ⟨a, ha', disjoint_arms_of_subset hd (fun i => (hs i).subset), hs⟩

/-! ## Ordered events at a fixed outer radius -/

theorem armEvent_mono_inner (hr : r ≤ r') :
    armEvent T word x r R ⊆ armEvent T word x r' R := by
  rintro ω ⟨a, shift, ha, hd, ho⟩
  obtain ⟨b, hb, hd', _, hl⟩ :=
    trim_inner_disjoint_arms (word := fun i => word (i + shift)) ha hd hr
  exact ⟨b, shift, hb, hd', by simpa only [hl] using ho⟩

theorem halfPlaneArmEvent_mono_inner (hr : r ≤ r') :
    halfPlaneArmEvent T φ word x r R ⊆ halfPlaneArmEvent T φ word x r' R := by
  rintro ω ⟨a, ha, hd, ho⟩
  obtain ⟨b, hb, hd', _, hl⟩ := trim_inner_disjoint_arms ha hd hr
  exact ⟨b, hb, hd', by simpa only [hl] using ho⟩

theorem armEventWithDefects_mono_inner (hr : r ≤ r') :
    armEventWithDefects T word d x r R ⊆ armEventWithDefects T word d x r' R := by
  rintro ω ⟨D, a, shift, hD, ha, hd, ho⟩
  obtain ⟨b, hb, hd', _, hl⟩ :=
    trim_inner_disjoint_arms_with_defects (word := fun i => word (i + shift)) ha hd hr
  exact ⟨D, b, shift, hD, hb, hd', by simpa only [hl] using ho⟩

theorem halfPlaneArmEventWithDefects_mono_inner (hr : r ≤ r') :
    halfPlaneArmEventWithDefects T φ word d x r R ⊆
      halfPlaneArmEventWithDefects T φ word d x r' R := by
  rintro ω ⟨D, a, hD, ha, hd, ho⟩
  obtain ⟨b, hb, hd', _, hl⟩ := trim_inner_disjoint_arms_with_defects ha hd hr
  exact ⟨D, b, hD, hb, hd', by simpa only [hl] using ho⟩

/-! ## Unordered arms and restrictions to a subannulus -/

/-- A disjoint family indexed by color slots. There is no relation between
indices and angles. In particular this event can describe a prefix block. -/
def unorderedArmEvent (T : PeriodicTriangulation) (U : Set ℂ) {j : ℕ}
    (word : Fin j → Bool) (x : ℂ) (r R : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ a : Fin j → List T.V,
    (∀ i, IsArmIn T U (word i) x r R ω (a i)) ∧
    (∀ i k, i ≠ k → ∀ v ∈ a i, v ∉ a k)}

theorem unorderedArmEvent_subset (hr : r ≤ r') (hR : R' ≤ R) :
    unorderedArmEvent T U word x r R ⊆ unorderedArmEvent T U word x r' R' := by
  rintro ω ⟨a, ha, hd⟩
  obtain ⟨b, hb, hd', _⟩ := trim_disjoint_arms ha hd hr hR
  exact ⟨b, hb, hd'⟩

/-- Undo the cyclic shift on the witnesses when forgetting the outer order. -/
theorem armEvent_subset_unorderedArmEvent :
    armEvent T word x r R ⊆ unorderedArmEvent T Set.univ word x r R := by
  rintro ω ⟨a, shift, ha, hd, _⟩
  let : NeZero j := ⟨(lt_of_le_of_lt (Nat.zero_le shift.val) shift.isLt).ne'⟩
  let e := Equiv.addRight shift
  refine ⟨fun i => a (e.symm i), fun i => ?_, fun i k hik => hd _ _ (e.symm.injective.ne hik)⟩
  have h : e.symm i + shift = i := e.apply_symm_apply i
  simpa only [h] using ha (e.symm i)

theorem halfPlaneArmEvent_subset_unorderedArmEvent :
    halfPlaneArmEvent T φ word x r R ⊆ unorderedArmEvent T (rotHalfPlane φ) word x r R := by
  rintro ω ⟨a, ha, hd, _⟩
  exact ⟨a, ha, hd⟩

/-- The inner block keeps the word as a multiset of colors. The outer block
keeps its full order. The two radii may be chosen independently. -/
theorem armEvent_subset_blocks (hr : r ≤ r') (hR : R' ≤ R) :
    armEvent T word x r R ⊆
      unorderedArmEvent T Set.univ word x r R' ∩ armEvent T word x r' R :=
  Set.subset_inter
    (armEvent_subset_unorderedArmEvent.trans (unorderedArmEvent_subset le_rfl hR))
    (armEvent_mono_inner hr)

theorem halfPlaneArmEvent_subset_blocks (hr : r ≤ r') (hR : R' ≤ R) :
    halfPlaneArmEvent T φ word x r R ⊆
      unorderedArmEvent T (rotHalfPlane φ) word x r R' ∩ halfPlaneArmEvent T φ word x r' R :=
  Set.subset_inter
    (halfPlaneArmEvent_subset_unorderedArmEvent.trans (unorderedArmEvent_subset le_rfl hR))
    (halfPlaneArmEvent_mono_inner hr)

/-! ## A single color slot -/

variable {w : Fin 1 → Bool}

theorem armEvent_one_eq_unordered :
    armEvent T w x r R = unorderedArmEvent T Set.univ w x r R := by
  refine Set.Subset.antisymm armEvent_subset_unorderedArmEvent ?_
  rintro ω ⟨a, ha, hd⟩
  exact ⟨a, 0, by simpa using ha, hd, fun i k hik => by omega⟩

theorem halfPlaneArmEvent_one_eq_unordered :
    halfPlaneArmEvent T φ w x r R = unorderedArmEvent T (rotHalfPlane φ) w x r R := by
  refine Set.Subset.antisymm halfPlaneArmEvent_subset_unorderedArmEvent ?_
  rintro ω ⟨a, ha, hd⟩
  exact ⟨a, ha, hd, fun i k hik => by omega⟩

theorem armEvent_one_subset (hr : r ≤ r') (hR : R' ≤ R) :
    armEvent T w x r R ⊆ armEvent T w x r' R' := by
  rw [armEvent_one_eq_unordered, armEvent_one_eq_unordered]
  exact unorderedArmEvent_subset hr hR

theorem halfPlaneArmEvent_one_subset (hr : r ≤ r') (hR : R' ≤ R) :
    halfPlaneArmEvent T φ w x r R ⊆ halfPlaneArmEvent T φ w x r' R' := by
  rw [halfPlaneArmEvent_one_eq_unordered, halfPlaneArmEvent_one_eq_unordered]
  exact unorderedArmEvent_subset hr hR

theorem armEventWithDefects_one_subset (hr : r ≤ r') (hR : R' ≤ R) :
    armEventWithDefects T w d x r R ⊆ armEventWithDefects T w d x r' R' := by
  rintro ω ⟨D, a, shift, hD, ha, hd, _⟩
  obtain ⟨b, hb, hd', _⟩ :=
    trim_disjoint_arms_with_defects (word := fun i => w (i + shift)) ha hd hr hR
  exact ⟨D, b, shift, hD, hb, hd', fun i k hik => by omega⟩

theorem halfPlaneArmEventWithDefects_one_subset (hr : r ≤ r') (hR : R' ≤ R) :
    halfPlaneArmEventWithDefects T φ w d x r R ⊆
      halfPlaneArmEventWithDefects T φ w d x r' R' := by
  rintro ω ⟨D, a, hD, ha, hd, _⟩
  obtain ⟨b, hb, hd', _⟩ := trim_disjoint_arms_with_defects ha hd hr hR
  exact ⟨D, b, hD, hb, hd', fun i k hik => by omega⟩

/-! ## Finite supports for two separated blocks

Padding by one edge at both ends suffices as soon as the width is at least
one maximal edge. The half-open bound at the outer end is important for
disjointness at a gap of exactly two maximal edges.
-/

namespace ArmLanding

private theorem radius_step {u v : T.V} (h : T.G.Adj u v) (x : ℂ) :
    ‖T.pos u - x‖ ≤ ‖T.pos v - x‖ + T.dMax := by
  calc
    ‖T.pos u - x‖ ≤ ‖T.pos u - T.pos v‖ + ‖T.pos v - x‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (T.pos u - T.pos v) (T.pos v - x)
    _ ≤ _ := by linarith [T.edge_dist_le_dMax h]

/-- Every site of a witness belongs to the padded finite annulus, even if
the list has just two vertices and both endpoint tests use neighbors. -/
theorem mem_annulus_of_arm (h : IsArmInWithDefects T U c x r R ω D l)
    (hwidth : r + T.dMax ≤ R) {v : T.V} (hv : v ∈ l) :
    v ∈ T.annulusVertsFinset x (r - T.dMax) (R + T.dMax) := by
  obtain ⟨hlen, _, hw, _, hint, ⟨u, hu, hu'⟩, ⟨w, hw', hw''⟩⟩ := h
  have hnonneg := T.dMax_nonneg
  -- All except the last have radius strictly less than R.
  have upper (i : ℕ) (hi : i + 1 < l.length) : ‖T.pos l[i] - x‖ < R := by
    by_cases h0 : i = 0
    · subst i
      rcases hu with rfl | hstep
      · linarith
      · linarith [radius_step hstep.symm x]
    exact (hint i (by omega) hi).2
  -- All except the first have radius at least r.
  have lower (i : ℕ) (hi0 : 0 < i) (hi : i < l.length) : r ≤ ‖T.pos l[i] - x‖ := by
    by_cases hi' : i + 1 < l.length
    · exact (hint i hi0 hi').1
    have heq : i = l.length - 1 := by omega
    simp only [heq]
    rcases hw' with rfl | hstep
    · linarith
    · linarith [radius_step hstep x]
  have mem {a b : T.V} (hab : T.G.Adj a b)
      (hlo : r - T.dMax ≤ ‖T.pos a - x‖) (hhi : ‖T.pos a - x‖ < R + T.dMax) :
      a ∈ T.annulusVertsFinset x (r - T.dMax) (R + T.dMax) :=
    Finset.mem_filter.mpr ⟨T.mem_ballVertsFinset_of_adj x _ hab hhi.le, hlo, hhi⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  cases i with
  | zero =>
    have hstep := hw 0 (by omega)
    exact mem hstep (by linarith [lower 1 (by omega) (by omega), radius_step hstep.symm x])
      (by linarith [upper 0 (by omega)])
  | succ i =>
    have hstep := (hw i hi).symm
    exact mem hstep (by linarith [lower (i + 1) (by omega) hi])
      (by linarith [upper i hi, radius_step hstep x])

/-- Both the configuration and the defect set may be restricted to the
annular support. Outside the support neither one affects this witness. -/
theorem transfer_arm {ω' : T.V → Bool} {D' : Finset T.V}
    (h : IsArmInWithDefects T U c x r R ω D l) (hwidth : r + T.dMax ≤ R)
    (he : ∀ v ∈ T.annulusVertsFinset x (r - T.dMax) (R + T.dMax), ω v = ω' v)
    (hd : ∀ v ∈ T.annulusVertsFinset x (r - T.dMax) (R + T.dMax), v ∈ D → v ∈ D') :
    IsArmInWithDefects T U c x r R ω' D' l := by
  have hs := fun {v} (hv : v ∈ l) => mem_annulus_of_arm h hwidth hv
  obtain ⟨hn, hnd, hw, hc, hint, hstart, hend⟩ := h
  refine ⟨hn, hnd, hw, ?_, hint, hstart, hend⟩
  intro v hv
  rw [← he v (hs hv)]
  exact ⟨(hc v hv).1.imp_right (hd v (hs hv)), (hc v hv).2⟩

theorem arm_with_defects_congr {ω' : T.V → Bool} (hwidth : r + T.dMax ≤ R)
    (he : ∀ v ∈ T.annulusVertsFinset x (r - T.dMax) (R + T.dMax), ω v = ω' v) :
    IsArmInWithDefects T U c x r R ω D l ↔ IsArmInWithDefects T U c x r R ω' D l :=
  ⟨fun h => transfer_arm h hwidth he (fun _ _ => id),
   fun h => transfer_arm h hwidth (fun v hv => (he v hv).symm) (fun _ _ => id)⟩

theorem arm_congr {ω' : T.V → Bool} (hwidth : r + T.dMax ≤ R)
    (he : ∀ v ∈ T.annulusVertsFinset x (r - T.dMax) (R + T.dMax), ω v = ω' v) :
    IsArmIn T U c x r R ω l ↔ IsArmIn T U c x r R ω' l := by
  simp only [← isArmInWithDefects_empty_iff, arm_with_defects_congr hwidth he]

theorem depends_unordered (hwidth : r + T.dMax ≤ R) :
    DependsOnFinset (unorderedArmEvent T U word x r R)
      (T.annulusVertsFinset x (r - T.dMax) (R + T.dMax)) := by
  intro ω ω' he
  simp only [unorderedArmEvent, Set.mem_ofPred_eq, arm_congr hwidth he]

theorem depends_bulk (hwidth : r + T.dMax ≤ R) :
    DependsOnFinset (armEvent T word x r R)
      (T.annulusVertsFinset x (r - T.dMax) (R + T.dMax)) := by
  intro ω ω' he
  simp only [armEvent, Set.mem_ofPred_eq, arm_congr hwidth he]

theorem depends_halfPlane (hwidth : r + T.dMax ≤ R) :
    DependsOnFinset (halfPlaneArmEvent T φ word x r R)
      (T.annulusVertsFinset x (r - T.dMax) (R + T.dMax)) := by
  intro ω ω' he
  simp only [halfPlaneArmEvent, Set.mem_ofPred_eq, arm_congr hwidth he]

theorem depends_bulk_with_defects (hwidth : r + T.dMax ≤ R) :
    DependsOnFinset (armEventWithDefects T word d x r R)
      (T.annulusVertsFinset x (r - T.dMax) (R + T.dMax)) := by
  intro ω ω' he
  simp only [armEventWithDefects, Set.mem_ofPred_eq, arm_with_defects_congr hwidth he]

theorem depends_halfPlane_with_defects (hwidth : r + T.dMax ≤ R) :
    DependsOnFinset (halfPlaneArmEventWithDefects T φ word d x r R)
      (T.annulusVertsFinset x (r - T.dMax) (R + T.dMax)) := by
  intro ω ω' he
  simp only [halfPlaneArmEventWithDefects, Set.mem_ofPred_eq, arm_with_defects_congr hwidth he]

/-! ## Independent inner and outer blocks -/

open MeasureTheory

variable {s t : ℝ}

theorem disjoint_supports (hgap : s + 2 * T.dMax ≤ t) :
    Disjoint (T.annulusVertsFinset x (r - T.dMax) (s + T.dMax))
      (T.annulusVertsFinset x (t - T.dMax) (R + T.dMax)) := by
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  have hlo : t - T.dMax ≤ ‖T.pos v - x‖ := (Finset.mem_filter.mp hv').2.1
  have hhi : ‖T.pos v - x‖ < s + T.dMax := (Finset.mem_filter.mp hv).2.2
  linarith

theorem prob_le_mul_of_blocks (p : unitInterval) {A B C : Set (T.V → Bool)}
    (hgap : s + 2 * T.dMax ≤ t) (ha : A ⊆ B ∩ C)
    (hb : DependsOnFinset B (T.annulusVertsFinset x (r - T.dMax) (s + T.dMax)))
    (hc : DependsOnFinset C (T.annulusVertsFinset x (t - T.dMax) (R + T.dMax))) :
    (T.percMeasure p).real A ≤ (T.percMeasure p).real B * (T.percMeasure p).real C := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure
    infer_instance
  rw [← percMeasure_inter_eq_mul_of_disjoint T p (disjoint_supports hgap) hb hc]
  exact measureReal_mono ha

/-- Two-block upper bound for any word. Only the outer factor carries
the order constraint on the endpoints. -/
theorem bulk_le_mul (p : unitInterval) (hin : r + T.dMax ≤ s)
    (hgap : s + 2 * T.dMax ≤ t) (hout : t + T.dMax ≤ R) :
    (T.percMeasure p).real (armEvent T word x r R) ≤
      (T.percMeasure p).real (unorderedArmEvent T Set.univ word x r s) *
      (T.percMeasure p).real (armEvent T word x t R) :=
  prob_le_mul_of_blocks p hgap
    (armEvent_subset_blocks (by linarith [T.dMax_nonneg]) (by linarith [T.dMax_nonneg]))
    (depends_unordered hin) (depends_bulk hout)

theorem halfPlane_le_mul (p : unitInterval) (hin : r + T.dMax ≤ s)
    (hgap : s + 2 * T.dMax ≤ t) (hout : t + T.dMax ≤ R) :
    (T.percMeasure p).real (halfPlaneArmEvent T φ word x r R) ≤
      (T.percMeasure p).real (unorderedArmEvent T (rotHalfPlane φ) word x r s) *
      (T.percMeasure p).real (halfPlaneArmEvent T φ word x t R) :=
  prob_le_mul_of_blocks p hgap
    (halfPlaneArmEvent_subset_blocks (by linarith [T.dMax_nonneg]) (by linarith [T.dMax_nonneg]))
    (depends_unordered hin) (depends_halfPlane hout)

/-- For one arm the two factors are both the original ordered events. -/
theorem bulk_one_le_mul (p : unitInterval) (hin : r + T.dMax ≤ s)
    (hgap : s + 2 * T.dMax ≤ t) (hout : t + T.dMax ≤ R) :
    (T.percMeasure p).real (armEvent T w x r R) ≤
      (T.percMeasure p).real (armEvent T w x r s) *
      (T.percMeasure p).real (armEvent T w x t R) := by
  simpa only [← armEvent_one_eq_unordered] using
    bulk_le_mul (word := w) (x := x) p hin hgap hout

theorem halfPlane_one_le_mul (p : unitInterval) (hin : r + T.dMax ≤ s)
    (hgap : s + 2 * T.dMax ≤ t) (hout : t + T.dMax ≤ R) :
    (T.percMeasure p).real (halfPlaneArmEvent T φ w x r R) ≤
      (T.percMeasure p).real (halfPlaneArmEvent T φ w x r s) *
      (T.percMeasure p).real (halfPlaneArmEvent T φ w x t R) := by
  simpa only [← halfPlaneArmEvent_one_eq_unordered] using
    halfPlane_le_mul (word := w) (φ := φ) (x := x) p hin hgap hout

end ArmLanding

end PercolationRSW
