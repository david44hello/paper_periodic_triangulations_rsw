-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ArmLanding
public import PercolationRSW.ArmCorridors
public import PercolationRSW.ArmsAndPlugs
public import PercolationRSW.PlanarCrossings
public import PercolationRSW.RadialArmSeparation
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Recoding ordered arms

Exact color interchange at criticality and transport by lattice translations.
The finite support estimates also cover two-vertex arms in thin annuli.

* `exists_maximizer` places an actual maximizing center near any target.
* `alphaArm_le_landingWalks_of_sep` uses endpoint separation and retains
  the original walks in a padded annulus about the target.
* `alphaArm_le_fixed_of_prepared` cuts at the target circles and recovers
  cyclic order from landing control on a thin band. For two prescribed
  landing windows use `alphaArm_le_separated_of_preparedEnds`.
* `alphaArm_le_fixed_of_excursion` isolates a possible loss from long
  excursions. It gives a positive comparison factor when ε < q.
* `prepared_lower_of_rsw` establishes preparation for R ≤ 256r.
-/

namespace PercolationRSW.ArmRecoding

open MeasureTheory PeriodicTriangulation

variable {T : PeriodicTriangulation} {j : ℕ} {word : Fin j → Bool} {x y : ℂ}
  {r R φ : ℝ} {ω : T.V → Bool} {U : Set ℂ} {l : List T.V} {c : Bool}
  {I O : Fin j → AngleArc}

/-! ## Finite support, without a lower bound on the width -/

theorem arm_mem_ball (h : IsArmIn T U c x r R ω l) {v : T.V} (hv : v ∈ l) :
    v ∈ T.ballVertsFinset x (max r R + 2 * T.dMax) := by
  obtain ⟨hlen, _, hw, _, hint, ⟨u, hu, hu'⟩, _⟩ := h
  have hd := T.dMax_nonneg
  have bound (i : ℕ) (hi : i + 1 < l.length) :
      ‖T.pos l[i] - x‖ ≤ max r R + T.dMax := by
    by_cases hi0 : i = 0
    · subst i
      rcases hu with rfl | ha
      · linarith [le_max_left r R]
      have ht := norm_add_le (T.pos (l[0]'(by omega)) - T.pos u) (T.pos u - x)
      rw [sub_add_sub_cancel] at ht
      linarith [le_max_left r R, T.edge_dist_le_dMax ha.symm]
    linarith [(hint i (by omega) hi).2, le_max_right r R]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  cases i with
  | zero =>
    exact T.mem_ballVertsFinset_of_adj x _ (hw 0 (by omega)) (by linarith [bound 0 (by omega)])
  | succ i =>
    have ha := (hw i hi).symm
    have ht := norm_add_le (T.pos l[i + 1] - T.pos l[i]) (T.pos l[i] - x)
    rw [sub_add_sub_cancel] at ht
    exact T.mem_ballVertsFinset_of_adj x _ ha
      (by linarith [bound i hi, T.edge_dist_le_dMax ha])

theorem arm_congr {ω' : T.V → Bool}
    (he : ∀ v ∈ T.ballVertsFinset x (max r R + 2 * T.dMax), ω v = ω' v) :
    IsArmIn T U c x r R ω l ↔ IsArmIn T U c x r R ω' l := by
  have transfer {a b : T.V → Bool}
      (hab : ∀ v ∈ T.ballVertsFinset x (max r R + 2 * T.dMax), a v = b v)
      (h : IsArmIn T U c x r R a l) : IsArmIn T U c x r R b l := by
    have hm := fun {v} (hv : v ∈ l) => arm_mem_ball h hv
    obtain ⟨hn, hnd, hw, hc, hi, hs, ht⟩ := h
    refine ⟨hn, hnd, hw, ?_, hi, hs, ht⟩
    intro v hv
    rw [← hab v (hm hv)]
    exact hc v hv
  exact ⟨transfer he, transfer (fun v hv => (he v hv).symm)⟩

theorem depends_bulk : DependsOnFinset (armEvent T word x r R)
    (T.ballVertsFinset x (max r R + 2 * T.dMax)) :=
  dependsOnFinset_armEvent T word x r R

theorem depends_halfPlane : DependsOnFinset (halfPlaneArmEvent T φ word x r R)
    (T.ballVertsFinset x (max r R + 2 * T.dMax)) := by
  intro ω ω' he
  simp only [halfPlaneArmEvent, Set.mem_ofPred_eq, arm_congr he]

theorem depends_separated : DependsOnFinset (armEventSeparated T word I O x r R)
    (T.ballVertsFinset x (max r R + 2 * T.dMax)) := by
  intro ω ω' he
  simp only [armEventSeparated, Set.mem_ofPred_eq, arm_congr he]

theorem depends_halfPlane_separated :
    DependsOnFinset (halfPlaneArmEventSeparated T φ word I O x r R)
      (T.ballVertsFinset x (max r R + 2 * T.dMax)) := by
  intro ω ω' he
  simp only [halfPlaneArmEventSeparated, Set.mem_ofPred_eq, arm_congr he]

/-! ## Interchanging the two colors retains the lists and their order -/

theorem arm_flip : IsArmIn T U c x r R (flipConfig ω) l ↔ IsArmIn T U (!c) x r R ω l := by
  have eq (b : Bool) : (!b) = c ↔ b = (!c) := by cases b <;> cases c <;> decide
  simp only [IsArmIn, flipConfig, eq]

theorem armEvent_flip :
    flipConfig ⁻¹' armEvent T word x r R = armEvent T (fun i => !word i) x r R := by
  ext ω
  simp only [Set.mem_preimage, armEvent, Set.mem_ofPred_eq, arm_flip]

theorem halfPlaneArmEvent_flip :
    flipConfig ⁻¹' halfPlaneArmEvent T φ word x r R =
      halfPlaneArmEvent T φ (fun i => !word i) x r R := by
  ext ω
  simp only [Set.mem_preimage, halfPlaneArmEvent, Set.mem_ofPred_eq, arm_flip]

theorem armEventSeparated_flip :
    flipConfig ⁻¹' armEventSeparated T word I O x r R =
      armEventSeparated T (fun i => !word i) I O x r R := by
  ext ω
  simp only [Set.mem_preimage, armEventSeparated, Set.mem_ofPred_eq, arm_flip]

theorem halfPlaneArmEventSeparated_flip :
    flipConfig ⁻¹' halfPlaneArmEventSeparated T φ word I O x r R =
      halfPlaneArmEventSeparated T φ (fun i => !word i) I O x r R := by
  ext ω
  simp only [Set.mem_preimage, halfPlaneArmEventSeparated, Set.mem_ofPred_eq, arm_flip]

theorem crit_armEvent_flip :
    T.critMeasure.real (armEvent T (fun i => !word i) x r R) =
      T.critMeasure.real (armEvent T word x r R) := by
  rw [← armEvent_flip, critMeasure_flip_eq T depends_bulk]

theorem crit_halfPlaneArmEvent_flip :
    T.critMeasure.real (halfPlaneArmEvent T φ (fun i => !word i) x r R) =
      T.critMeasure.real (halfPlaneArmEvent T φ word x r R) := by
  rw [← halfPlaneArmEvent_flip, critMeasure_flip_eq T depends_halfPlane]

theorem crit_armEventSeparated_flip :
    T.critMeasure.real (armEventSeparated T (fun i => !word i) I O x r R) =
      T.critMeasure.real (armEventSeparated T word I O x r R) := by
  rw [← armEventSeparated_flip, critMeasure_flip_eq T depends_separated]

theorem crit_halfPlaneArmEventSeparated_flip :
    T.critMeasure.real (halfPlaneArmEventSeparated T φ (fun i => !word i) I O x r R) =
      T.critMeasure.real (halfPlaneArmEventSeparated T φ word I O x r R) := by
  rw [← halfPlaneArmEventSeparated_flip, critMeasure_flip_eq T depends_halfPlane_separated]

theorem alphaArm_flip (T : PeriodicTriangulation) (word : Fin j → Bool) (r R : ℝ) :
    alphaArm T halfParam (fun i => !word i) r R = alphaArm T halfParam word r R := by
  unfold alphaArm
  split
  · rfl
  exact congrArg iSup (funext fun _ => crit_armEvent_flip)

theorem alphaHalfPlane_flip (T : PeriodicTriangulation) (φ : ℝ) (word : Fin j → Bool) (r R : ℝ) :
    alphaHalfPlane T halfParam φ (fun i => !word i) r R = alphaHalfPlane T halfParam φ word r R := by
  unfold alphaHalfPlane
  split
  · rfl
  exact congrArg iSup (funext fun _ => crit_halfPlaneArmEvent_flip)

theorem word5PolyDual_eq_flip : word5PolyDual = fun i => !word5Poly i :=
  funext (by decide : ∀ i : Fin 5, word5PolyDual i = (!word5Poly i))

theorem alphaArm_word5PolyDual (T : PeriodicTriangulation) (r R : ℝ) :
    alphaArm T halfParam word5PolyDual r R = alphaArm T halfParam word5Poly r R := by
  rw [word5PolyDual_eq_flip, alphaArm_flip]

theorem alphaHalfPlane_word5PolyDual (T : PeriodicTriangulation) (φ r R : ℝ) :
    alphaHalfPlane T halfParam φ word5PolyDual r R = alphaHalfPlane T halfParam φ word5Poly r R := by
  rw [word5PolyDual_eq_flip, alphaHalfPlane_flip]

theorem word2WB_eq_flip : word2WB = fun i => !word2BW i :=
  funext (by decide : ∀ i : Fin 2, word2WB i = (!word2BW i))

theorem alphaArm_word2WB (T : PeriodicTriangulation) (r R : ℝ) :
    alphaArm T halfParam word2WB r R = alphaArm T halfParam word2BW r R := by
  rw [word2WB_eq_flip, alphaArm_flip]

theorem alphaHalfPlane_word2WB (T : PeriodicTriangulation) (φ r R : ℝ) :
    alphaHalfPlane T halfParam φ word2WB r R = alphaHalfPlane T halfParam φ word2BW r R := by
  rw [word2WB_eq_flip, alphaHalfPlane_flip]

theorem word3WBW_eq_flip : word3WBW = fun i => !word3BWB i :=
  funext (by decide : ∀ i : Fin 3, word3WBW i = (!word3BWB i))

theorem alphaArm_word3WBW (T : PeriodicTriangulation) (r R : ℝ) :
    alphaArm T halfParam word3WBW r R = alphaArm T halfParam word3BWB r R := by
  rw [word3WBW_eq_flip, alphaArm_flip]

theorem alphaHalfPlane_word3WBW (T : PeriodicTriangulation) (φ r R : ℝ) :
    alphaHalfPlane T halfParam φ word3WBW r R = alphaHalfPlane T halfParam φ word3BWB r R := by
  rw [word3WBW_eq_flip, alphaHalfPlane_flip]

theorem word1W_eq_flip : word1W = fun i => !word1B i :=
  funext (by decide : ∀ i : Fin 1, word1W i = (!word1B i))

theorem alphaArm_word1W (T : PeriodicTriangulation) (r R : ℝ) :
    alphaArm T halfParam word1W r R = alphaArm T halfParam word1B r R := by
  rw [word1W_eq_flip, alphaArm_flip]

theorem alphaHalfPlane_word1W (T : PeriodicTriangulation) (φ r R : ℝ) :
    alphaHalfPlane T halfParam φ word1W r R = alphaHalfPlane T halfParam φ word1B r R := by
  rw [word1W_eq_flip, alphaHalfPlane_flip]

/-- The literal one-letter words used for the two corner errors in the
four-arm estimate have the same probability. -/
theorem alphaArm_one_color (T : PeriodicTriangulation) (c : Bool) (r R : ℝ) :
    alphaArm T halfParam (fun _ : Fin 1 => c) r R = alphaArm T halfParam word1B r R := by
  cases c
  · rw [show (fun _ : Fin 1 => false) = word1W from funext (by decide)]
    exact alphaArm_word1W T r R
  · rw [show (fun _ : Fin 1 => true) = word1B from funext (by decide)]

/-! ## Cyclic relabeling of the bulk word -/

theorem armEvent_rotate (k : Fin j) :
    armEvent T (fun i => word (i + k)) x r R = armEvent T word x r R := by
  have : NeZero j := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt)⟩
  ext ω
  constructor
  · rintro ⟨b, s, hb, hd, ho⟩
    exact ⟨b, s + k, fun i => by rw [← add_assoc]; exact hb i, hd, ho⟩
  · rintro ⟨b, s, hb, hd, ho⟩
    refine ⟨b, s - k, ?_, hd, ho⟩
    intro i
    simpa only [add_assoc, sub_add_cancel] using hb i

theorem alphaArm_rotate (T : PeriodicTriangulation) (p : unitInterval)
    (word : Fin j → Bool) (k : Fin j) (r R : ℝ) :
    alphaArm T p (fun i => word (i + k)) r R = alphaArm T p word r R := by
  simp only [alphaArm, armEvent_rotate]

/-- For the four alternating arms the color complement is already a rotation.
This is an event identity at every parameter. -/
theorem armEvent_word4Alt_flip :
    flipConfig ⁻¹' armEvent T word4Alt x r R = armEvent T word4Alt x r R := by
  have he : (fun i => !word4Alt i) = fun i => word4Alt (i + 1) :=
    funext (by decide : ∀ i : Fin 4, (!word4Alt i) = word4Alt (i + 1))
  rw [armEvent_flip, he, armEvent_rotate]

/-! ## Bulk translation with both landing conditions -/

noncomputable def period (T : PeriodicTriangulation) (a : ℤ × ℤ) : ℂ :=
  a.1 * T.v₁ + a.2 * T.v₂

theorem relative (T : PeriodicTriangulation) (a : ℤ × ℤ) (v : T.V) (x : ℂ) :
    T.pos (T.shiftV a v) - (x + period T a) = T.pos v - x := by
  rw [T.shiftV_pos]
  unfold period
  abel

theorem shift_arm (a : ℤ × ℤ) (h : IsArmIn T Set.univ c x r R (shiftConfig T a ω) l) :
    IsArmIn T Set.univ c (x + period T a) r R ω (l.map (T.shiftV a)) := by
  obtain ⟨hl, hn, hw, hc, hi, ⟨u, hu, hu'⟩, v, hv, hv'⟩ := h
  refine ⟨by simpa using hl, hn.map (T.shiftV_bijective a).injective, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h
    simp only [List.length_map] at h
    simp only [List.getElem_map, T.shiftV_adj]
    exact hw i h
  · intro w h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    exact ⟨(hc q hq).1, trivial⟩
  · intro i hi₀ hi'
    simp only [List.length_map] at hi'
    simp only [List.getElem_map, relative]
    exact hi i hi₀ hi'
  · refine ⟨T.shiftV a u, ?_, by rwa [relative]⟩
    simp only [List.getElem_map, T.shiftV_adj]
    exact hu.imp (congrArg (T.shiftV a)) id
  · refine ⟨T.shiftV a v, ?_, by rwa [relative]⟩
    simp only [List.length_map, List.getElem_map, T.shiftV_adj]
    exact hv.imp (congrArg (T.shiftV a)) id

private theorem mapped_disjoint (a : ℤ × ℤ) {b : Fin j → List T.V}
    (hd : ∀ i k, i ≠ k → ∀ v ∈ b i, v ∉ b k) :
    ∀ i k, i ≠ k → ∀ v ∈ (b i).map (T.shiftV a), v ∉ (b k).map (T.shiftV a) := by
  intro i k hik v hv hv'
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  obtain ⟨w, hw, he⟩ := List.mem_map.mp hv'
  obtain rfl := (T.shiftV_bijective a).injective he
  exact hd i k hik _ hu hw

private theorem mapped_endpoint {f : T.V → T.V} {o : Option T.V} {v : T.V}
    (h : v ∈ o.map f) : ∃ u ∈ o, f u = v := by
  cases o with
  | none => simp at h
  | some u => exact ⟨u, rfl, Option.some.inj h⟩

private theorem translation_eq (E : ℂ → Set (T.V → Bool))
    (h : ∀ (a : ℤ × ℤ) (z : ℂ), shiftConfig T a ⁻¹' E z ⊆ E (z + period T a))
    (a : ℤ × ℤ) : shiftConfig T a ⁻¹' E x = E (x + period T a) := by
  refine Set.Subset.antisymm (h a x) ?_
  intro ω hω
  have he : shiftConfig T (-a) (shiftConfig T a ω) = ω := by
    funext v
    simp only [shiftConfig, T.shiftV_add_neg_cancel]
  have hx : x + period T a + period T (-a) = x := by
    simp [period]
    ring
  have h' : shiftConfig T a ω ∈ shiftConfig T (-a) ⁻¹' E (x + period T a) := by
    rwa [Set.mem_preimage, he]
  have hm := h (-a) (x + period T a) h'
  rwa [hx] at hm

theorem preimage_armEvent (a : ℤ × ℤ) :
    shiftConfig T a ⁻¹' armEvent T word x r R = armEvent T word (x + period T a) r R := by
  refine translation_eq (fun z => armEvent T word z r R) ?_ a
  rintro b z ω ⟨arms, s, h, hd, ho⟩
  refine ⟨fun i => (arms i).map (T.shiftV b), s, fun i => shift_arm b (h i),
    mapped_disjoint b hd, ?_⟩
  intro i k hik v hv w hw
  rw [List.getLast?_map] at hv hw
  obtain ⟨u, hu, rfl⟩ := mapped_endpoint hv
  obtain ⟨q, hq, rfl⟩ := mapped_endpoint hw
  rw [relative, relative]
  exact ho i k hik _ hu _ hq

theorem preimage_armEventSeparated (a : ℤ × ℤ) :
    shiftConfig T a ⁻¹' armEventSeparated T word I O x r R =
      armEventSeparated T word I O (x + period T a) r R := by
  refine translation_eq (fun z => armEventSeparated T word I O z r R) ?_ a
  rintro b z ω ⟨arms, h, hd, hi, ho⟩
  refine ⟨fun i => (arms i).map (T.shiftV b), fun i => shift_arm b (h i),
    mapped_disjoint b hd, ?_, ?_⟩
  · intro i v hv
    rw [List.head?_map] at hv
    obtain ⟨u, hu, rfl⟩ := mapped_endpoint hv
    rw [relative]
    exact hi i u hu
  · intro i v hv
    rw [List.getLast?_map] at hv
    obtain ⟨u, hu, rfl⟩ := mapped_endpoint hv
    rw [relative]
    exact ho i u hu

variable {p : unitInterval}

theorem prob_armEvent_shift (a : ℤ × ℤ) :
    (T.percMeasure p).real (armEvent T word (x + period T a) r R) =
      (T.percMeasure p).real (armEvent T word x r R) := by
  rw [← preimage_armEvent, percMeasure_shift_eq T p a depends_bulk]

theorem prob_armEventSeparated_shift (a : ℤ × ℤ) :
    (T.percMeasure p).real (armEventSeparated T word I O (x + period T a) r R) =
      (T.percMeasure p).real (armEventSeparated T word I O x r R) := by
  rw [← preimage_armEventSeparated, percMeasure_shift_eq T p a depends_separated]

theorem exists_period_near (T : PeriodicTriangulation) (x y : ℂ) :
    ∃ a : ℤ × ℤ, ‖x + period T a - y‖ ≤ T.dLambda := by
  obtain ⟨a, ha⟩ := exists_lattice_approx T (y - x)
  refine ⟨a, ?_⟩
  rw [show x + period T a - y = period T a - (y - x) by abel]
  exact ha

/-- Any uniform estimate for centers within one lattice diameter of y is
already an estimate for the full supremum. -/
theorem alphaArm_le_of_near (hrR : r < R) (y : ℂ) {B : ℝ}
    (h : ∀ z : ℂ, ‖z - y‖ ≤ T.dLambda →
      (T.percMeasure p).real (armEvent T word z r R) ≤ B) :
    alphaArm T p word r R ≤ B := by
  rw [alphaArm, ite_eq_right hrR.not_ge]
  refine ciSup_le fun x => ?_
  obtain ⟨a, ha⟩ := exists_period_near T x y
  rw [← prob_armEvent_shift a]
  exact h _ ha

theorem prob_armEvent_le_alpha (hrR : r < R) :
    (T.percMeasure p).real (armEvent T word x r R) ≤ alphaArm T p word r R := by
  have : IsProbabilityMeasure (T.percMeasure p) := by unfold percMeasure; infer_instance
  rw [alphaArm, ite_eq_right hrR.not_ge]
  have hb : BddAbove (Set.range fun z : ℂ =>
      (T.percMeasure p).real (armEvent T word z r R)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  exact le_ciSup hb x

/-- Supply the dual bounds and common finite support in the near-return
argument of ArmsAndPlugs directly from the two bulk suprema. -/
theorem near_return_of_alpha (T : PeriodicTriangulation)
    (hReimer : ReimerInequality T halfParam)
    {r₅ C₅ C₁ c₁ : ℝ} (hr₅ : 1 ≤ r₅) (hC₅ : 0 < C₅) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁)
    (h5 : ∀ {r R : ℝ}, r₅ ≤ r → r < R → alphaArm T halfParam word5Poly r R ≤ C₅ * (r / R) ^ 2)
    (h1 : ∀ {r R : ℝ}, r₅ ≤ r → r < R → alphaArm T halfParam word1B r R ≤ C₁ * (r / R) ^ c₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℂ) {s S : ℝ}, r₅ ≤ s → s < S →
      T.critMeasure.real (nearReturnWitness T x s S) ≤ C * (s / S) ^ (2 + c₁) := by
  apply near_return_witness_bound T hReimer hr₅ hC₅ hC₁ hc₁
  · exact fun hr hR => (prob_armEvent_le_alpha hR).trans (h5 hr hR)
  · intro x r R hr hR
    refine (prob_armEvent_le_alpha hR).trans ?_
    rw [alphaArm_word5PolyDual]
    exact h5 hr hR
  · exact fun hr hR => (prob_armEvent_le_alpha hR).trans (h1 hr hR)
  · intro x r R hr hR
    refine (prob_armEvent_le_alpha hR).trans ?_
    rw [alphaArm_word1W]
    exact h1 hr hR
  · exact fun _ _ _ => ⟨_, depends_bulk, depends_bulk, depends_bulk, depends_bulk⟩

/-! ## A maximizing center can be chosen near any target -/

private theorem triangle (a b c : ℂ) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  simpa only [dist_eq_norm] using dist_triangle a b c

private theorem ball_subset {M D : ℝ} (h : ‖x - y‖ ≤ D) :
    T.ballVertsFinset x M ⊆ T.ballVertsFinset y (M + D) := by
  intro v hv
  unfold ballVertsFinset at hv
  obtain ⟨hall, hdist⟩ := Finset.mem_filter.mp hv
  obtain ⟨a, _, ht⟩ := Finset.mem_biUnion.mp hall
  obtain ⟨t, _, hj⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
  exact T.mem_ballVertsFinset_of_triVert y _ (T.shiftF_verts a t i)
    ((triangle _ x y).trans (add_le_add hdist h))

/-- For a bounded set of centers only finitely many distinct bulk events
can occur, even though the order can change discontinuously. -/
theorem finite_armEvents (T : PeriodicTriangulation) (word : Fin j → Bool)
    (y : ℂ) (D r R : ℝ) :
    ((fun z => armEvent T word z r R) '' {z | ‖z - y‖ ≤ D}).Finite := by
  classical
  let F := T.ballVertsFinset y (max r R + 2 * T.dMax + D)
  let restrict (σ : T.V → Bool) (v : F) := σ v
  refine (Set.finite_range (fun B : Set (F → Bool) => restrict ⁻¹' B)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  have hdep : DependsOnFinset (armEvent T word z r R) F :=
    dependsOnFinset_mono (ball_subset hz) depends_bulk
  refine ⟨extendFalse F ⁻¹' armEvent T word z r R, ?_⟩
  ext σ
  exact hdep (extendFalse F (restrict σ)) σ (fun v hv => by simp [extendFalse, hv, restrict])

theorem exists_maximizer (T : PeriodicTriangulation) (p : unitInterval)
    (word : Fin j → Bool) (y : ℂ) (hrR : r < R) :
    ∃ z : ℂ, ‖z - y‖ ≤ T.dLambda ∧
      alphaArm T p word r R = (T.percMeasure p).real (armEvent T word z r R) := by
  classical
  have hF := finite_armEvents T word y T.dLambda r R
  have hy : ‖y - y‖ ≤ T.dLambda := by
    simp only [sub_self, norm_zero, dLambda]
    positivity
  have hn : hF.toFinset.Nonempty := ⟨armEvent T word y r R,
    hF.mem_toFinset.mpr ⟨y, hy, rfl⟩⟩
  obtain ⟨E, hE, hmax⟩ := hF.toFinset.exists_max_image (T.percMeasure p).real hn
  obtain ⟨z, hz, rfl⟩ := hF.mem_toFinset.mp hE
  exact ⟨z, hz, le_antisymm (alphaArm_le_of_near hrR y
    (fun w hw => hmax _ (hF.mem_toFinset.mpr ⟨w, hw, rfl⟩))) (prob_armEvent_le_alpha hrR)⟩

/-! ## Cutting off-center with actual endpoints in the two thin shells -/

variable {s S D : ℝ}

/-- A cut arm with the head inside and the last vertex outside, both
within an edge of the corresponding circle. -/
def Tight (T : PeriodicTriangulation) (y : ℂ) (s S : ℝ) (m : List T.V) : Prop :=
  (∀ u ∈ m.head?, s - T.dMax ≤ ‖T.pos u - y‖ ∧ ‖T.pos u - y‖ < s) ∧
  (∀ v ∈ m.getLast?, S ≤ ‖T.pos v - y‖ ∧ ‖T.pos v - y‖ < S + T.dMax)

private theorem tight_of_endpoints (h : IsArmIn T U c y s S ω l) (hs : s ≤ S)
    (hi : ∀ u ∈ l.head?, ‖T.pos u - y‖ < s)
    (ho : ∀ v ∈ l.getLast?, S ≤ ‖T.pos v - y‖) :
    Tight T y s S l := by
  obtain ⟨hn, _, hw, _, hint, _⟩ := h
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have h₀ := hi _ (List.head?_eq_some_head hne)
  have h₁ := ho _ (List.getLast?_eq_some_getLast hne)
  rw [List.head_eq_getElem] at h₀
  rw [List.getLast_eq_getElem] at h₁
  constructor
  · intro u hu
    rw [List.head?_eq_some_head hne] at hu
    obtain rfl : l.head hne = u := Option.some.inj hu
    rw [List.head_eq_getElem]
    refine ⟨?_, h₀⟩
    have ha := (hw 0 (by omega)).symm
    have hnext : s ≤ ‖T.pos (l[1]'(by omega)) - y‖ := by
      by_cases htwo : l.length = 2
      · simpa only [show l.length - 1 = 1 by omega] using hs.trans h₁
      exact (hint 1 (by omega) (by omega)).1
    linarith [T.edge_dist_le_dMax ha, triangle (T.pos (l[1]'(by omega)))
      (T.pos (l[0]'(by omega))) y]
  · intro v hv
    obtain ⟨_, rfl⟩ := List.mem_getLast?_eq_getLast hv
    rw [List.getLast_eq_getElem]
    refine ⟨h₁, ?_⟩
    have ha : T.G.Adj (l[l.length - 1]'(by omega)) (l[l.length - 2]'(by omega)) := by
      simpa only [show l.length - 2 + 1 = l.length - 1 by omega] using
        (hw (l.length - 2) (by omega)).symm
    have hprev : ‖T.pos (l[l.length - 2]'(by omega)) - y‖ < S := by
      by_cases htwo : l.length = 2
      · simpa only [show l.length - 2 = 0 by omega] using h₀.trans_le hs
      exact (hint (l.length - 2) (by omega) (by omega)).2
    linarith [T.edge_dist_le_dMax ha, triangle (T.pos (l[l.length - 1]'(by omega)))
      (T.pos (l[l.length - 2]'(by omega))) y]

private theorem step {u v : T.V} (hu : u = v ∨ T.G.Adj u v) (x : ℂ) :
    ‖T.pos u - x‖ ≤ ‖T.pos v - x‖ + T.dMax := by
  rcases hu with rfl | ha
  · exact le_add_of_nonneg_right T.dMax_nonneg
  linarith [triangle (T.pos u) (T.pos v) x, T.edge_dist_le_dMax ha]

/-- Retain colors, domains and vertex inclusion. The one-edge slack on each
side converts the original neighbor tests to actual endpoint bounds. -/
theorem tight_cut (h : IsArmIn T U c x r R ω l)
    (hxy : ‖x - y‖ ≤ D) (hr : r + T.dMax + D ≤ s) (hs : s ≤ S)
    (hR : S + T.dMax + D ≤ R) :
    ∃ m : List T.V, IsArmIn T U c y s S ω m ∧ m ⊆ l ∧ Tight T y s S m := by
  obtain ⟨hn, _, hw, hc, _, ⟨u, hu, hu'⟩, v, hv, hv'⟩ := h
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨w, he⟩ := walk_of_isVertexWalk l hne hw
  have hstart : ‖T.pos (l.head hne) - y‖ < s := by
    rw [List.head_eq_getElem]
    have ha := step (T := T) (hu.imp Eq.symm SimpleGraph.Adj.symm) x
    linarith [triangle (T.pos (l[0]'(by omega))) x y]
  have hend : S ≤ ‖T.pos (l.getLast hne) - y‖ := by
    rw [List.getLast_eq_getElem]
    linarith [step hv x, triangle (T.pos (l[l.length - 1]'(by omega))) y x,
      norm_sub_rev y x]
  have hwalk : ∀ z ∈ w.support, ω z = c ∧ T.pos z ∈ T.pos '' {z | z ∈ l} := by
    rw [he]
    exact fun z hz => ⟨(hc z hz).1, z, hz, rfl⟩
  obtain ⟨m, hm, hi, ho⟩ := RadialArm.of_walk w hs hwalk hstart hend
  have ht := tight_of_endpoints hm hs hi ho
  obtain ⟨hn', hnd, hw', hc', hint, hu', hv'⟩ := hm
  have hsub : m ⊆ l := by
    intro z hz
    obtain ⟨q, hq, heq⟩ := (hc' z hz).2
    exact T.pos_injective heq ▸ hq
  exact ⟨m, ⟨hn', hnd, hw', fun z hz => hc z (hsub hz), hint, hu', hv'⟩, hsub, ht⟩

theorem cut_family {a : Fin j → List T.V}
    (ha : ∀ i, IsArmIn T U (word i) x r R ω (a i))
    (hd : ∀ i k, i ≠ k → ∀ v ∈ a i, v ∉ a k)
    (hxy : ‖x - y‖ ≤ D) (hr : r + T.dMax + D ≤ s) (hs : s ≤ S)
    (hR : S + T.dMax + D ≤ R) :
    ∃ b : Fin j → List T.V,
      (∀ i, IsArmIn T U (word i) y s S ω (b i)) ∧
      (∀ i k, i ≠ k → ∀ v ∈ b i, v ∉ b k) ∧
      (∀ i, b i ⊆ a i) ∧ (∀ i, Tight T y s S (b i)) := by
  choose b hb hsub ht using fun i => tight_cut (ha i) hxy hr hs hR
  exact ⟨b, hb, fun i k hik v hv hv' => hd i k hik v (hsub i hv) (hsub k hv'), hsub, ht⟩

/-! ## Moving the angular origin without fixing the branch cut

Lift the perturbed rays to the reals. A strictly increasing list of lifts
of span less than a full turn stays increasing after a single cyclic shift
back to the specified branch. -/

open Real

private lemma angle_bounds (z : ℂ) : 0 ≤ posAngle z ∧ posAngle z < 2 * π := by
  unfold posAngle
  split <;> constructor <;> linarith [z.arg_le_pi, z.neg_pi_lt_arg, pi_pos]

private lemma coe_angle (z : ℂ) : (posAngle z : Real.Angle) = z.arg := by
  unfold posAngle
  split <;> simp [Real.Angle.coe_add, Real.Angle.coe_two_pi]

private lemma angle_unique {a b : ℝ} (ha : 0 ≤ a ∧ a < 2 * π) (hb : 0 ≤ b ∧ b < 2 * π)
    (he : (a : Real.Angle) = b) : a = b := by
  have h : ((π - a : ℝ) : Real.Angle) = ((π - b : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub, Real.Angle.coe_sub, he]
  have h' := congrArg Real.Angle.toReal h
  rw [Real.Angle.toReal_coe_eq_self_iff.mpr (by constructor <;> linarith [ha.1, ha.2]),
    Real.Angle.toReal_coe_eq_self_iff.mpr (by constructor <;> linarith [hb.1, hb.2])] at h'
  linarith

private theorem add_cases (i k : Fin j) :
    (i + k).val = i.val + k.val ∨ (i + k).val + j = i.val + k.val := by
  rw [Fin.val_add]
  by_cases h : i.val + k.val < j
  · exact Or.inl (Nat.mod_eq_of_lt h)
  right
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- The lift may have arbitrary real values. Only its span matters. -/
theorem cyclic_of_lift [NeZero j] {b : Fin j → ℂ} {t : Fin j → ℝ}
    (he : ∀ i, (t i : Real.Angle) = posAngle (b i))
    (ht : StrictMono t) (hspan : ∀ i k, i < k → t k < t i + 2 * π) :
    ∃ k : Fin j, StrictMono fun i : Fin j => posAngle (b (i + k)) := by
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (fun i => posAngle (b i))
    Finset.univ_nonempty
  have hdiff (u : Fin j) : posAngle (b u) - posAngle (b k) =
      t u - t k + if u < k then 2 * π else 0 := by
    refine angle_unique ⟨sub_nonneg.mpr (hk u (Finset.mem_univ _)), ?_⟩ ?_ ?_
    · linarith [(angle_bounds (b u)).2, (angle_bounds (b k)).1]
    · split
      · rename_i h
        constructor <;> linarith [ht h, hspan _ _ h]
      rename_i h
      rcases (le_of_not_gt h).eq_or_lt with h' | h'
      · simp [h', pi_pos]
      constructor <;> linarith [ht h', hspan _ _ h']
    · rw [Real.Angle.coe_sub, Real.Angle.coe_add, Real.Angle.coe_sub, he, he]
      split <;> simp [Real.Angle.coe_two_pi]
  refine ⟨k, ?_⟩
  intro i u hiu
  apply (sub_lt_sub_iff_right (posAngle (b k))).mp
  rw [hdiff, hdiff]
  have hi := add_cases i k
  have hu := add_cases u k
  have hu₀ := u.isLt
  have hu' := (u + k).isLt
  have hi₀ := Nat.zero_le (i + k).val
  split <;> split
  · linarith [show t (i + k) < t (u + k) from ht (by omega)]
  · omega
  · linarith [hspan (u + k) (i + k) (by omega)]
  · linarith [show t (i + k) < t (u + k) from ht (by omega)]

variable {η : ℝ}

/-- If the perturbation is small compared with the *new* radius, a lift
of the new angle differs by at most η/4. This includes rays through zero
angle on either side of the seam. -/
theorem angle_drift {a b : ℂ} (hb : 0 < ‖b‖) (hη : 0 < η) (hη' : η ≤ 1)
    (h : ‖a - b‖ ≤ η * ‖b‖ / 8) :
    ∃ t : ℝ, (t : Real.Angle) = posAngle b ∧ |t - posAngle a| ≤ η / 4 := by
  have hb' : b ≠ 0 := norm_pos_iff.mp hb
  have hsmall : ‖a / b - 1‖ ≤ η / 8 := by
    rw [div_sub_one hb', norm_div, div_le_iff₀ hb]
    linarith
  have hre : 1 / 2 ≤ (a / b).re := by
    have h₀ := (abs_le.mp ((Complex.abs_re_le_norm _).trans hsmall)).1
    simp only [Complex.sub_re, Complex.one_re] at h₀
    linarith
  have ha : a ≠ 0 := by
    intro he
    norm_num [he] at hre
  have him : |(a / b).im| ≤ η / 8 := by
    simpa only [Complex.sub_im, Complex.one_im, sub_zero] using
      (Complex.abs_im_le_norm _).trans hsmall
  refine ⟨posAngle a - (a / b).arg, ?_, ?_⟩
  · rw [Real.Angle.coe_sub, coe_angle, coe_angle, Complex.arg_div_coe_angle ha hb',
      sub_sub_cancel]
  · rw [sub_right_comm, sub_self, zero_sub, abs_neg]
    have hpos : 0 < (a / b).re := by linarith
    have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos))
    rw [← Real.arctan_tan harg.1 harg.2, Complex.tan_arg]
    apply Real.abs_arctan_le_abs.trans
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    linarith [mul_le_mul_of_nonneg_left hre hη.le]

/-- Angular spacing on the circle, including the gap across the positive real ray. -/
def Spaced (η : ℝ) (a : Fin j → ℂ) : Prop :=
  ∀ i k, i < k → posAngle (a i) + η ≤ posAngle (a k) ∧
    posAngle (a k) + η ≤ posAngle (a i) + 2 * π

theorem cyclic_of_close [NeZero j] {a b : Fin j → ℂ}
    (hη : 0 < η) (hη' : η ≤ 1) (hgap : Spaced η a)
    (hb : ∀ i, 0 < ‖b i‖) (h : ∀ i, ‖a i - b i‖ ≤ η * ‖b i‖ / 8) :
    ∃ k : Fin j, StrictMono fun i : Fin j => posAngle (b (i + k)) := by
  choose t he ht using fun i => angle_drift (hb i) hη hη' (h i)
  apply cyclic_of_lift he
  · intro i k hik
    linarith [(abs_le.mp (ht i)).2, (abs_le.mp (ht k)).1, (hgap i k hik).1]
  · intro i k hik
    linarith [(abs_le.mp (ht i)).1, (abs_le.mp (ht k)).2, (hgap i k hik).2]

/-- For the landing arcs the required wrap-around margin is
exactly the final clause of IsSeparatedArcs. -/
theorem spaced_of_arcs {a : Fin j → ℂ} (hI : IsSeparatedArcs η I)
    (ha : ∀ i, (I i).lo ≤ posAngle (a i) ∧ posAngle (a i) ≤ (I i).hi) :
    Spaced η a := by
  have ho {i k : Fin j} (h : i < k) : (I i).hi < (I k).lo :=
    RadialArm.arc_order hI.1 hI.2.2.1 h
  intro i k hik
  constructor
  · let u : Fin j := ⟨i.val + 1, by omega⟩
    have h₀ := hI.2.2.1 i u rfl
    have h₁ : (I u).lo ≤ (I k).lo := by
      rcases (show u ≤ k by change i.val + 1 ≤ k.val; omega).eq_or_lt with h | h
      · rw [h]
      exact ((I u).lo_lt_hi.trans (ho h)).le
    linarith [(ha i).2, (ha k).1]
  · have hp : 0 < j := Nat.zero_lt_of_lt k.isLt
    let u : Fin j := ⟨0, hp⟩
    let v : Fin j := ⟨j - 1, by omega⟩
    have h₀ : (I v).hi + η ≤ (I u).lo + 2 * π := hI.2.2.2 hp
    have h₁ : (I u).lo ≤ (I i).lo := by
      rcases (show u ≤ i from Nat.zero_le _).eq_or_lt with h | h
      · rw [h]
      exact ((I u).lo_lt_hi.trans (ho h)).le
    have h₂ : (I k).hi ≤ (I v).hi := by
      rcases (show k ≤ v by change k.val ≤ j - 1; omega).eq_or_lt with h | h
      · rw [h]
      exact ((ho h).trans (I v).lo_lt_hi).le
    linarith [(ha i).1, (ha k).2]

/-! ## Prepared outer landings

The cut does not generally stop at the original last vertex. Control the
old arm only in the band swept out by possible new last vertices. A vertex
in that band may lie anywhere within distance d of its own angular window.
No angle at the new center is part of this condition. -/

variable {d q : ℝ}

def outerBand (T : PeriodicTriangulation) (x : ℂ) (S D : ℝ) : Set T.V :=
  {u | S - D ≤ ‖T.pos u - x‖ ∧ ‖T.pos u - x‖ < S + T.dMax + D}

def innerBand (T : PeriodicTriangulation) (x : ℂ) (s D : ℝ) : Set T.V :=
  {u | s - T.dMax - D ≤ ‖T.pos u - x‖ ∧ ‖T.pos u - x‖ < s + D}

theorem last_mem_band (ht : Tight T y s S l) (hxy : ‖x - y‖ ≤ D)
    {v : T.V} (hv : v ∈ l.getLast?) : v ∈ outerBand T x S D := by
  obtain ⟨ha, hb⟩ := ht.2 v hv
  exact ⟨by linarith [triangle (T.pos v) x y],
    by linarith [triangle (T.pos v) y x, norm_sub_rev y x]⟩

theorem head_mem_band (ht : Tight T y s S l) (hxy : ‖x - y‖ ≤ D)
    {v : T.V} (hv : v ∈ l.head?) : v ∈ innerBand T x s D := by
  obtain ⟨ha, hb⟩ := ht.1 v hv
  exact ⟨by linarith [triangle (T.pos v) x y],
    by linarith [triangle (T.pos v) y x, norm_sub_rev y x]⟩

def prepared (T : PeriodicTriangulation) {j : ℕ} (word : Fin j → Bool) (O : Fin j → AngleArc)
    (x : ℂ) (r R S D d : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ (a : Fin j → List T.V) (shift : Fin j),
    (∀ i, IsArmIn T Set.univ (word (i + shift)) x r R ω (a i)) ∧
    (∀ i k, i ≠ k → ∀ v ∈ a i, v ∉ a k) ∧
    (∀ i, ∀ v ∈ a i, v ∈ outerBand T x S D →
      ∃ z : ℂ, ((O i).lo ≤ posAngle z ∧ posAngle z ≤ (O i).hi) ∧ ‖z - (T.pos v - x)‖ ≤ d)}

theorem depends_prepared : DependsOnFinset (prepared T word O x r R S D d)
    (T.ballVertsFinset x (max r R + 2 * T.dMax)) := by
  intro ω ω' he
  simp only [prepared, Set.mem_ofPred_eq, arm_congr he]

/-- The new order is obtained from the actual cut ends, using the two
angular margins separately for the circular gap and the center displacement. -/
theorem prepared_subset_armEvent (hO : IsSeparatedArcs η O) (hη : η ≤ 1)
    (hxy : ‖x - y‖ ≤ D) (hr : r + T.dMax + D ≤ s) (hs : s ≤ S)
    (hR : S + T.dMax + D ≤ R) (hS : 0 < S) (hd : d + D ≤ η * S / 8) :
    prepared T word O x r R S D d ⊆ armEvent T word y s S := by
  rintro ω ⟨a, shift, ha, hdis, hband⟩
  have : NeZero j := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt shift.isLt)⟩
  obtain ⟨b, hb, hdj, hsub, ht⟩ :=
    cut_family (word := fun i => word (i + shift)) ha hdis hxy hr hs hR
  have hne (i) : b i ≠ [] := by
    obtain ⟨hlen, _⟩ := hb i
    exact List.ne_nil_of_length_pos (by omega)
  let v i := (b i).getLast (hne i)
  let w i := T.pos (v i) - y
  have hv (i) : v i ∈ (b i).getLast? := List.getLast?_eq_some_getLast (hne i)
  have hn (i) : S ≤ ‖w i‖ := ((ht i).2 _ (hv i)).1
  choose z hz hdist using fun i =>
    hband i (v i) (hsub i (List.getLast_mem (hne i))) (last_mem_band (ht i) hxy (hv i))
  have hclose (i) : ‖z i - w i‖ ≤ η * ‖w i‖ / 8 := by
    have he : ‖(T.pos (v i) - x) - w i‖ = ‖x - y‖ := by
      dsimp [w]
      rw [show T.pos (v i) - x - (T.pos (v i) - y) = y - x by abel, norm_sub_rev]
    linarith [triangle (z i) (T.pos (v i) - x) (w i), hdist i,
      mul_le_mul_of_nonneg_left (hn i) hO.1.le]
  obtain ⟨k, hk⟩ := cyclic_of_close hO.1 hη (spaced_of_arcs hO hz)
    (fun i => hS.trans_le (hn i)) hclose
  refine ⟨fun i => b (i + k), k + shift, ?_, ?_, ?_⟩
  · intro i
    rw [← add_assoc]
    exact hb _
  · exact fun i u hiu => hdj _ _ (fun he => hiu (add_right_cancel he))
  · intro i u hiu v₁ hv₁ v₂ hv₂
    obtain ⟨_, rfl⟩ := List.mem_getLast?_eq_getLast hv₁
    obtain ⟨_, rfl⟩ := List.mem_getLast?_eq_getLast hv₂
    exact hk (show i < u from hiu)

/-- Without any landing information the same procedure always gives
unordered arms. In particular this suffices for a single color slot. -/
theorem unordered_recenter (hxy : ‖x - y‖ ≤ D) (hr : r + T.dMax + D ≤ s)
    (hs : s ≤ S) (hR : S + T.dMax + D ≤ R) :
    unorderedArmEvent T U word x r R ⊆ unorderedArmEvent T U word y s S := by
  rintro ω ⟨a, ha, hd⟩
  obtain ⟨b, hb, hd', _⟩ := cut_family ha hd hxy hr hs hR
  exact ⟨b, hb, hd'⟩

theorem alphaArm_le_unordered (hrR : r < R) (y : ℂ)
    (hr : r + T.dMax + T.dLambda ≤ s) (hs : s ≤ S) (hR : S + T.dMax + T.dLambda ≤ R) :
    alphaArm T p word r R ≤ (T.percMeasure p).real (unorderedArmEvent T Set.univ word y s S) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by unfold percMeasure; infer_instance
  apply alphaArm_le_of_near hrR y
  intro z hz
  exact measureReal_mono (armEvent_subset_unorderedArmEvent.trans (unordered_recenter hz hr hs hR))

theorem alphaArm_one_le_fixed (word : Fin 1 → Bool) (hrR : r < R) (y : ℂ)
    (hr : r + T.dMax + T.dLambda ≤ s) (hs : s ≤ S) (hR : S + T.dMax + T.dLambda ≤ R) :
    alphaArm T p word r R ≤ (T.percMeasure p).real (armEvent T word y s S) := by
  rw [armEvent_one_eq_unordered]
  exact alphaArm_le_unordered hrR y hr hs hR

/-- The only probability input concerns preparation at the source center.
The arcs may be chosen after locating a maximizing center. -/
theorem alphaArm_le_fixed_of_prepared (hrR : r < R) (y : ℂ)
    (hr : r + T.dMax + T.dLambda ≤ s) (hs : s ≤ S)
    (hR : S + T.dMax + T.dLambda ≤ R) (hS : 0 < S)
    (hη : η ≤ 1) (hd : d + T.dLambda ≤ η * S / 8)
    (hprep : ∀ x : ℂ, ‖x - y‖ ≤ T.dLambda →
      ∃ O : Fin j → AngleArc, IsSeparatedArcs η O ∧
        q * (T.percMeasure p).real (armEvent T word x r R) ≤
          (T.percMeasure p).real (prepared T word O x r R S T.dLambda d)) :
    q * alphaArm T p word r R ≤ (T.percMeasure p).real (armEvent T word y s S) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by unfold percMeasure; infer_instance
  obtain ⟨x, hx, he⟩ := exists_maximizer T p word y hrR
  obtain ⟨O, hO, hq⟩ := hprep x hx
  rw [he]
  exact hq.trans (measureReal_mono (prepared_subset_armEvent hO hη hx hr hs hR hS hd))

/-! ## Separating the cost of a long excursion from endpoint separation -/

/-- A member of a disjoint family visits the cut band far from its final
vertex. All the tests are at the original center. -/
def excursion (T : PeriodicTriangulation) {j : ℕ} (word : Fin j → Bool)
    (x : ℂ) (r R S D d : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ a : Fin j → List T.V,
    (∀ i, IsArmIn T Set.univ (word i) x r R ω (a i)) ∧
    (∀ i k, i ≠ k → ∀ v ∈ a i, v ∉ a k) ∧
    ∃ i, ∃ u ∈ a i, u ∈ outerBand T x S D ∧
      ∃ v ∈ (a i).getLast?, d < ‖T.pos v - T.pos u‖}

theorem depends_excursion : DependsOnFinset (excursion T word x r R S D d)
    (T.ballVertsFinset x (max r R + 2 * T.dMax)) := by
  intro ω ω' he
  simp only [excursion, Set.mem_ofPred_eq, arm_congr he]

theorem separated_subset_prepared_union [NeZero j] :
    armEventSeparated T word I O x r R ⊆ prepared T word O x r R S D d ∪
      (armEventSeparated T word I O x r R ∩ excursion T word x r R S D d) := by
  intro ω hω
  by_cases h : ω ∈ excursion T word x r R S D d
  · exact Or.inr ⟨hω, h⟩
  obtain ⟨a, ha, hd, _, ho⟩ := hω
  refine Or.inl ⟨a, 0, by simpa using ha, hd, ?_⟩
  intro i u hu hband
  have hne : a i ≠ [] := List.ne_nil_of_mem hu
  let v := (a i).getLast hne
  have hv : v ∈ (a i).getLast? := List.getLast?_eq_some_getLast hne
  refine ⟨T.pos v - x, ho i v hv, ?_⟩
  rw [sub_sub_sub_cancel_right]
  exact le_of_not_gt fun he => h ⟨a, ha, hd, i, u, hu, hband, v, hv, he⟩

/-- An explicit additive error version. The only possible loss from using
the original separated endpoints is charged to excursions in the source
annulus. The two probabilities on the right need no independence. -/
theorem separated_le_fixed_add_excursion [NeZero j] (hO : IsSeparatedArcs η O) (hη : η ≤ 1)
    (hxy : ‖x - y‖ ≤ D) (hr : r + T.dMax + D ≤ s) (hs : s ≤ S)
    (hR : S + T.dMax + D ≤ R) (hS : 0 < S) (hd : d + D ≤ η * S / 8) :
    (T.percMeasure p).real (armEventSeparated T word I O x r R) ≤
      (T.percMeasure p).real (armEvent T word y s S) +
      (T.percMeasure p).real (armEventSeparated T word I O x r R ∩
        excursion T word x r R S D d) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by unfold percMeasure; infer_instance
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  exact separated_subset_prepared_union.trans (Set.union_subset_union_left _
    (prepared_subset_armEvent hO hη hxy hr hs hR hS hd))

variable {ε : ℝ}

/-- At a maximizing translate, subtract an upper bound on the excursion
error from the lower bound in the separation theorem. -/
theorem alphaArm_le_fixed_of_excursion [NeZero j] (hrR : r < R) (y : ℂ)
    (hr : r + T.dMax + T.dLambda ≤ s) (hs : s ≤ S)
    (hR : S + T.dMax + T.dLambda ≤ R) (hS : 0 < S)
    (hO : IsSeparatedArcs η O) (hη : η ≤ 1) (hd : d + T.dLambda ≤ η * S / 8)
    (hsep : ∀ x : ℂ, ‖x - y‖ ≤ T.dLambda →
      q * (T.percMeasure p).real (armEvent T word x r R) ≤
        (T.percMeasure p).real (armEventSeparated T word I O x r R))
    (hbad : ∀ x : ℂ, ‖x - y‖ ≤ T.dLambda →
      (T.percMeasure p).real (armEventSeparated T word I O x r R ∩
        excursion T word x r R S T.dLambda d) ≤
          ε * (T.percMeasure p).real (armEvent T word x r R)) :
    (q - ε) * alphaArm T p word r R ≤ (T.percMeasure p).real (armEvent T word y s S) := by
  obtain ⟨x, hx, he⟩ := exists_maximizer T p word y hrR
  rw [he, sub_mul, sub_le_iff_le_add]
  exact (hsep x hx).trans ((separated_le_fixed_add_excursion hO hη hx hr hs hR hS hd).trans
    (add_le_add le_rfl (hbad x hx)))

/-- At the dyadic radii the lower half of extendability at the *target*
restores the original radii. This form can be used directly in a packing
argument for four or five arms. -/
theorem alphaArm_le_same_of_prepared (y : ℂ)
    (hr : 0 < r) (hm : T.dMax + T.dLambda ≤ r) (hscale : 8 * r ≤ R)
    (hη : η ≤ 1) (hd : d + T.dLambda ≤ η * (R / 2) / 8)
    (hprep : ∀ x : ℂ, ‖x - y‖ ≤ T.dLambda →
      ∃ O : Fin j → AngleArc, IsSeparatedArcs η O ∧
        q * (T.percMeasure p).real (armEvent T word x r R) ≤
          (T.percMeasure p).real (prepared T word O x r R (R / 2) T.dLambda d))
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hext : κ * (T.percMeasure p).real (armEvent T word y (2 * r) (R / 2)) ≤
      (T.percMeasure p).real (armEvent T word y (2 * r / 2) (2 * (R / 2)))) :
    κ * q * alphaArm T p word r R ≤ (T.percMeasure p).real (armEvent T word y r R) := by
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hext
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (alphaArm_le_fixed_of_prepared (by linarith : r < R) y
    (by linarith : r + T.dMax + T.dLambda ≤ 2 * r) (by linarith) (by linarith)
    (by linarith) hη hd hprep) hκ).trans hext

/-! ## Direct preparation from radial sectors on bounded scales -/

theorem sectors_subset_prepared [NeZero j] (hO : IsSeparatedArcs η O) (hd : 0 ≤ d) :
    (⋂ i, RadialArm.event T (RadialArm.sector x (O i)) (word i) x r R) ⊆
      prepared T word O x r R S D d := by
  intro ω hω
  have one (i) : ∃ l, IsArmIn T Set.univ (word i) x r R ω l ∧
      ∀ u ∈ l, T.pos u ∈ RadialArm.sector x (O i) := by
    obtain ⟨l, ⟨n, hn, hw, hc, hi, hu, hv⟩, _⟩ := Set.mem_iInter.mp hω i
    exact ⟨l, ⟨n, hn, hw, fun u h => ⟨(hc u h).1, trivial⟩, hi, hu, hv⟩,
      fun u h => (hc u h).2⟩
  choose a ha hsec using one
  refine ⟨a, 0, by simpa using ha, ?_, ?_⟩
  · intro i k hik v hv hv'
    exact Set.disjoint_left.mp (RadialArm.sectors_disjoint x hO hik)
      (hsec i v hv) (hsec k v hv')
  · intro i v hv _
    exact ⟨T.pos v - x, ⟨(hsec i v hv).1.le, (hsec i v hv).2.le⟩, by simpa using hd⟩

variable {rStar L₀ : ℝ} {cRSW : ℝ → ℝ}

theorem prepared_lower_of_rsw [NeZero j] (hRSW : HasUniformEuclideanRSW T p rStar L₀ cRSW)
    (word : Fin j → Bool) (x : ℂ) (hO : IsSeparatedArcs η O) (hd : 0 ≤ d)
    (hr : RadialArm.aspect η * rStar ≤ r) (hrR : r ≤ R)
    (hR : R ≤ 256 * r) (hL : R ≤ L₀) :
    cRSW (RadialArm.aspect η) ^ j ≤ (T.percMeasure p).real (prepared T word O x r R S D d) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by unfold percMeasure; infer_instance
  refine le_trans ?_ (measureReal_mono (sectors_subset_prepared hO hd))
  exact RadialArm.iInter_lower (hRSW.2.1 _ (RadialArm.aspect_pos hO.1)).1.le hrR
    (RadialArm.sectors_disjoint x hO)
    (fun i => (RadialArm.lower_of_uniform_rsw hRSW (word i) x hO.1 (hO.2.1 i) hr hrR hR hL).1)

/-- In this range the preparation probability follows from RSW alone. -/
theorem alphaArm_le_fixed_of_rsw [NeZero j] (hRSW : HasUniformEuclideanRSW T p rStar L₀ cRSW)
    (word : Fin j → Bool) (y : ℂ) (hO : IsSeparatedArcs η O) (hη : η ≤ 1)
    (hr₀ : RadialArm.aspect η * rStar ≤ r) (hrR : r < R)
    (hc : R ≤ 256 * r) (hL : R ≤ L₀)
    (hr : r + T.dMax + T.dLambda ≤ s) (hs : s ≤ S)
    (hR : S + T.dMax + T.dLambda ≤ R) (hS : 0 < S) (hd : T.dLambda ≤ η * S / 8) :
    cRSW (RadialArm.aspect η) ^ j * alphaArm T p word r R ≤
      (T.percMeasure p).real (armEvent T word y s S) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by unfold percMeasure; infer_instance
  refine alphaArm_le_fixed_of_prepared hrR y hr hs hR hS hη (d := 0) (by simpa) ?_
  intro x _
  refine ⟨O, hO, le_trans (mul_le_of_le_one_right
    (pow_nonneg (hRSW.2.1 _ (RadialArm.aspect_pos hO.1)).1.le _) ?_) ?_⟩
  · exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · exact prepared_lower_of_rsw hRSW word x hO le_rfl hr₀ hrR.le hc hL

/-! ## Fixed-center landing windows without changing the walks

For gluing one can keep the entire original witness. Its endpoints then
remain in slightly wider prescribed arcs and its support stays in a fixed
padded annulus. This conclusion needs ordinary endpoint separation only. -/

variable {A B : Fin j → AngleArc}

def Inside (η : ℝ) (A I : Fin j → AngleArc) : Prop :=
  ∀ i, (I i).lo + η / 2 ≤ (A i).lo ∧ (A i).hi + η / 2 ≤ (I i).hi

theorem angle_in_window {z : ℂ} (hη : 0 < η) (hη' : η ≤ 1)
    (hxy : ‖x - y‖ ≤ D) (hr : 0 < s) (hd : D ≤ η * s / 8) (hz : s ≤ ‖z - y‖)
    (hm : Inside η A I) {i : Fin j}
    (ha : (A i).lo ≤ posAngle (z - x) ∧ posAngle (z - x) ≤ (A i).hi) :
    (I i).lo ≤ posAngle (z - y) ∧ posAngle (z - y) ≤ (I i).hi := by
  have hc : ‖z - x - (z - y)‖ ≤ η * ‖z - y‖ / 8 := by
    rw [show z - x - (z - y) = y - x by abel, norm_sub_rev]
    linarith [mul_le_mul_of_nonneg_left hz hη.le]
  obtain ⟨t, he, ht⟩ := angle_drift (hr.trans_le hz) hη hη' hc
  have h₀ : (I i).lo < t := by linarith [(hm i).1, ha.1, (abs_le.mp ht).1]
  have h₁ : t < (I i).hi := by linarith [(hm i).2, ha.2, (abs_le.mp ht).2]
  have heq := angle_unique ⟨(I i).lo_nonneg.trans h₀.le, h₁.trans_le (I i).hi_le⟩
    (angle_bounds _) he
  rw [← heq]
  exact ⟨h₀.le, h₁.le⟩

def window (T : PeriodicTriangulation) (y : ℂ) (r d : ℝ) (J : AngleArc) : Set T.V :=
  {z | r - d ≤ ‖T.pos z - y‖ ∧ ‖T.pos z - y‖ < r + d ∧
    J.lo ≤ posAngle (T.pos z - y) ∧ posAngle (T.pos z - y) ≤ J.hi}

/-- The full walks, including the two landing vertices. The common support
annulus is useful for conditioning on the region inside the inner windows. -/
def landingWalks (T : PeriodicTriangulation) {j : ℕ} (word : Fin j → Bool)
    (I O : Fin j → AngleArc) (y : ℂ) (r R d : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ (u v : Fin j → T.V) (w : ∀ i, T.G.Walk (u i) (v i)),
    (∀ i, u i ∈ window T y r d (I i) ∧ v i ∈ window T y R d (O i) ∧ (w i).support.Nodup) ∧
    (∀ i k, i ≠ k → ∀ z ∈ (w i).support, z ∉ (w k).support) ∧
    (∀ i, ∀ z ∈ (w i).support,
      z ∈ T.annulusVertsFinset y (r - d) (R + d) ∧ ω z = word i)}

theorem depends_landingWalks : DependsOnFinset (landingWalks T word I O y r R d)
    (T.annulusVertsFinset y (r - d) (R + d)) := by
  intro ω σ he
  have h (i : Fin j) (z : T.V) :
      (z ∈ T.annulusVertsFinset y (r - d) (R + d) ∧ ω z = word i) ↔
      (z ∈ T.annulusVertsFinset y (r - d) (R + d) ∧ σ z = word i) :=
    and_congr_right fun hz => by rw [he z hz]
  simp only [landingWalks, Set.mem_ofPred_eq, h]

private theorem shift_annulus {z : T.V} (hxy : ‖x - y‖ ≤ D)
    (hz : z ∈ T.annulusVertsFinset x (r - T.dMax) (R + T.dMax)) :
    z ∈ T.annulusVertsFinset y (r - (T.dMax + D)) (R + (T.dMax + D)) := by
  obtain ⟨h, hlo, hhi⟩ := Finset.mem_filter.mp hz
  rw [← add_assoc R]
  exact Finset.mem_filter.mpr ⟨ball_subset hxy h,
    by linarith [triangle (T.pos z) y x, norm_sub_rev y x],
    by linarith [triangle (T.pos z) x y]⟩

theorem separated_subset_landingWalks (hxy : ‖x - y‖ ≤ D) (hw : r + T.dMax ≤ R)
    (hr : 0 < r - (T.dMax + D)) (hd : D ≤ η * (r - (T.dMax + D)) / 8)
    (hη : 0 < η) (hη' : η ≤ 1) (hA : Inside η A I) (hB : Inside η B O) :
    armEventSeparated T word A B x r R ⊆ landingWalks T word I O y r R (T.dMax + D) := by
  rintro ω ⟨a, ha, hdis, hi, ho⟩
  have hne (i) : a i ≠ [] := by
    obtain ⟨hlen, _⟩ := ha i
    exact List.ne_nil_of_length_pos (by omega)
  let u i := (a i).head (hne i)
  let v i := (a i).getLast (hne i)
  have hm (i) (z) (hz : z ∈ a i) :
      z ∈ T.annulusVertsFinset y (r - (T.dMax + D)) (R + (T.dMax + D)) :=
    shift_annulus hxy (ArmLanding.mem_annulus_of_arm
      (isArmInWithDefects_empty_iff.mpr (ha i)) hw hz)
  have walks (i) : ∃ w : T.G.Walk (u i) (v i), w.support = a i := by
    obtain ⟨_, _, hw', _⟩ := ha i
    exact walk_of_isVertexWalk _ (hne i) hw'
  choose w he using walks
  refine ⟨u, v, w, ?_, ?_, ?_⟩
  · intro i
    have hu := (Finset.mem_filter.mp (hm i (u i) (List.head_mem (hne i)))).2.1
    have hv := (Finset.mem_filter.mp (hm i (v i) (List.getLast_mem (hne i)))).2
    have hui := angle_in_window hη hη' hxy hr hd hu hA (hi i _ (List.head?_eq_some_head (hne i)))
    have hvo := angle_in_window hη hη' hxy hr hd hv.1 hB (ho i _ (List.getLast?_eq_some_getLast (hne i)))
    obtain ⟨hn, hnd, _, _, _, ⟨b, hb, hb'⟩, c, hc, hc'⟩ := ha i
    have hu' : ‖T.pos (u i) - x‖ < r + T.dMax := by
      dsimp only [u]
      rw [List.head_eq_getElem]
      linarith [step (T := T) (hb.imp Eq.symm SimpleGraph.Adj.symm) x]
    have hv' : R - T.dMax ≤ ‖T.pos (v i) - x‖ := by
      dsimp only [v]
      rw [List.getLast_eq_getElem]
      linarith [step hc x]
    exact ⟨⟨hu, by linarith [triangle (T.pos (u i)) x y], hui⟩,
      ⟨by linarith [triangle (T.pos (v i)) y x, norm_sub_rev y x], hv.2, hvo⟩, by rwa [he]⟩
  · simpa only [he] using hdis
  · intro i z hz
    rw [he] at hz
    obtain ⟨_, _, _, hc, _⟩ := ha i
    exact ⟨hm i z hz, (hc z hz).1⟩

/-- Endpoint separation alone gives a lower bound for disjoint landing
walks at every fixed center, at arbitrary aspect ratio. -/
theorem alphaArm_le_landingWalks (hrR : r < R) (y : ℂ) (hw : r + T.dMax ≤ R)
    (hr : 0 < r - (T.dMax + T.dLambda))
    (hd : T.dLambda ≤ η * (r - (T.dMax + T.dLambda)) / 8)
    (hη : 0 < η) (hη' : η ≤ 1) (hA : Inside η A I) (hB : Inside η B O)
    (hsep : ∀ x : ℂ, ‖x - y‖ ≤ T.dLambda →
      q * (T.percMeasure p).real (armEvent T word x r R) ≤
        (T.percMeasure p).real (armEventSeparated T word A B x r R)) :
    q * alphaArm T p word r R ≤
      (T.percMeasure p).real (landingWalks T word I O y r R (T.dMax + T.dLambda)) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by unfold percMeasure; infer_instance
  obtain ⟨x, hx, he⟩ := exists_maximizer T p word y hrR
  rw [he]
  exact (hsep x hx).trans (measureReal_mono
    (separated_subset_landingWalks hx hw hr hd hη hη' hA hB))

theorem exists_inside (hI : IsSeparatedArcs (2 * η) I) :
    ∃ A : Fin j → AngleArc, IsSeparatedArcs η A ∧ Inside η A I := by
  have hη : 0 < η := by linarith [hI.1]
  let A : Fin j → AngleArc := fun i =>
    ⟨(I i).lo + η / 2, (I i).hi - η / 2, by linarith [(I i).lo_nonneg],
      by linarith [(I i).hi_le], by linarith [hI.2.1 i]⟩
  refine ⟨A, ⟨hη, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    dsimp only [A]
    linarith [hI.2.1 i]
  · intro i k hik
    dsimp only [A]
    linarith [hI.2.2.1 i k hik]
  · intro hj
    dsimp only [A]
    linarith [hI.2.2.2 hj]
  · intro i
    dsimp only [A]
    constructor <;> linarith

/-- Apply the bulk separation estimate with gap η to any specified pair
of target windows of width and gap at least 2η. -/
theorem alphaArm_le_landingWalks_of_sep (y : ℂ) (hw : r + T.dMax ≤ R)
    (hr : 0 < r - (T.dMax + T.dLambda))
    (hd : T.dLambda ≤ η * (r - (T.dMax + T.dLambda)) / 8)
    (hη : η ≤ 1) (hI : IsSeparatedArcs (2 * η) I) (hO : IsSeparatedArcs (2 * η) O)
    (hsep : ∀ (x : ℂ) (A B : Fin j → AngleArc),
      IsSeparatedArcs η A → IsSeparatedArcs η B →
      q * (T.percMeasure p).real (armEvent T word x r R) ≤
        (T.percMeasure p).real (armEventSeparated T word A B x r R)) :
    q * alphaArm T p word r R ≤
      (T.percMeasure p).real (landingWalks T word I O y r R (T.dMax + T.dLambda)) := by
  obtain ⟨A, hA, ha⟩ := exists_inside hI
  obtain ⟨B, hB, hb⟩ := exists_inside hO
  exact alphaArm_le_landingWalks (by linarith [T.dMax_pos]) y hw hr hd hA.1 hη ha hb
    (fun x _ => hsep x A B hA hB)

/-! ## Simultaneous preparation for the two new endpoints -/

/-- A condition on two thin bands, at the original center. No constraints
are imposed on angles along the rest of the arms. -/
def preparedEnds (T : PeriodicTriangulation) {j : ℕ} (word : Fin j → Bool)
    (A B : Fin j → AngleArc) (x : ℂ) (r R s S D : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ a : Fin j → List T.V,
    (∀ i, IsArmIn T Set.univ (word i) x r R ω (a i)) ∧
    (∀ i k, i ≠ k → ∀ v ∈ a i, v ∉ a k) ∧
    (∀ i, ∀ u ∈ a i, u ∈ innerBand T x s D →
      (A i).lo ≤ posAngle (T.pos u - x) ∧ posAngle (T.pos u - x) ≤ (A i).hi) ∧
    (∀ i, ∀ v ∈ a i, v ∈ outerBand T x S D →
      (B i).lo ≤ posAngle (T.pos v - x) ∧ posAngle (T.pos v - x) ≤ (B i).hi)}

theorem depends_preparedEnds : DependsOnFinset (preparedEnds T word A B x r R s S D)
    (T.ballVertsFinset x (max r R + 2 * T.dMax)) := by
  intro ω ω' he
  simp only [preparedEnds, Set.mem_ofPred_eq, arm_congr he]

theorem preparedEnds_subset_separated
    (hxy : ‖x - y‖ ≤ D) (hr : r + T.dMax + D ≤ s) (hs : s ≤ S)
    (hR : S + T.dMax + D ≤ R) (hpos : 0 < s - T.dMax)
    (hd : D ≤ η * (s - T.dMax) / 8) (hη : 0 < η) (hη' : η ≤ 1)
    (hA : Inside η A I) (hB : Inside η B O) :
    preparedEnds T word A B x r R s S D ⊆ armEventSeparated T word I O y s S := by
  rintro ω ⟨a, ha, hdis, hi, ho⟩
  obtain ⟨b, hb, hdj, hsub, ht⟩ := cut_family ha hdis hxy hr hs hR
  refine ⟨b, hb, hdj, ?_, ?_⟩
  · intro i u hu
    exact angle_in_window hη hη' hxy hpos hd ((ht i).1 u hu).1 hA
      (hi i u (hsub i (List.mem_of_mem_head? hu)) (head_mem_band (ht i) hxy hu))
  · intro i v hv
    exact angle_in_window hη hη' hxy hpos hd (by linarith [((ht i).2 v hv).1, T.dMax_nonneg]) hB
      (ho i v (hsub i (List.mem_of_mem_getLast? hv)) (last_mem_band (ht i) hxy hv))

theorem alphaArm_le_separated_of_preparedEnds (hrR : r < R) (y : ℂ)
    (hr : r + T.dMax + T.dLambda ≤ s) (hs : s ≤ S)
    (hR : S + T.dMax + T.dLambda ≤ R) (hpos : 0 < s - T.dMax)
    (hd : T.dLambda ≤ η * (s - T.dMax) / 8) (hη : 0 < η) (hη' : η ≤ 1)
    (hA : Inside η A I) (hB : Inside η B O)
    (hprep : ∀ x : ℂ, ‖x - y‖ ≤ T.dLambda →
      q * (T.percMeasure p).real (armEvent T word x r R) ≤
        (T.percMeasure p).real (preparedEnds T word A B x r R s S T.dLambda)) :
    q * alphaArm T p word r R ≤ (T.percMeasure p).real (armEventSeparated T word I O y s S) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by unfold percMeasure; infer_instance
  obtain ⟨x, hx, he⟩ := exists_maximizer T p word y hrR
  rw [he]
  exact (hprep x hx).trans (measureReal_mono
    (preparedEnds_subset_separated hx hr hs hR hpos hd hη hη' hA hB))

end PercolationRSW.ArmRecoding
