-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ArmLanding
public import PercolationRSW.ArmGluing
public import PercolationRSW.GarbanExploration
public import PercolationRSW.GarbanPivotal
public import PercolationRSW.MainStatements
public import PercolationRSW.PolygonWinding

@[expose] public section

/-!
# Proposition 2.18 on the central grid

The protected square U and the core K are the grid blocks of side
(1 - δ) r and (1 - 2δ) r. We use simple primal cycles in U \ K which
separate the core from the exterior of U in the disk. The paths in
the two connection events may end at different vertices of the core.

* Step1Geometry.strict takes one-arm decay and the four probability
  bounds in Quad.BoxBounds. The circuit lower bound concerns an ordinary
  black circuit. Independence and the black connection error suffice
  for the exclusive sign.
* Quad.Full.landings proves a sufficient condition for pivotality by
  tracking the segment joining the two same-color endpoints.
* PivotalGeometry.strict takes the disk, pivotal and error estimates
  and obtains the circuit bound and one-arm decay from RSW.
* CoverGeometry.strict derives both error estimates by a corner/side
  union bound and disjoint-support factorization. Induction on the aspect
  ratio avoids an extra extendability estimate for the exterior factor.
* Quad.Complete.exterior gives disjoint arms attached to the four arcs.
  The angular order in Quad.Cover.out is still a geometric input.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PercolationRSW.Garban.Grid

open MeasureTheory PeriodicTriangulation SimpleGraph
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {D U K L B : Finset T.V} {ω : T.V → Bool}
  {r R δ : ℝ}

/-- Separation by the polygonal image of a closed primal walk. It suffices
to require separation for endpoints at sites of the disk. -/
def Separates (T : PeriodicTriangulation) (D U K : Finset T.V) {v : T.V}
    (p : T.G.Walk v v) : Prop :=
  ∀ a ∈ K, ∀ b ∈ D \ U, ∀ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) →
    γ 0 = T.pos a → γ 1 = T.pos b →
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ d ∈ p.darts, γ t ∈ closedSeg (T.pos d.fst) (T.pos d.snd)

/-- Essential black circuit in the square annulus. -/
def circuit (T : PeriodicTriangulation) (D U K : Finset T.V) : Set (T.V → Bool) :=
  {η | ∃ (v : T.V) (p : T.G.Walk v v), p.IsCycle ∧ Separates T D U K p ∧
    ∀ z ∈ p.support, z ∈ U \ K ∧ η z = true}

/-- A radial crossing, with the exterior black. This depends only on U. -/
def radial (T : PeriodicTriangulation) (D U K : Finset T.V) : Set (T.V → Bool) :=
  fill U (fun _ => true) ⁻¹' Cluster.crossing T.G D (D \ U) K

/-- Both boundary arcs connect to the core in black inside the disk. -/
def both (T : PeriodicTriangulation) (D L B K : Finset T.V) : Set (T.V → Bool) :=
  Cluster.crossing T.G D L K ∩ Cluster.crossing T.G D B K

theorem circuit_depends : DependsOnFinset (circuit T D U K) (U \ K) := by
  intro η ξ he
  have aux (z : T.V) : (z ∈ U \ K ∧ η z = true) ↔ (z ∈ U \ K ∧ ξ z = true) :=
    and_congr_right fun hz => by rw [he z hz]
  simp only [circuit, Set.mem_ofPred_eq, aux]

theorem circuit_upper : IsUpperSet (circuit T D U K) := by
  rintro η ξ h ⟨v, p, hp, hs, hc⟩
  refine ⟨v, p, hp, hs, fun z hz => ⟨(hc z hz).1, ?_⟩⟩
  have hz' := h z
  rw [(hc z hz).2] at hz'
  exact le_antisymm (by cases ξ z <;> decide) hz'

theorem both_depends : DependsOnFinset (both T D L B K) D := by
  intro η ξ he
  exact and_congr (Cluster.crossing_depends T.G D L K η ξ he)
    (Cluster.crossing_depends T.G D B K η ξ he)

theorem both_upper : IsUpperSet (both T D L B K) :=
  fun _ _ h hη => ⟨Cluster.crossing_isUpperSet T.G D L K h hη.1,
    Cluster.crossing_isUpperSet T.G D B K h hη.2⟩

theorem white_both_depends : DependsOnFinset (flipConfig ⁻¹' both T D L B K) D :=
  fun η ξ he => both_depends (flipConfig η) (flipConfig ξ)
    fun z hz => by simp only [flipConfig, he z hz]

theorem white_both_lower : IsLowerSet (flipConfig ⁻¹' both T D L B K) := by
  intro η ξ h hη
  apply both_upper (a := flipConfig η) _ hη
  intro z
  have hz := h z
  unfold flipConfig
  revert hz
  cases η z <;> cases ξ z <;> simp

/-- Every walk from the core to the exterior shares a *vertex* with the
circuit. Apply separation to the polygonal curve and use planarity of T. -/
theorem Separates.meet {v a b : T.V} {p : T.G.Walk v v}
    (hs : Separates T D U K p) (hKU : K ⊆ U) (ha : a ∈ K) (hb : b ∈ D \ U)
    (w : T.G.Walk a b) : ∃ z ∈ p.support, z ∈ w.support := by
  have hab : a ≠ b := fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ hKU ha)
  have hlen : 2 ≤ w.support.length := by
    cases w with
    | nil => exact (hab rfl).elim
    | cons h w => simp [Walk.length_support]
  let pts := w.support.map T.pos
  have hn : 2 ≤ pts.length := by simpa [pts] using hlen
  have h₀ : plCurve pts 0 = T.pos a := by rw [plCurve_zero pts hn]; simp [pts]
  have h₁ : plCurve pts 1 = T.pos b := by rw [plCurve_one pts hn]; simp [pts, Walk.length_support]
  obtain ⟨t, ht, d, hd, hseg⟩ :=
    hs a ha b hb _ (plCurve_continuousOn pts hn) h₀ h₁
  obtain ⟨i, hi, hw⟩ := plCurve_mem_seg pts hn ht
  have hi' : i + 1 < w.support.length := by simpa [pts] using hi
  have hw' : plCurve pts t ∈ closedSeg (T.pos w.support[i]) (T.pos w.support[i + 1]) := by
    simpa [pts] using hw
  have hadj : T.G.Adj w.support[i] w.support[i + 1] :=
    (List.isChain_iff_getElem.mp w.isChain_adj_support) i hi'
  by_contra! h
  have ne {x y : T.V} (hx : x ∈ p.support) (hy : y ∈ w.support) : x ≠ y :=
    fun he => h x hx (he.symm ▸ hy)
  have he := (Walk.mem_darts_iff_fst_snd_infix_support.mp hd).subset
  have hf : d.fst ∈ p.support := he (by simp)
  have hg : d.snd ∈ p.support := he (by simp)
  have hi₁ := List.getElem_mem (show i < w.support.length by omega)
  have hi₂ := List.getElem_mem hi'
  exact Set.disjoint_left.mp (T.disjoint_closedSeg_of_disjoint_endpoints d.adj hadj
    (ne hf hi₁) (ne hf hi₂) (ne hg hi₁) (ne hg hi₂)) hseg hw'

/-- Traverse the cycle up to the intersection and then follow the rest
of the path to its boundary arc. -/
theorem Separates.connect {v : T.V} {p : T.G.Walk v v}
    (hs : Separates T D U K p) (hUD : U ⊆ D) (hKU : K ⊆ U)
    (hc : ∀ z ∈ p.support, z ∈ U \ K ∧ ω z = true)
    (hout : Disjoint L U) (he : ω ∈ Cluster.crossing T.G D L K) :
    Cluster.Connected T.G D L ω v := by
  obtain ⟨a, ha, b, hb, w, hw⟩ := he
  have hb' : b ∈ D \ U := Finset.mem_sdiff.mpr
    ⟨(hw b w.end_mem_support).1, Finset.disjoint_left.mp hout hb⟩
  obtain ⟨z, hpz, hwz⟩ := hs.meet hKU ha hb' w
  refine ⟨b, hb, (p.takeUntil z hpz).append (w.dropUntil z hwz), fun y hy => ?_⟩
  rcases Walk.mem_support_append_iff _ _ |>.mp hy with hy | hy
  · obtain ⟨hy', hyc⟩ := hc y (p.support_takeUntil_subset_support hpz hy)
    exact ⟨hUD (Finset.mem_sdiff.mp hy').1, hyc⟩
  · exact hw y (w.support_dropUntil_subset_support hwz hy)

/-- Two paths hitting the same separating cycle give a crossing. -/
theorem glue (hUD : U ⊆ D) (hKU : K ⊆ U) (hL : Disjoint L U) (hB : Disjoint B U) :
    both T D L B K ∩ circuit T D U K ⊆ Cluster.crossing T.G D L B := by
  rintro η ⟨⟨hl, hb⟩, v, p, _, hs, hc⟩
  obtain ⟨a, ha, w, hw⟩ := hs.connect hUD hKU hc hL hl
  obtain ⟨b, hb', q, hq⟩ := hs.connect hUD hKU hc hB hb
  refine ⟨b, hb', a, ha, q.reverse.append w, fun z hz => ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
  exact hz.elim (hq z) (hw z)

theorem radial_depends : DependsOnFinset (radial T D U K) U := by
  intro η ξ he
  simp only [radial, Set.mem_preimage, fill_eq (fun _ => true) he]

theorem radial_upper : IsUpperSet (radial T D U K) :=
  fun _ _ h => Cluster.crossing_isUpperSet T.G D (D \ U) K (fill_mono U (fun _ => true) h)

theorem both_radial (hL : Disjoint L U) : both T D L B K ⊆ radial T D U K := by
  rintro η ⟨⟨a, ha, b, hb, w, hw⟩, _⟩
  refine ⟨a, ha, b, Finset.mem_sdiff.mpr ⟨(hw _ w.end_mem_support).1,
    Finset.disjoint_left.mp hL hb⟩, w, fun z hz => ⟨(hw z hz).1, ?_⟩⟩
  simp [fill, (hw z hz).2]

/-- Filling the exterior black does not affect the intersection site. -/
theorem radial_blocks_white (hKU : K ⊆ U) :
    Disjoint (radial T D U K) (flipConfig ⁻¹' circuit T D U K) := by
  apply Set.disjoint_left.mpr
  rintro η ⟨a, ha, b, hb, w, hw⟩ ⟨v, p, _, hs, hc⟩
  obtain ⟨z, hz, hz'⟩ := hs.meet hKU ha hb w
  have h := (hc z hz).2
  have hb := (hw z hz').2
  simp only [fill, (Finset.mem_sdiff.mp (hc z hz).1).1, ↓reduceIte] at hb
  simp [flipConfig, hb] at h

/-- Ordinary Harris inside U yields a lower bound for the exclusive sign. -/
theorem blackOnly_lower (hKU : K ⊆ U) :
    T.critMeasure.real (circuit T D U K) * T.critMeasure.real (radial T D U K) ≤
      T.critMeasure.real (blackOnly (circuit T D U K)) := by
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  have hc : DependsOnFinset (circuit T D U K) U :=
    dependsOnFinset_mono Finset.sdiff_subset circuit_depends
  have hf := harris_fkg_upper T halfParam circuit_upper radial_upper hc
    (radial_depends (D := D) (K := K))
  exact hf.trans (measureReal_mono (μ := T.critMeasure)
    fun _ h => ⟨h.1, Set.disjoint_left.mp (radial_blocks_white hKU) h.2⟩)

/-- The black connection error also controls the exclusive sign. The
radial event with black exterior contains the connection event and is
independent of F. Multiplying through avoids dividing by a possibly
zero pivotal probability. -/
theorem sign_times_pivotal {F : Set (T.V → Bool)} {ρ : ℝ}
    (hKU : K ⊆ U) (hL : Disjoint L U) (hF : DependsOnFinset F (D \ U))
    (hρ : 0 < ρ) (ha : ρ ≤ T.critMeasure.real (circuit T D U K))
    (herr : T.critMeasure.real (F \ both T D L B K) ≤ 1 / 4 * T.critMeasure.real F) :
    ρ * (3 / 4) * T.critMeasure.real F ≤
      T.critMeasure.real (blackOnly (circuit T D U K)) * T.critMeasure.real F := by
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  have hsub : F ⊆ (F \ both T D L B K) ∪ (radial T D U K ∩ F) := by
    intro η hη
    by_cases he : η ∈ both T D L B K
    · exact Or.inr ⟨both_radial hL he, hη⟩
    · exact Or.inl ⟨hη, he⟩
  have hm := (measureReal_mono (μ := T.critMeasure) hsub).trans (measureReal_union_le _ _)
  have hd : Disjoint U (D \ U) := Finset.disjoint_left.mpr fun _ hu hv =>
    (Finset.mem_sdiff.mp hv).2 hu
  have hi : T.critMeasure.real (radial T D U K ∩ F) =
      T.critMeasure.real (radial T D U K) * T.critMeasure.real F :=
    percMeasure_inter_eq_mul_of_disjoint T halfParam hd radial_depends hF
  rw [hi] at hm
  have h₁ : 3 / 4 * T.critMeasure.real F ≤
      T.critMeasure.real (radial T D U K) * T.critMeasure.real F := by linarith only [hm, herr]
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h₁ hρ.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right ha measureReal_nonneg).trans
    (blackOnly_lower hKU)) measureReal_nonneg

/-! ## The disk and its four boundary arcs -/

/-- The part of the quadrilateral construction needed for this argument.
Only exclusion of opposite-color crossings is needed from Hex. -/
structure Quad (T : PeriodicTriangulation) (R : ℝ) where
  disk : Finset T.V
  left : Finset T.V
  right : Finset T.V
  bottom : Finset T.V
  top : Finset T.V
  left_side : ∀ u ∈ left, (T.pos u).re ≤ -R / 2 + 2 * T.dMax
  right_side : ∀ u ∈ right, R / 2 - 2 * T.dMax ≤ (T.pos u).re
  bottom_side : ∀ u ∈ bottom, (T.pos u).im ≤ -R / 2 + 2 * T.dMax
  top_side : ∀ u ∈ top, R / 2 - 2 * T.dMax ≤ (T.pos u).im
  exclude : Disjoint (Cluster.crossing T.G disk left right)
    (flipConfig ⁻¹' Cluster.crossing T.G disk bottom top)

theorem coord_bounds (hr : 0 < r) (hR : 0 ≤ R) (i : Fin (width r R)) :
    -R / 6 ≤ coord r R i ∧ coord r R i ≤ R / 6 := by
  have hi : (i : ℝ) + 1 ≤ (width r R : ℝ) := by exact_mod_cast i.isLt
  have hw : (width r R : ℝ) ≤ R / (3 * r) := Nat.floor_le (by positivity)
  have h := (le_div_iff₀ (by positivity : 0 < 3 * r)).mp (hi.trans hw)
  unfold coord
  exact ⟨le_add_of_nonneg_right (by positivity), by linarith⟩

theorem core_subset (T : PeriodicTriangulation) (D : Finset T.V)
    (hr : 0 < r) (hδ : 0 < δ) (j : Fin (size r R)) :
    block T D r R (2 * δ) j ⊆ block T D r R δ j := by
  intro v hv
  obtain ⟨hd, h₁, h₂⟩ := Finset.mem_filter.mp hv
  have h : (1 - 2 * δ) * r / 2 ≤ (1 - δ) * r / 2 := by linarith [mul_pos hδ hr]
  exact Finset.mem_filter.mpr ⟨hd, h₁.trans h, h₂.trans h⟩

namespace Quad

variable (Q : Quad T R)

/-- The outer protected square and the inner core. -/
abbrev square (r δ : ℝ) (j : Fin (size r R)) := block T Q.disk r R δ j

abbrev core (r δ : ℝ) (j : Fin (size r R)) := block T Q.disk r R (2 * δ) j

/-- Horizontal black crossing. -/
abbrev H := Cluster.crossing T.G Q.disk Q.left Q.right

/-- Pivotality of the protected square under the two extreme fillings. -/
abbrev F (r δ : ℝ) (j : Fin (size r R)) := pivotal (Q.square r δ j) Q.H

/-- Black and white two-sided connections to the actual inner core. -/
abbrev EB (r δ : ℝ) (j : Fin (size r R)) :=
  both T Q.disk Q.left Q.right (Q.core r δ j)

abbrev EW (r δ : ℝ) (j : Fin (size r R)) :=
  flipConfig ⁻¹' both T Q.disk Q.bottom Q.top (Q.core r δ j)

/-- Black annular circuit used for the signed score. -/
abbrev A (r δ : ℝ) (j : Fin (size r R)) :=
  circuit T Q.disk (Q.square r δ j) (Q.core r δ j)

theorem sides_far (hr : 0 < r) (hR : 6 * r ≤ R) (hm : 20 * T.dMax ≤ r)
    (j : Fin (size r R)) (A : Finset T.V)
    (hA : (A = Q.left ∨ A = Q.right) ∨ (A = Q.bottom ∨ A = Q.top)) :
    ∀ u ∈ A, R / 4 ≤ ‖T.pos u - center r R j‖ := by
  let ij : Fin (width r R) × Fin (width r R) := finProdFinEquiv.symm j
  have hx : (center r R j).re ≤ R / 6 := (coord_bounds hr (by linarith : 0 ≤ R) ij.1).2
  have hy : -R / 6 ≤ (center r R j).im ∧ (center r R j).im ≤ R / 6 :=
    coord_bounds hr (by linarith) ij.2
  rcases hA with (rfl | rfl) | (rfl | rfl)
  · exact far hr hR hm Q.left_side j
  · intro u hu
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re]
    exact le_trans (by linarith [Q.right_side u hu]) (le_abs_self _)
  · intro u hu
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im]
    exact le_trans (by linarith [Q.bottom_side u hu]) (neg_le_abs _)
  · intro u hu
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im]
    exact le_trans (by linarith [Q.top_side u hu]) (le_abs_self _)

theorem outside (hr : 0 < r) (hR : 6 * r ≤ R) (hδ : 0 < δ) (hm : 20 * T.dMax ≤ r)
    (j : Fin (size r R)) :
    Disjoint Q.left (Q.square r δ j) ∧ Disjoint Q.right (Q.square r δ j) ∧
    Disjoint Q.bottom (Q.square r δ j) ∧ Disjoint Q.top (Q.square r δ j) := by
  have aux (A : Finset T.V) (hA : (A = Q.left ∨ A = Q.right) ∨ (A = Q.bottom ∨ A = Q.top)) :
      Disjoint A (Q.square r δ j) := by
    refine Finset.disjoint_left.mpr fun z hz hu => ?_
    linarith [Q.sides_far hr hR hm j A hA z hz, near hr hδ hm j z hu, T.dMax_nonneg]
  exact ⟨aux _ (Or.inl (Or.inl rfl)), aux _ (Or.inl (Or.inr rfl)),
    aux _ (Or.inr (Or.inl rfl)), aux _ (Or.inr (Or.inr rfl))⟩

theorem A_depends (r δ : ℝ) (j : Fin (size r R)) :
    DependsOnFinset (Q.A r δ j) (Q.square r δ j) :=
  dependsOnFinset_mono Finset.sdiff_subset circuit_depends

/-- The Step 1 probability estimates for one box. Here ε is the
unconditional relative error. All events refer to this same disk and grid. -/
structure BoxBounds (r δ ρ p ε : ℝ) (j : Fin (size r R)) : Prop where
  ring : ρ ≤ T.critMeasure.real (Q.A r δ j)
  piv : p * alphaArm T halfParam word4Alt r R ≤ T.critMeasure.real (Q.F r δ j)
  errB : T.critMeasure.real (Q.F r δ j \ Q.EB r δ j) ≤ ε * T.critMeasure.real (Q.F r δ j)
  errW : T.critMeasure.real (Q.F r δ j \ Q.EW r δ j) ≤ ε * T.critMeasure.real (Q.F r δ j)

variable {Q} {ρ p ε c₁ C₁ : ℝ}

/-- Equation garban-XCj. The conditional calculation uses the same two
events and the same scores as the exploration. -/
theorem BoxBounds.step1 {j : Fin (size r R)} (h : Q.BoxBounds r δ ρ p ε j)
    (hr : 0 < r) (hR : 6 * r ≤ R) (hδ : 0 < δ) (hm : 20 * T.dMax ≤ r)
    (hρ : 0 < ρ) (hε : ε ≤ 1 / 4) :
    (ρ * (3 / 4) * p) * alphaArm T halfParam word4Alt r R ≤
      finBoolExp halfParam Q.disk (fun ω => crossingScore Q.H ω * circuitScore (Q.A r δ j) ω) := by
  obtain ⟨hl, hu, hb, ht⟩ := Q.outside hr hR hδ hm j
  have hd : Q.square r δ j ⊆ Q.disk := Finset.filter_subset _ _
  have hk := core_subset T Q.disk hr hδ j
  have hB : Q.EB r δ j ∩ blackOnly (Q.A r δ j) ⊆ Q.H :=
    fun _ he => glue hd hk hl hu ⟨he.1, he.2.1⟩
  have hW : Q.EW r δ j ∩ whiteOnly (Q.A r δ j) ⊆ Q.Hᶜ :=
    fun _ he hh => Set.disjoint_left.mp Q.exclude hh (glue hd hk hb ht ⟨he.1, he.2.1⟩)
  have hquarter := mul_le_mul_of_nonneg_right hε
    (measureReal_nonneg (μ := T.critMeasure) (s := Q.F r δ j))
  rw [mul_assoc (ρ * (3 / 4))]
  refine le_trans (mul_le_mul_of_nonneg_left h.piv (by positivity)) ?_
  refine le_trans (sign_times_pivotal hk hl (pivotal_depends _ (Cluster.crossing_depends _ _ _ _))
    hρ h.ring (h.errB.trans hquarter)) ?_
  exact garban_step1_critical T hd (Cluster.crossing_depends _ _ _ _)
    (Cluster.crossing_isUpperSet _ _ _ _) (Q.A_depends r δ j) circuit_upper
    both_depends white_both_depends both_upper white_both_lower hB hW
    (h.errB.trans hquarter) (h.errW.trans hquarter)

/-- Combining both steps at one separated pair of radii. -/
theorem bound (h : ∀ j, Q.BoxBounds r δ ρ p ε j)
    (hr : 0 < r) (hR : 6 * r ≤ R) (hδ : 0 < δ) (hm : 20 * T.dMax ≤ r)
    (hρ : 0 < ρ) (hp : 0 < p) (hε : ε ≤ 1 / 4) (hC₁ : 0 < C₁)
    (hone : alphaArm T halfParam (fun _ : Fin 1 => true) r (R / 4) ≤ C₁ * (r / (R / 4)) ^ c₁) :
    alphaArm T halfParam word4Alt r R ≤
      (Real.sqrt (C₁ * 4 ^ c₁) / (ρ * (3 / 4) * p * Real.sqrt (1 / 36))) * (r / R) ^ (1 + c₁ / 2) :=
  four_arm_bound (A := Q.A r δ) (U := Q.right) (c := ρ * (3 / 4) * p)
    (by positivity) hC₁ hr hR hδ hm Q.left_side
    (Q.A_depends r δ) (fun j => (h j).step1 hr hR hδ hm hρ hε) hone

end Quad

/-! ## Returning from the large, separated scales to all radii -/

theorem alpha_le_one {n : ℕ} (T : PeriodicTriangulation) (w : Fin n → Bool) (r R : ℝ) :
    alphaArm T halfParam w r R ≤ 1 := by
  have : IsProbabilityMeasure (T.percMeasure halfParam) := by unfold percMeasure; infer_instance
  unfold alphaArm
  split
  · exact le_rfl
  · exact ciSup_le fun _ => (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Suffix trimming preserves the order of all outer endpoints, so this
step does not require arm separation or a change of center. -/
theorem alpha_mono_inner {n : ℕ} (T : PeriodicTriangulation) (w : Fin n → Bool)
    {s : ℝ} (hrs : r ≤ s) : alphaArm T halfParam w r R ≤ alphaArm T halfParam w s R := by
  by_cases h : R ≤ s
  · rw [show alphaArm T halfParam w s R = 1 from ite_eq_left h]
    exact alpha_le_one T w r R
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  rw [alphaArm, ite_eq_right (not_le.mpr (hrs.trans_lt (not_le.mp h)))]
  refine ciSup_le fun x => le_trans ?_ (arm_le_alpha w x (not_le.mp h))
  exact measureReal_mono (μ := T.critMeasure) (armEvent_mono_inner hrs)

/-- It suffices to work above any fixed threshold and at aspect ratio
at least 100. The power is unchanged and the constant is explicit. -/
theorem all_scales {n : ℕ} (w : Fin n → Bool) {s C e : ℝ}
    (hs : 1 ≤ s) (hC : 0 < C) (he : 0 ≤ e)
    (h : ∀ {u v : ℝ}, s ≤ u → 100 * u ≤ v →
      alphaArm T halfParam w u v ≤ C * (u / v) ^ e) (hr : 1 ≤ r) (hR : r ≤ R) :
    alphaArm T halfParam w r R ≤ max ((100 * s) ^ e) (C * s ^ e) * (r / R) ^ e := by
  have hr' : 0 < r := by linarith
  have hR' : 0 < R := by linarith
  have hs' : 0 < s := by linarith
  have hsr : max s r ≤ s * r := max_le (le_mul_of_one_le_right hs'.le hr)
    (le_mul_of_one_le_left hr'.le hs)
  by_cases hgap : 100 * max s r ≤ R
  · refine (alpha_mono_inner T w (le_max_right s r)).trans <|
      (h (le_max_left _ _) hgap).trans ?_
    have hrat : max s r / R ≤ s * (r / R) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hsr hR'.le
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ max s r / R) hrat he
    rw [Real.mul_rpow hs'.le (by positivity)] at hpow
    refine (mul_le_mul_of_nonneg_left hpow hC.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hrat : 1 ≤ 100 * s * (r / R) := by
      rw [← mul_div_assoc, le_div_iff₀ hR']
      linarith
    have hpow := Real.one_le_rpow hrat he
    rw [Real.mul_rpow (by positivity) (by positivity)] at hpow
    exact (alpha_le_one T w r R).trans (hpow.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))

/-! ## Selecting scales without assuming extendability -/

/-- Restriction of a possible ordered continuation. A cut need not preserve
the angular order of the four endpoints. -/
def outer (T : PeriodicTriangulation) (x : ℂ) (r R : ℝ) :=
  Annular.block x (armEvent T word4Alt x) (max (2*r + 2*T.dMax) (3*r)) (R / 4)

/-- At these scales the exterior probability is controlled by the gluing
constant. At the other scales the desired power estimate propagates from
(4r, R/4) to (r, R). -/
def GoodScale (T : PeriodicTriangulation) (e r R : ℝ) : Prop :=
  alphaArm T halfParam word4Alt (4 * r) (R / 4) ≤ 16 ^ e * alphaArm T halfParam word4Alt r R

/-- This is just the four-arm instance of gluing over a fixed ratio gap. -/
def OuterJoin (T : PeriodicTriangulation) (s K : ℝ) : Prop :=
  4*T.dMax ≤ s ∧ 1 ≤ K ∧ ∀ x, Annular.Join halfParam x (armEvent T word4Alt x) s K

theorem GoodScale.outer_le {e s K : ℝ} (hg : GoodScale T e r R)
    (hc : OuterJoin T s K) (hs : s ≤ r)
    (hr : 0 < r) (hm : 20 * T.dMax ≤ r) (hR : 100 * r ≤ R) (x : ℂ) :
    T.critMeasure.real (outer T x r R) ≤ (K * 16 ^ e) * alphaArm T halfParam word4Alt r R := by
  have h₁ : 3*r < R / 4 := by linarith
  have h₂ : 3*r ≤ 4 * r := by linarith
  rw [outer, max_eq_right (by linarith : 2*r + 2*T.dMax ≤ 3*r), mul_assoc]
  exact ((hc.2.2 x).compare hc.1 (by linarith : s ≤ 3*r) (by linarith)).trans
    (mul_le_mul_of_nonneg_left ((arm_le_alpha word4Alt x h₁).trans
      ((alpha_mono_inner T word4Alt h₂).trans hg)) (by linarith [hc.2.1]))

/-- Induct on an integral upper bound on R/r. No comparison of arm
probabilities at different centers or with trimmed outer angles is needed. -/
theorem of_good_scales {e s C : ℝ} (hs : 1 ≤ s) (he : 0 ≤ e) (hC : 0 < C)
    (h : ∀ {u v : ℝ}, s ≤ u → 100 * u ≤ v → GoodScale T e u v →
      alphaArm T halfParam word4Alt u v ≤ C * (u / v) ^ e) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {r R : ℝ}, 1 ≤ r → r ≤ R →
      alphaArm T halfParam word4Alt r R ≤ C' * (r / R) ^ e := by
  let A := max ((100 : ℝ) ^ e) C
  have hA : 0 < A := hC.trans_le (le_max_right _ _)
  have aux (n : ℕ) : ∀ {r R : ℝ}, s ≤ r → r ≤ R → R ≤ (n : ℝ) * r →
      alphaArm T halfParam word4Alt r R ≤ A * (r / R) ^ e := by
    induction n with
    | zero =>
      intro r R hr hR hn
      simp at hn
      linarith
    | succ n ih =>
      intro r R hr hR hn
      rw [Nat.cast_succ] at hn
      have hr₀ : 0 < r := by linarith
      have hR₀ : 0 < R := by linarith
      by_cases hsep : 100 * r ≤ R
      · by_cases hg : GoodScale T e r R
        · exact (h hr hsep hg).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        have hi := ih (r := 4 * r) (R := R / 4) (by linarith) (by linarith) (by linarith)
        have heq : 4 * r / (R / 4) = 16 * (r / R) := by ring
        rw [heq, Real.mul_rpow (by norm_num) (by positivity), mul_left_comm] at hi
        exact le_of_mul_le_mul_left ((lt_of_not_ge hg).le.trans hi)
          (by positivity : (0 : ℝ) < 16 ^ e)
      · have hrat : 1 ≤ 100 * (r / R) := by rw [← mul_div_assoc, le_div_iff₀ hR₀]; linarith
        have hpow := Real.one_le_rpow hrat he
        rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
        exact (alpha_le_one T word4Alt r R).trans (hpow.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have hsep : ∀ {r R : ℝ}, s ≤ r → 100 * r ≤ R →
      alphaArm T halfParam word4Alt r R ≤ A * (r / R) ^ e := by
    intro r R hr hR
    exact aux ⌈R / r⌉₊ hr (by linarith)
      ((div_le_iff₀ (by linarith : 0 < r)).mp (Nat.le_ceil _))
  have hs₀ : 0 < s := by linarith
  exact ⟨max ((100 * s) ^ e) (A * s ^ e), by positivity,
    fun {_ _} hr hR => all_scales word4Alt hs hA he hsep hr hR⟩

/-! ## Uniform geometric inputs and the strict exponent -/

/-- Remaining geometry for one choice of the annulus thickness. The
threshold and both positive lower constants may depend on δ. -/
def AtThickness (T : PeriodicTriangulation) (δ ε : ℝ) : Prop :=
  ∃ s ρ p : ℝ, 0 < ρ ∧ 0 < p ∧
    ∀ {r R : ℝ}, s ≤ r → 1 ≤ r → 20 * T.dMax ≤ r → 100 * r ≤ R →
      ∃ Q : Quad T R, ∀ j, Q.BoxBounds r δ ρ p ε j

/-- The four bounds in BoxBounds at some positive thickness with both
relative errors at most a quarter suffice. -/
def Step1Geometry (T : PeriodicTriangulation) : Prop :=
  ∃ δ ε : ℝ, 0 < δ ∧ ε ≤ 1 / 4 ∧ AtThickness T δ ε

/-- Version before choosing δ. Uniformity in δ is needed for the error
constant and exponent. The circuit and pivotal lower constants can vary. -/
def PowerGeometry (T : PeriodicTriangulation) : Prop :=
  ∃ C b : ℝ, 0 < C ∧ 0 < b ∧
    ∀ δ : ℝ, 0 < δ → δ < (2 : ℝ) ^ (-(13 : ℤ)) →
      AtThickness T δ (C * (δ ^ (b / 4) + δ ^ (1 / 2 : ℝ)))

theorem PowerGeometry.choose (hg : PowerGeometry T) : Step1Geometry T := by
  obtain ⟨C, b, hC, hb, h⟩ := hg
  obtain ⟨δ, hδ, hsmall, hε⟩ := garban_step1_choice_of_delta hC hb
  exact ⟨δ, _, hδ, hε, h δ hδ hsmall⟩

/-- Any admissible black one-arm exponent yields the gain c₁ / 2.
This includes coincident radii and all inner radii down to 1. -/
theorem Step1Geometry.decay (hg : Step1Geometry T) {c₁ C₁ : ℝ}
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁)
    (hone : ∀ {u v : ℝ}, 1 ≤ u → u ≤ v →
      alphaArm T halfParam (fun _ : Fin 1 => true) u v ≤ C₁ * (u / v) ^ c₁) :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ {r R : ℝ}, 1 ≤ r → r ≤ R →
      alphaArm T halfParam word4Alt r R ≤ C₄ * (r / R) ^ (1 + c₁ / 2) := by
  obtain ⟨δ, ε, hδ, hε, s, ρ, p, hρ, hp, hdata⟩ := hg
  let s₀ := max 1 (max s (20 * T.dMax))
  let C := Real.sqrt (C₁ * 4 ^ c₁) / (ρ * (3 / 4) * p * Real.sqrt (1 / 36))
  have hs₀ : 1 ≤ s₀ := le_max_left _ _
  have hC : 0 < C := by unfold C; positivity
  have hsep : ∀ {r R : ℝ}, s₀ ≤ r → 100 * r ≤ R →
      alphaArm T halfParam word4Alt r R ≤ C * (r / R) ^ (1 + c₁ / 2) := by
    intro r R hr hR
    obtain ⟨hr₁, hr₀⟩ := max_le_iff.mp hr
    obtain ⟨hs, hm⟩ := max_le_iff.mp hr₀
    obtain ⟨Q, hQ⟩ := hdata hs hr₁ hm hR
    exact Quad.bound hQ (by linarith) (by linarith) hδ hm hρ hp hε hC₁
      (hone hr₁ (by linarith))
  have hspos : 0 < s₀ := by linarith
  refine ⟨max ((100 * s₀) ^ (1 + c₁ / 2)) (C * s₀ ^ (1 + c₁ / 2)), by positivity, ?_⟩
  exact fun {_ _} hr hR => all_scales word4Alt hs₀ hC (by linarith) hsep hr hR

/-! ## A sufficient four-landing event for pivotality -/

private theorem incident {a b : T.V} (w : T.G.Walk a b) (hne : a ≠ b) :
    ∃ z, T.G.Adj a z := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons h _ => exact ⟨_, h⟩

private theorem endpoint_triangle {a : T.V} (ha : ∃ z, T.G.Adj a z) :
    ∃ t : T.F, ∃ i : Fin 3, T.triVerts t i = a ∧ T.pos a ∈ closedTriangle (T.triPos t) := by
  obtain ⟨z, hz⟩ := ha
  obtain ⟨t, i, hi⟩ := T.mem_triVerts_of_adj hz
  refine ⟨t, i, hi, ?_⟩
  rw [← hi]
  fin_cases i
  · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp [triPos]⟩
  · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp [triPos]⟩
  · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp [triPos]⟩

/-- Track a segment between two nonisolated sites, keeping the exact endpoints. -/
theorem segment_walk {a b : T.V} (ha : ∃ z, T.G.Adj a z) (hb : ∃ z, T.G.Adj b z) :
    ∃ w : T.G.Walk a b, ∀ v ∈ w.support, (∃ z, T.G.Adj v z) ∧
      ∃ y ∈ closedSeg (T.pos a) (T.pos b), ‖T.pos v - y‖ ≤ T.dMax := by
  let γ (t : ℝ) := ((1 - t : ℝ) : ℂ) * T.pos a + (t : ℂ) * T.pos b
  have hγ : ContinuousOn γ (Set.Icc 0 1) := by unfold γ; fun_prop
  obtain ⟨s, i, hi, hs⟩ := endpoint_triangle ha
  obtain ⟨t, j, hj, ht⟩ := endpoint_triangle hb
  obtain ⟨l, hl, hw, h₀, h₁, hnear⟩ := T.exists_walk_near_curve
    (j_s := i) (j_e := j) (t_s := s) (t_e := t) hγ
    (by simpa [γ] using hs) (by simpa [γ] using ht)
  have hn : l ≠ [] := by intro e; simp [e] at hl
  have hhead : l.head hn = a := by rw [List.head_eq_getElem, h₀, hi]
  have hlast : l.getLast hn = b := by rw [List.getLast_eq_getElem, h₁, hj]
  have hc : l.IsChain T.G.Adj := List.isChain_iff_getElem.mpr hw
  refine ⟨(Walk.ofSupport l hn hc).copy hhead hlast, ?_⟩
  intro v hv
  rw [Walk.support_copy, Walk.support_ofSupport] at hv
  obtain ⟨u, hu, hdist⟩ := hnear v hv
  refine ⟨?_, γ u, ⟨u, hu.1, hu.2, rfl⟩, hdist⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  cases k with
  | zero => rwa [h₀, hi]
  | succ k => exact ⟨_, (hw k hk).symm⟩

private theorem coord_close {a b x v t d l u : ℝ} (ha : |a - x| ≤ l)
    (hb : |b - x| ≤ l) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hv : |v - ((1 - t) * a + t * b)| ≤ d) (hgap : l + d ≤ u) : |v - x| ≤ u := by
  obtain ⟨ha₀, ha₁⟩ := abs_le.mp ha
  obtain ⟨hb₀, hb₁⟩ := abs_le.mp hb
  obtain ⟨hv₀, hv₁⟩ := abs_le.mp hv
  have hs := sub_nonneg.mpr ht.2
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_left ha₀ hs, mul_le_mul_of_nonneg_left hb₀ ht.1]
  · linarith [mul_le_mul_of_nonneg_left ha₁ hs, mul_le_mul_of_nonneg_left hb₁ ht.1]

namespace Quad

variable (Q : Quad T R)

/-- No part of the protected square has been cut off by the disk boundary.
Isolated vertices do not matter for paths crossing the annulus. -/
def Full (r δ : ℝ) (j : Fin (size r R)) : Prop :=
  ∀ v : T.V, (∃ z, T.G.Adj v z) →
    |(T.pos v - center r R j).re| ≤ (1 - δ) * r / 2 →
    |(T.pos v - center r R j).im| ≤ (1 - δ) * r / 2 → v ∈ Q.disk

/-- One inclusion in the disk suffices simultaneously for every protected
square. The disk only needs to contain nonisolated sites in the central
square of side R/2. -/
theorem full_of_central (hr : 0 < r) (hR : 6 * r ≤ R) (hδ : 0 < δ)
    (hD : ∀ v, (∃ w, T.G.Adj v w) → |(T.pos v).re| ≤ R / 4 → |(T.pos v).im| ≤ R / 4 →
      v ∈ Q.disk) (j : Fin (size r R)) : Q.Full r δ j := by
  let ij : Fin (width r R) × Fin (width r R) := finProdFinEquiv.symm j
  have hx : -R / 6 ≤ (center r R j).re ∧ (center r R j).re ≤ R / 6 :=
    coord_bounds hr (by linarith) ij.1
  have hy : -R / 6 ≤ (center r R j).im ∧ (center r R j).im ≤ R / 6 :=
    coord_bounds hr (by linarith) ij.2
  intro v hv ha hb
  rw [Complex.sub_re, abs_le] at ha
  rw [Complex.sub_im, abs_le] at hb
  apply hD v hv <;> apply abs_le.mpr <;> constructor <;> linarith [mul_pos hδ hr]

variable {Q}

theorem Full.join {j : Fin (size r R)} (hfull : Q.Full r δ j)
    (hgap : 2 * T.dMax ≤ δ * r)
    {a b : T.V} (ha : a ∈ Q.core r δ j) (hb : b ∈ Q.core r δ j)
    (ha' : ∃ z, T.G.Adj a z) (hb' : ∃ z, T.G.Adj b z) :
    ∃ w : T.G.Walk a b, ∀ v ∈ w.support, v ∈ Q.square r δ j := by
  obtain ⟨w, hw⟩ := segment_walk ha' hb'
  refine ⟨w, fun v hv => ?_⟩
  obtain ⟨hne, y, ⟨t, h₀, h₁, rfl⟩, hd⟩ := hw v hv
  obtain ⟨ax, ay⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨bx, by'⟩ := (Finset.mem_filter.mp hb).2
  have hx := (Complex.abs_re_le_norm _).trans hd
  have hy := (Complex.abs_im_le_norm _).trans hd
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero] at ax ay bx by' hx hy
  have h : (1 - 2 * δ) * r / 2 + T.dMax ≤ (1 - δ) * r / 2 := by linarith
  have vx := coord_close ax bx ⟨h₀, h₁⟩ hx h
  have vy := coord_close ay by' ⟨h₀, h₁⟩ hy h
  exact Finset.mem_filter.mpr ⟨hfull v hne vx vy, vx, vy⟩

theorem Full.filled_crossing {j : Fin (size r R)} (hfull : Q.Full r δ j)
    (hgap : 2 * T.dMax ≤ δ * r) (hsub : Q.core r δ j ⊆ Q.square r δ j)
    (hL : Disjoint L (Q.square r δ j)) (hB : Disjoint B (Q.square r δ j))
    (h : ω ∈ both T Q.disk L B (Q.core r δ j)) :
    fill (Q.square r δ j) ω (fun _ => true) ∈ Cluster.crossing T.G Q.disk L B := by
  obtain ⟨⟨a, ha, x, hx, w, hw⟩, ⟨b, hb, y, hy, q, hq⟩⟩ := h
  have hax : a ≠ x := fun e => Finset.disjoint_left.mp hL hx (e ▸ hsub ha)
  have hby : b ≠ y := fun e => Finset.disjoint_left.mp hB hy (e ▸ hsub hb)
  obtain ⟨p, hp⟩ := hfull.join hgap hb ha (incident q hby) (incident w hax)
  refine ⟨y, hy, x, hx, q.reverse.append (p.append w), fun z hz => ?_⟩
  simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
  by_cases hmem : z ∈ Q.square r δ j
  · exact ⟨(Finset.mem_filter.mp hmem).1, by simp [fill, hmem]⟩
  · simp only [fill, hmem, ↓reduceIte]
    exact hz.elim (hq z) (fun h' => h'.elim (fun hp' => (hmem (hp z hp')).elim) (hw z))

/-- Four paths reaching the core force pivotality. The paths of a pair
need not already be connected to each other before filling. -/
theorem Full.landings {j : Fin (size r R)} (hfull : Q.Full r δ j)
    (hr : 0 < r) (hR : 6 * r ≤ R) (hδ : 0 < δ) (hm : 20 * T.dMax ≤ r)
    (hgap : 2 * T.dMax ≤ δ * r) :
    Q.EB r δ j ∩ Q.EW r δ j ⊆ Q.F r δ j := by
  obtain ⟨hl, hu, hb, ht⟩ := Q.outside hr hR hδ hm j
  have hsub := core_subset T Q.disk hr hδ j
  rintro η ⟨hB, hW⟩
  refine ⟨hfull.filled_crossing hgap hsub hl hu hB, fun hh => ?_⟩
  apply Set.disjoint_left.mp Q.exclude hh
  change flipConfig (fill (Q.square r δ j) η (fun _ => false)) ∈
    Cluster.crossing T.G Q.disk Q.bottom Q.top
  have heq : flipConfig (fill (Q.square r δ j) η (fun _ => false)) =
      fill (Q.square r δ j) (flipConfig η) (fun _ => true) := by
    funext z
    by_cases hz : z ∈ Q.square r δ j <;> simp [fill, flipConfig, hz]
  rw [heq]
  exact hfull.filled_crossing hgap hsub hb ht hW

end Quad

/-! ## Estimating the two errors from a geometric cover

The half-plane probabilities use lines through zero. A side event
below is a lattice translate of precisely such a test. This makes the
placement and angular order needed of the geometric cover explicit.
No invariance under arbitrary real translations is used.
-/

/-- Data of a translated, rotated half-plane test. -/
structure Side where
  shift : ℤ × ℤ
  φ : ℝ
  t : ℝ

def Side.base (s : Side) : ℂ := Complex.exp (s.φ * Complex.I) * (s.t : ℂ)

def Side.anchor (s : Side) (T : PeriodicTriangulation) : ℂ :=
  s.base + (s.shift.1 : ℂ) * T.v₁ + (s.shift.2 : ℂ) * T.v₂

/-- The obstructing color occurs on the two banks. -/
def sideWord (c : Bool) := if c then word3WBW else word3BWB

def Side.test (s : Side) (T : PeriodicTriangulation) (c : Bool) (a b : ℝ) :=
  shiftConfig T s.shift ⁻¹' halfPlaneArmEvent T s.φ (sideWord c) s.base a b

/-- The deterministic corner/side alternative for an error E. The four
corner centers can be any four points in the radius-r disk. The side
cover has at most N/δ centers. -/
def LocalCover (T : PeriodicTriangulation) (x : ℂ) (c : Bool) (r δ N : ℝ)
    (E : Set (T.V → Bool)) : Prop :=
  ∃ (z : Fin 4 → ℂ) (m : ℕ) (s : Fin m → Side),
    (∀ k, ‖z k - x‖ ≤ r) ∧ (m : ℝ) * δ ≤ N ∧
    (∀ k, ‖(s k).anchor T - x‖ ≤ r) ∧
    E ⊆ (⋃ k, armEvent T (fun _ : Fin 1 => c) (z k) (2 * δ ^ (1 / 4 : ℝ) * r) (r / 4)) ∪
        (⋃ k, (s k).test T c (3 * δ * r) (δ ^ (1 / 4 : ℝ) * r / 2))

variable {x : ℂ} {c : Bool} {a b : ℝ}

theorem Side.test_depends (s : Side) (hw : a + T.dMax ≤ b) :
    DependsOnFinset (s.test T c a b)
      ((T.annulusVertsFinset s.base (a - T.dMax) (b + T.dMax)).image (T.shiftV s.shift)) := by
  intro η ξ he
  exact ArmLanding.depends_halfPlane hw (shiftConfig T s.shift η) (shiftConfig T s.shift ξ)
    fun v hv => he _ (Finset.mem_image_of_mem _ hv)

theorem Side.test_le (s : Side) (hw : a + T.dMax ≤ b) :
    T.critMeasure.real (s.test T c a b) ≤ alphaHalfPlane T halfParam s.φ (sideWord c) a b := by
  have : IsProbabilityMeasure (T.percMeasure halfParam) := by unfold percMeasure; infer_instance
  have hab : a < b := by linarith [T.dMax_pos]
  unfold test critMeasure
  rw [percMeasure_shift_eq T halfParam s.shift (ArmLanding.depends_halfPlane hw),
    alphaHalfPlane, ite_eq_right (not_le.mpr hab)]
  have hb : BddAbove (Set.range fun t : ℝ =>
      (T.percMeasure halfParam).real (halfPlaneArmEvent T s.φ (sideWord c)
        (Complex.exp (s.φ * Complex.I) * (t : ℂ)) a b)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  exact le_ciSup hb s.t

/-- A local test supported strictly inside radius 2r + dMax is independent
of the outer event, including the possible endpoint witnesses. -/
theorem factor_outer {E : Set (T.V → Bool)} {S : Finset T.V}
    (_hw : 2 * r + 2 * T.dMax + T.dMax ≤ R / 4) (hd : DependsOnFinset E S)
    (hs : ∀ v ∈ S, ‖T.pos v - x‖ < 2 * r + T.dMax) :
    T.critMeasure.real (E ∩ outer T x r R) =
      T.critMeasure.real E * T.critMeasure.real (outer T x r R) := by
  refine percMeasure_inter_eq_mul_of_disjoint T halfParam ?_ hd Annular.dep_block
  refine Finset.disjoint_left.mpr fun v hv hv' => ?_
  have hlo := (Annular.mem_collar hv').1
  linarith [hs v hv, le_max_left (2*r + 2*T.dMax) (3*r)]

theorem factor_corner {y : ℂ} (hw : 2 * r + 2 * T.dMax + T.dMax ≤ R / 4)
    (hy : ‖y - x‖ ≤ r) (hab : a + T.dMax ≤ b) (hb : b ≤ r) :
    T.critMeasure.real (armEvent T (fun _ : Fin 1 => c) y a b ∩ outer T x r R) =
      T.critMeasure.real (armEvent T (fun _ : Fin 1 => c) y a b) *
        T.critMeasure.real (outer T x r R) := by
  refine factor_outer hw (ArmLanding.depends_bulk hab) ?_
  intro v hv
  have h₁ := (Finset.mem_filter.mp hv).2.2
  have h₂ := norm_add_le (T.pos v - y) (y - x)
  rw [sub_add_sub_cancel] at h₂
  linarith

theorem Side.factor (s : Side) (hw : 2 * r + 2 * T.dMax + T.dMax ≤ R / 4)
    (hs : ‖s.anchor T - x‖ ≤ r) (hab : a + T.dMax ≤ b) (hb : b ≤ r) :
    T.critMeasure.real (s.test T c a b ∩ outer T x r R) =
      T.critMeasure.real (s.test T c a b) * T.critMeasure.real (outer T x r R) := by
  refine factor_outer hw (s.test_depends hab) ?_
  intro z hz
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
  have he : T.pos (T.shiftV s.shift v) - s.anchor T = T.pos v - s.base := by
    rw [T.shiftV_pos, anchor]
    abel
  have h₁ := (Finset.mem_filter.mp hv).2.2
  have h₂ := norm_add_le (T.pos (T.shiftV s.shift v) - s.anchor T) (s.anchor T - x)
  rw [sub_add_sub_cancel, he] at h₂
  linarith

theorem union_inter_bound {m : ℕ} {E : Fin m → Set (T.V → Bool)}
    {O : Set (T.V → Bool)} {d : ℝ}
    (h : ∀ k, T.critMeasure.real (E k ∩ O) ≤ d * T.critMeasure.real O) :
    T.critMeasure.real ((⋃ k, E k) ∩ O) ≤ (m : ℝ) * d * T.critMeasure.real O := by
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  have hu : (⋃ k, E k) ∩ O = ⋃ k ∈ (Finset.univ : Finset (Fin m)), (E k ∩ O) := by
    rw [Set.iUnion_inter]
    simp
  rw [hu]
  refine (measureReal_biUnion_finset_le Finset.univ (fun k => E k ∩ O)).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    using (Finset.sum_le_sum (s := Finset.univ) fun k _ => h k)

/-- Aspect ratios after the corner and side subdivisions. -/
private theorem root_fourth (hδ : 0 < δ) : (δ ^ (1 / 4 : ℝ)) ^ 4 = δ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
  norm_num

private theorem root_bounds (hδ : 0 < δ) (hsmall : δ < (2 : ℝ) ^ (-(13 : ℤ))) :
    δ ^ (1 / 4 : ℝ) ≤ 1 / 9 ∧ 9 * δ ≤ δ ^ (1 / 4 : ℝ) := by
  let u := δ ^ (1 / 4 : ℝ)
  have hu : 0 < u := by unfold u; positivity
  have h : u ^ 4 = δ := root_fourth hδ
  have h₁ : u ≤ 1 / 9 := by
    by_contra! hbad
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 9) hbad.le 4
    rw [h] at hpow
    norm_num at hsmall hpow
    linarith
  have h₃ := pow_le_pow_left₀ hu.le h₁ 3
  have h₄ := mul_le_mul_of_nonneg_right h₃ hu.le
  refine ⟨h₁, ?_⟩
  change 9 * δ ≤ u
  linarith

private theorem cover_widths (hr : 0 < r) (hδ : 0 < δ)
    (hsmall : δ < (2 : ℝ) ^ (-(13 : ℤ))) (hm : 20 * T.dMax ≤ δ * r) :
    2 * δ ^ (1 / 4 : ℝ) * r + T.dMax ≤ r / 4 ∧
    3 * δ * r + T.dMax ≤ δ ^ (1 / 4 : ℝ) * r / 2 ∧ δ ^ (1 / 4 : ℝ) * r / 2 ≤ r := by
  obtain ⟨ha, hb⟩ := root_bounds hδ hsmall
  have hu := mul_le_mul_of_nonneg_right ha hr.le
  have hv := mul_le_mul_of_nonneg_right hb hr.le
  exact ⟨by linarith, by linarith [mul_pos hδ hr], by linarith⟩

private theorem corner_scale (hδ : 0 < δ) (hr : 0 < r) (c₁ : ℝ) :
    (2 * δ ^ (1 / 4 : ℝ) * r / (r / 4)) ^ c₁ = 8 ^ c₁ * δ ^ (c₁ / 4) := by
  have h : 2 * δ ^ (1 / 4 : ℝ) * r / (r / 4) = 8 * δ ^ (1 / 4 : ℝ) := by
    field_simp
    ring
  rw [h, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hδ.le]
  ring_nf

private theorem side_scale (hδ : 0 < δ) (hr : 0 < r) :
    (3 * δ * r / (δ ^ (1 / 4 : ℝ) * r / 2)) ^ 2 = 36 * δ * δ ^ (1 / 2 : ℝ) := by
  have h₂ : (δ ^ (1 / 4 : ℝ)) ^ 2 = δ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    norm_num
  rw [← h₂]
  have hu : 0 < δ ^ (1 / 4 : ℝ) := by positivity
  field_simp
  nlinarith only [root_fourth hδ]

/-- The one- and three-arm bounds, union bound and actual disjoint-support
factorization of the error. The outer arm factor is retained. -/
theorem LocalCover.estimate {N c₁ C₁ C₃ : ℝ} {E : Set (T.V → Bool)}
    (h : LocalCover T x c r δ N E) (hout : E ⊆ outer T x r R)
    (hr : 0 < r) (hR : 100 * r ≤ R) (hδ : 0 < δ) (hsmall : δ < (2 : ℝ) ^ (-(13 : ℤ)))
    (hm : 20 * T.dMax ≤ δ * r) (hC₃ : 0 < C₃)
    (hone : alphaArm T halfParam (fun _ : Fin 1 => c) (2 * δ ^ (1 / 4 : ℝ) * r) (r / 4) ≤
      C₁ * (2 * δ ^ (1 / 4 : ℝ) * r / (r / 4)) ^ c₁)
    (hthree : ∀ φ, alphaHalfPlane T halfParam φ (sideWord c)
      (3 * δ * r) (δ ^ (1 / 4 : ℝ) * r / 2) ≤ C₃ * (3 * δ * r / (δ ^ (1 / 4 : ℝ) * r / 2)) ^ 2) :
    T.critMeasure.real E ≤
      (4 * C₁ * 8 ^ c₁ * δ ^ (c₁ / 4) + 36 * N * C₃ * δ ^ (1 / 2 : ℝ)) *
        T.critMeasure.real (outer T x r R) := by
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  obtain ⟨z, m, s, hz, hmδ, hs, hcov⟩ := h
  obtain ⟨hw₁, hw₃, hb⟩ := cover_widths hr hδ hsmall hm
  have hw : 2 * r + 2 * T.dMax + T.dMax ≤ R / 4 := by
    have hd : δ ≤ 1 := hsmall.le.trans (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hd hr.le]
  let O := outer T x r R
  let A (k : Fin 4) := armEvent T (fun _ : Fin 1 => c) (z k) (2 * δ ^ (1 / 4 : ℝ) * r) (r / 4)
  let B (k : Fin m) := (s k).test T c (3 * δ * r) (δ ^ (1 / 4 : ℝ) * r / 2)
  have hA : T.critMeasure.real ((⋃ k, A k) ∩ O) ≤
      (4 * C₁ * 8 ^ c₁ * δ ^ (c₁ / 4)) * T.critMeasure.real O := by
    rw [corner_scale hδ hr] at hone
    have h₀ : 2 * δ ^ (1 / 4 : ℝ) * r < r / 4 := by linarith [T.dMax_pos]
    have hi (k : Fin 4) : T.critMeasure.real (A k ∩ O) ≤
        (C₁ * (8 ^ c₁ * δ ^ (c₁ / 4))) * T.critMeasure.real O := by
      unfold A O
      rw [factor_corner hw (hz k) hw₁ (by linarith)]
      exact mul_le_mul_of_nonneg_right ((arm_le_alpha _ (z k) h₀).trans hone) measureReal_nonneg
    convert union_inter_bound hi using 1
    push_cast
    ring
  have hB : T.critMeasure.real ((⋃ k, B k) ∩ O) ≤
      (36 * N * C₃ * δ ^ (1 / 2 : ℝ)) * T.critMeasure.real O := by
    have hi (k : Fin m) : T.critMeasure.real (B k ∩ O) ≤
        (C₃ * (36 * δ * δ ^ (1 / 2 : ℝ))) * T.critMeasure.real O := by
      unfold B O
      rw [(s k).factor hw (hs k) hw₃ hb, ← side_scale hδ hr]
      exact mul_le_mul_of_nonneg_right (((s k).test_le hw₃).trans (hthree _)) measureReal_nonneg
    refine (union_inter_bound hi).trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
    linarith only [mul_le_mul_of_nonneg_right hmδ
      (by positivity : 0 ≤ 36 * C₃ * δ ^ (1 / 2 : ℝ))]
  have he : E ⊆ ((⋃ k, A k) ∩ O) ∪ ((⋃ k, B k) ∩ O) := by
    rw [← Set.union_inter_distrib_right]
    exact Set.subset_inter hcov hout
  rw [add_mul]
  exact (measureReal_mono he).trans (le_trans (measureReal_union_le _ _) (add_le_add hA hB))

/-- Uniform error constant after summing over at most four corners and
N/δ side boxes and comparing exterior arms to pivotality by a factor K. -/
def errorConstant (N K C₁ c₁ C₃ : ℝ) :=
  (4 * C₁ * 8 ^ c₁ + 36 * N * C₃) * K

/-- Before applying the product estimate to the errors, only one
probability lower bound remains. The other fields are deterministic. -/
structure Quad.Cover (Q : Quad T R) (r δ p N : ℝ) (j : Fin (size r R)) : Prop where
  full : Q.Full r δ j
  land : p * alphaArm T halfParam word4Alt r R ≤
    T.critMeasure.real (Q.EB r δ j ∩ Q.EW r δ j)
  out : Q.F r δ j ⊆ outer T (center r R j) r R
  black : LocalCover T (center r R j) true r δ N (Q.F r δ j \ Q.EB r δ j)
  white : LocalCover T (center r R j) false r δ N (Q.F r δ j \ Q.EW r δ j)

theorem Quad.Cover.bounds {Q : Quad T R} {j : Fin (size r R)} {p N C₁ c₁ C₃ e : ℝ}
    (h : Q.Cover r δ p N j) (ha : a ≤ T.critMeasure.real (Q.A r δ j))
    (hg : GoodScale T e r R) {s₀ K₀ : ℝ} (hc : OuterJoin T s₀ K₀) (hs₀ : s₀ ≤ r)
    (hN : 0 < N) (hp : 0 < p) (hC₁ : 0 < C₁) (hC₃ : 0 < C₃)
    (hr : 0 < r) (hR : 100 * r ≤ R) (hδ : 0 < δ) (hsmall : δ < (2 : ℝ) ^ (-(13 : ℤ)))
    (hm : 20 * T.dMax ≤ δ * r)
    (hone : ∀ c, alphaArm T halfParam (fun _ : Fin 1 => c) (2 * δ ^ (1 / 4 : ℝ) * r) (r / 4) ≤
      C₁ * (2 * δ ^ (1 / 4 : ℝ) * r / (r / 4)) ^ c₁)
    (hthree : ∀ c φ, alphaHalfPlane T halfParam φ (sideWord c)
      (3 * δ * r) (δ ^ (1 / 4 : ℝ) * r / 2) ≤ C₃ * (3 * δ * r / (δ ^ (1 / 4 : ℝ) * r / 2)) ^ 2) :
    Q.BoxBounds r δ a p
      (errorConstant N (K₀ * 16 ^ e / p) C₁ c₁ C₃ * (δ ^ (c₁ / 4) + δ ^ (1 / 2 : ℝ))) j := by
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  have hm' : 20 * T.dMax ≤ r := by
    have hd : δ ≤ 1 := hsmall.le.trans (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hd hr.le]
  have hpiv : p * alphaArm T halfParam word4Alt r R ≤ T.critMeasure.real (Q.F r δ j) :=
    h.land.trans (measureReal_mono
      (h.full.landings hr (by linarith) hδ hm' (by linarith [T.dMax_nonneg])))
  have hK₀ : 0 < K₀ := zero_lt_one.trans_le hc.2.1
  let K := K₀ * 16 ^ e / p
  have hK : 0 < K := by unfold K; positivity
  have hcompare : T.critMeasure.real (outer T (center r R j) r R) ≤
      K * T.critMeasure.real (Q.F r δ j) := by
    refine (hg.outer_le hc hs₀ hr hm' hR _).trans ?_
    calc
      _ = K * (p * alphaArm T halfParam word4Alt r R) := by
        rw [← mul_assoc, show K * p = K₀ * 16 ^ e from div_mul_cancel₀ _ hp.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hpiv hK.le
  have herr (c : Bool) (E : Set (T.V → Bool))
      (hcov : LocalCover T (center r R j) c r δ N (Q.F r δ j \ E)) :
      T.critMeasure.real (Q.F r δ j \ E) ≤
        errorConstant N K C₁ c₁ C₃ * (δ ^ (c₁ / 4) + δ ^ (1 / 2 : ℝ)) *
          T.critMeasure.real (Q.F r δ j) := by
    have hsub : Q.F r δ j \ E ⊆ outer T (center r R j) r R :=
      fun _ hη => h.out hη.1
    refine (hcov.estimate hsub hr hR hδ hsmall hm hC₃ (hone c) (hthree c)).trans ?_
    refine (mul_le_mul_of_nonneg_left hcompare (by positivity)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    unfold errorConstant
    linarith only [show 0 ≤ 4 * C₁ * 8 ^ c₁ * K * δ ^ (1 / 2 : ℝ) by positivity,
      show 0 ≤ 36 * N * C₃ * K * δ ^ (c₁ / 4) by positivity]
  exact ⟨ha, hpiv, herr true _ h.black, herr false _ h.white⟩

/-- Geometry for the detailed reduction. Only the landing constant p and
the covering constant N must work for all small δ. The threshold may
absorb all mesh and landing scales. -/
def CoverGeometry (T : PeriodicTriangulation) : Prop :=
  ∃ N p : ℝ, 0 < N ∧ 0 < p ∧
    ∀ δ : ℝ, 0 < δ → δ < (2 : ℝ) ^ (-(13 : ℤ)) →
      ∃ s : ℝ, ∀ {r R : ℝ}, s ≤ r → 1 ≤ r → 20 * T.dMax ≤ δ * r → 100 * r ≤ R →
        ∃ Q : Quad T R, ∀ j, Q.Cover r δ p N j

/-- Choose δ, then absorb every scale threshold. The frame lemma supplies
hring from rectangular RSW. Only two words of the half-plane estimate
are needed. -/
theorem CoverGeometry.decay (hg : CoverGeometry T) {c₁ C₁ C₃ r₃ : ℝ}
    {s₀ K₀ : ℝ} (hc : OuterJoin T s₀ K₀)
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hC₃ : 0 < C₃)
    (hring : ∀ δ : ℝ, 0 < δ → δ < (2 : ℝ) ^ (-(13 : ℤ)) →
      ∃ s a : ℝ, 0 < a ∧ ∀ {r R : ℝ} (Q : Quad T R) (j : Fin (size r R)),
        s ≤ r → Q.Full r δ j → a ≤ T.critMeasure.real (Q.A r δ j))
    (hone : ∀ (c : Bool) {u v : ℝ}, 1 ≤ u → u ≤ v →
      alphaArm T halfParam (fun _ : Fin 1 => c) u v ≤ C₁ * (u / v) ^ c₁)
    (hthree : ∀ (c : Bool) {u v : ℝ}, r₃ ≤ u → u ≤ v → ∀ φ,
      alphaHalfPlane T halfParam φ (sideWord c) u v ≤ C₃ * (u / v) ^ 2) :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ {r R : ℝ}, 1 ≤ r → r ≤ R →
      alphaArm T halfParam word4Alt r R ≤ C₄ * (r / R) ^ (1 + c₁ / 2) := by
  obtain ⟨N, p, hN, hp, hdata⟩ := hg
  let e := 1 + c₁ / 2
  have hK₀ : 0 < K₀ := zero_lt_one.trans_le hc.2.1
  have he : 0 < errorConstant N (K₀ * 16 ^ e / p) C₁ c₁ C₃ := by unfold errorConstant; positivity
  obtain ⟨δ, hδ, hsmall, hε⟩ := garban_step1_choice_of_delta he hc₁
  obtain ⟨s, hd⟩ := hdata δ hδ hsmall
  obtain ⟨sA, a, ha, hA⟩ := hring δ hδ hsmall
  let d := max 1 (max r₃ (20 * T.dMax))
  let C := Real.sqrt (C₁ * 4 ^ c₁) / (a * (3 / 4) * p * Real.sqrt (1 / 36))
  refine of_good_scales (le_max_left 1 (max (max (max s s₀) sA) (d / δ))) (by linarith)
    (by unfold C; positivity : 0 < C) ?_
  intro r R hs₀ hR hgood
  obtain ⟨hr₁, hs⟩ := max_le_iff.mp hs₀
  have hr : 0 < r := by linarith
  obtain ⟨hss, hd'⟩ := max_le_iff.mp hs
  obtain ⟨hss', hsa⟩ := max_le_iff.mp hss
  obtain ⟨hs', hstart⟩ := max_le_iff.mp hss'
  have hscale : d ≤ δ * r := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hd'
  obtain ⟨h₁, h₃⟩ := max_le_iff.mp hscale
  obtain ⟨h₃', hm⟩ := max_le_iff.mp h₃
  obtain ⟨Q, hQ⟩ := hd hs' hr₁ hm hR
  obtain ⟨hw₁, hw₃, _⟩ := cover_widths hr hδ hsmall hm
  have hu := mul_le_mul_of_nonneg_right (root_bounds hδ hsmall).2 hr.le
  have hm' : 20 * T.dMax ≤ r := by
    have hδ₁ : δ ≤ 1 := hsmall.le.trans (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hδ₁ hr.le]
  refine Quad.bound (Q := Q) ?_ hr (by linarith) hδ hm' ha hp hε hC₁
    (hone true hr₁ (by linarith))
  intro j
  exact (hQ j).bounds (hA Q j hsa (hQ j).full) hgood hc hstart hN hp hC₁ hC₃ hr hR hδ hsmall hm
    (fun c => hone c (by linarith) (by linarith [T.dMax_nonneg]))
    (fun c => hthree c (by linarith) (by linarith [T.dMax_nonneg]))

/-! ## From the rectangular frame to the essential circuit -/

namespace Frame

/-- Close the list in the definition of a simple primal cycle. The
last-to-first edge is included in the polygonal trace. -/
theorem close_cycle {l : List T.V} (hl : T.IsSimplePrimalCycle l) :
    ∃ (v : T.V) (p : T.G.Walk v v), p.IsCycle ∧
      (∀ z ∈ p.support, z ∈ l) ∧
      ∀ y ∈ polyTrace (l.map T.pos), ∃ d ∈ p.darts, y ∈ closedSeg (T.pos d.fst) (T.pos d.snd) := by
  obtain ⟨hlen, hnd, hadj⟩ := hl
  have hn : l ≠ [] := by intro h; simp [h] at hlen
  have hc : l.IsChain T.G.Adj := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    have h := hadj ⟨i, by omega⟩
    simpa only [Nat.mod_eq_of_lt hi] using h
  let w := Walk.ofSupport l hn hc
  have hs : w.support = l := Walk.support_ofSupport _ _
  have he : T.G.Adj (l.getLast hn) (l.head hn) := by
    have h := hadj ⟨l.length - 1, by omega⟩
    rw [List.head_eq_getElem, List.getLast_eq_getElem]
    simpa only [Nat.sub_add_cancel (show 1 ≤ l.length by omega), Nat.mod_self] using h
  let p := w.concat he
  have hp : p.support = l ++ [l.head hn] := by rw [show p = w.concat he from rfl, Walk.support_concat, hs]
  have hpl : p.length = l.length := by
    have h := p.length_support
    rw [hp, List.length_append, List.length_singleton] at h
    omega
  refine ⟨_, p, Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨?_, by omega⟩, ?_, ?_⟩
  · rw [show p = w.concat he from rfl, Walk.dropLast_concat, Walk.isPath_def, Walk.support_copy, hs]
    exact hnd
  · intro z hz
    rw [hp, List.mem_append, List.mem_singleton] at hz
    exact hz.elim id (fun e => e.symm ▸ List.head_mem hn)
  · rintro y ⟨i, hi⟩
    have hi' : i.val < l.length := by simpa using i.isLt
    have hd : i.val < p.darts.length := by rwa [Walk.length_darts, hpl]
    refine ⟨p.darts[i.val], List.getElem_mem hd, ?_⟩
    rw [Walk.fst_darts_getElem hd, Walk.snd_darts_getElem hd, List.getElem_dropLast,
      List.getElem_tail]
    simp only [hp, List.getElem_append_left hi']
    simp only [List.getElem_map, List.length_map] at hi
    by_cases hnext : i.val + 1 < l.length
    · rw [List.getElem_append_left hnext]
      simpa only [Nat.mod_eq_of_lt hnext] using hi
    · have hi₁ : i.val + 1 = l.length := by omega
      rw [List.getElem_append_right (by omega)]
      simpa only [hi₁, Nat.mod_self, Nat.sub_self, List.getElem_cons_zero,
        List.head_eq_getElem] using hi

theorem circuit_of_polygon {l : List T.V} (hl : T.IsSimplePrimalCycle l)
    (hc : ∀ z ∈ l, z ∈ U \ K ∧ ω z = true)
    (hsep : ∀ a ∈ K, ∀ b ∈ D \ U, ∀ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) →
      γ 0 = T.pos a → γ 1 = T.pos b →
      ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ polyTrace (l.map T.pos)) :
    ω ∈ circuit T D U K := by
  obtain ⟨v, p, hp, hsub, he⟩ := close_cycle hl
  refine ⟨v, p, hp, ?_, fun z hz => hc z (hsub z hz)⟩
  intro a ha b hb γ hγ h₀ h₁
  obtain ⟨t, ht, hy⟩ := hsep a ha b hb γ hγ h₀ h₁
  exact ⟨t, ht, he _ hy⟩

/-- Supremum norm on the two plane coordinates. -/
def radius (y : ℂ) := max |y.re| |y.im|

theorem radius_le (y : ℂ) : radius y ≤ ‖y‖ :=
  max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)

theorem norm_le (y : ℂ) : ‖y‖ ≤ 2 * radius y := by
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (le_max_left _ _) (le_max_right _ _))

theorem radius_add (y z : ℂ) : radius (y + z) ≤ radius y + radius z := by
  unfold radius
  rw [Complex.add_re, Complex.add_im]
  exact max_le ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

theorem radius_dist (y z : ℂ) : radius y ≤ radius z + ‖y - z‖ := by
  have h := radius_add z (y - z)
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add le_rfl (radius_le _))

theorem radius_mul {t : ℝ} (ht : 0 ≤ t) (y : ℂ) : radius ((t : ℂ) * y) = t * radius y := by
  simp [radius, abs_mul, abs_of_nonneg ht, mul_max_of_nonneg _ _ ht]

theorem trace_bounds {l : List T.V} {lo hi : ℝ} (hl : T.IsSimplePrimalCycle l)
    (hb : ∀ z ∈ l, lo ≤ radius (T.pos z) ∧ radius (T.pos z) ≤ hi) :
    ∀ y ∈ polyTrace (l.map T.pos), lo - T.dMax ≤ radius y ∧ radius y ≤ hi + T.dMax := by
  rintro y ⟨i, t, ht, ht', he⟩
  have hi' : i.val < l.length := by simpa using i.isLt
  have hadj := hl.2.2 ⟨i.val, hi'⟩
  let z := l[i.val]
  let z' := l[(i.val + 1) % l.length]'(Nat.mod_lt _ (by omega))
  have hdist : ‖T.pos z - y‖ ≤ T.dMax := by
    have h : T.pos z - y = (t : ℂ) * (T.pos z - T.pos z') := by
      simp only [List.getElem_map, List.length_map] at he
      unfold z z'
      rw [he]
      push_cast
      ring
    rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans (T.edge_dist_le_dMax hadj)
  obtain ⟨h₁, h₂⟩ := hb z (List.getElem_mem hi')
  have hdist' := radius_dist y (T.pos z)
  rw [norm_sub_rev] at hdist'
  constructor <;> linarith [radius_dist (T.pos z) y]

/-- Winding at the core is computed along a segment from zero. Winding
outside the square is computed by continuing out along the same ray. -/
theorem separates_of_winding {P : List ℂ} {lo hi : ℝ} (hP : 1 ≤ P.length)
    (hhi : 0 < hi) (hv : ∀ z ∈ P, radius z ≤ hi)
    (ht : ∀ z ∈ polyTrace P, lo ≤ radius z ∧ radius z ≤ hi)
    (hw : windingSum P 0 ≠ 0)
    {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Set.Icc 0 1))
    (h₀ : radius (γ 0) < lo) (h₁ : hi < radius (γ 1)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ polyTrace P := by
  have hstart : windingSum P 0 = windingSum P (γ 0) := by
    have hpath : ContinuousOn (fun s : ℝ => (s : ℂ) * γ 0) (Set.Icc 0 1) := by fun_prop
    have h := windingSum_const_on_path P hP hpath (by
      intro s hs i he
      have hle := (ht _ ⟨i, he⟩).1
      rw [radius_mul hs.1] at hle
      have hn : 0 ≤ radius (γ 0) := (abs_nonneg _).trans (le_max_left _ _)
      exact h₀.not_ge (hle.trans (mul_le_of_le_one_left hn hs.2)))
    simpa using h
  have hend : windingSum P (γ 1) = 0 := by
    let η (s : ℝ) := ((1 + 3 * s : ℝ) : ℂ) * γ 1
    have hpath : ContinuousOn η (Set.Icc 0 1) := by unfold η; fun_prop
    have h := windingSum_const_on_path P hP hpath (by
      intro s hs i he
      have hle := (ht _ ⟨i, he⟩).2
      unfold η at hle
      have hs' : 1 ≤ 1 + 3 * s := by linarith [hs.1]
      rw [radius_mul (by linarith : 0 ≤ 1 + 3 * s)] at hle
      exact h₁.not_ge ((le_mul_of_one_le_left (hhi.trans h₁).le hs').trans hle))
    have hfar : 3 * hi ≤ ‖η 1 - 0‖ := by
      rw [sub_zero]
      apply le_trans _ (radius_le _)
      unfold η
      rw [radius_mul (by norm_num : (0 : ℝ) ≤ 1 + 3 * 1)]
      linarith
    have hz : windingSum P (η 1) = 0 :=
      windingSum_eq_zero_of_outside_disk P hP (fun z hz => by
        rw [sub_zero]
        linarith [norm_le z, hv z hz]) hfar
    simpa [η] using h.trans hz
  by_contra! hmiss
  have h := windingSum_const_on_path P hP hγ fun t ht' i he => hmiss t ht' ⟨i, he⟩
  exact hw (hstart.trans (h.trans hend))

def offset (T : PeriodicTriangulation) (q : ℤ × ℤ) : ℂ :=
  (q.1 : ℂ) * T.v₁ + (q.2 : ℂ) * T.v₂

theorem shifted_cycle {l : List T.V} (hl : T.IsSimplePrimalCycle l) (q : ℤ × ℤ) :
    T.IsSimplePrimalCycle (l.map (T.shiftV q)) := by
  refine ⟨by simpa using hl.1, hl.2.1.map (T.shiftV_bijective q).injective, ?_⟩
  intro i
  have hi : i.val < l.length := by simpa using i.isLt
  simp only [List.getElem_map, List.length_map, T.shiftV_adj]
  exact hl.2.2 ⟨i.val, hi⟩

theorem shifted_trace {l : List T.V} (q : ℤ × ℤ) {y : ℂ}
    (hy : y - offset T q ∈ polyTrace (l.map T.pos)) :
    y ∈ polyTrace ((l.map (T.shiftV q)).map T.pos) := by
  obtain ⟨i, t, ht₀, ht₁, h⟩ := hy
  refine ⟨⟨i.val, by simpa using i.isLt⟩, t, ht₀, ht₁, ?_⟩
  simp only [List.getElem_map, List.length_map, T.shiftV_pos, offset] at h ⊢
  rw [sub_eq_iff_eq_add.mp h]
  push_cast
  ring

theorem radius_shift (v z x : ℂ) (d : ℝ) (hd : ‖z - x‖ ≤ d) :
    radius (v - z) ≤ radius (v - x) + d := by
  have h := radius_dist (v - z) (v - x)
  rw [sub_sub_sub_cancel_left, norm_sub_rev] at h
  exact h.trans (add_le_add le_rfl hd)

theorem mem_square {Q : Quad T R} {j : Fin (size r R)} {v : T.V} :
    v ∈ Q.square r δ j ↔
      v ∈ Q.disk ∧ radius (T.pos v - center r R j) ≤ (1 - δ) * r / 2 := by
  simp only [Quad.square, block, Finset.mem_filter, radius, max_le_iff]

/-- Lattice translation of a frame around zero into the annulus of
the j-th grid square. Leave a full edge of clearance at both rims. -/
theorem insert {Q : Quad T R} {j : Fin (size r R)} {q : ℤ × ℤ}
    {l : List T.V} {lo hi : ℝ} (hQ : Q.Full r δ j)
    (hq : ‖offset T q - center r R j‖ ≤ T.dLambda)
    (hhi : 0 < hi) (hin : (1 - 2 * δ) * r / 2 + T.dLambda < lo - T.dMax)
    (hout : hi + T.dMax + T.dLambda ≤ (1 - δ) * r / 2)
    (hl : T.IsSimplePrimalCycle l)
    (hc : ∀ z ∈ l, shiftConfig T q ω z = true ∧ lo ≤ radius (T.pos z) ∧ radius (T.pos z) ≤ hi)
    (hw : windingSum (l.map T.pos) 0 ≠ 0) : ω ∈ Q.A r δ j := by
  have hq' := hq
  rw [norm_sub_rev] at hq'
  have hs : ∀ v ∈ Q.core r δ j, radius (T.pos v - offset T q) < lo - T.dMax := by
    intro v hv
    have hh := (mem_square.mp hv).2
    linarith [radius_shift (T.pos v) _ _ _ hq]
  refine circuit_of_polygon (shifted_cycle hl q) ?_ ?_
  · intro v hv
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
    obtain ⟨hcol, ha, hb⟩ := hc z hz
    have hpos : T.pos (T.shiftV q z) - offset T q = T.pos z := by
      rw [T.shiftV_pos, offset]
      abel
    have hbound : radius (T.pos (T.shiftV q z) - center r R j) ≤ (1 - δ) * r / 2 := by
      have h := radius_shift (T.pos (T.shiftV q z)) _ _ _ hq'
      rw [hpos] at h
      linarith [T.dMax_nonneg]
    have hadj : ∃ w, T.G.Adj (T.shiftV q z) w := by
      obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hz
      exact ⟨_, (T.shiftV_adj q _ _).mpr (hl.2.2 ⟨i, hi'⟩)⟩
    have hd := hQ _ hadj (max_le_iff.mp hbound).1 (max_le_iff.mp hbound).2
    refine ⟨Finset.mem_sdiff.mpr ⟨mem_square.mpr ⟨hd, hbound⟩, fun hv => ?_⟩, hcol⟩
    have h := hs _ hv
    rw [hpos] at h
    linarith [T.dMax_nonneg]
  · intro a ha b hb γ hγ h₀ h₁
    have hb' : (1 - δ) * r / 2 < radius (T.pos b - center r R j) := by
      obtain ⟨hd, hn⟩ := Finset.mem_sdiff.mp hb
      exact lt_of_not_ge fun h => hn (mem_square.mpr ⟨hd, h⟩)
    have ht : ContinuousOn (fun s => γ s - offset T q) (Set.Icc 0 1) :=
      hγ.sub continuousOn_const
    have hv : ∀ z ∈ l.map T.pos, radius z ≤ hi + T.dMax := by
      intro z hz
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
      exact (hc v hv).2.2.trans (le_add_of_nonneg_right T.dMax_nonneg)
    have hn : 1 ≤ (l.map T.pos).length := by rw [List.length_map]; have := hl.1; omega
    have hstart : radius (γ 0 - offset T q) < lo - T.dMax := by rw [h₀]; exact hs a ha
    have hend : hi + T.dMax < radius (γ 1 - offset T q) := by
      rw [h₁]
      linarith [radius_shift (T.pos b) _ _ _ hq']
    obtain ⟨t, ht', he⟩ := separates_of_winding hn (by linarith [T.dMax_nonneg] : 0 < hi + T.dMax)
      hv (trace_bounds hl fun z hz => (hc z hz).2) hw ht hstart hend
    exact ⟨t, ht', shifted_trace q he⟩

/-- The four long crossings centered on the sides of a square of
half-side kn. The frame has thickness comparable to n. -/
def rectangle (T : PeriodicTriangulation) (n k : ℝ) : Fin 4 → Set (T.V → Bool) :=
  ![horizBlackCross T 0 ((-(k * n) : ℝ) * Complex.I) ((2 * k + 1.2) * n) n,
    horizBlackCross T 0 ((k * n : ℝ) * Complex.I) ((2 * k + 1.2) * n) n,
    vertBlackCross T 0 (-(k * n) : ℝ) n ((2 * k + 1.2) * n),
    vertBlackCross T 0 (k * n : ℝ) n ((2 * k + 1.2) * n)]

/-- Rectangular RSW and Harris, followed by a lattice translation of
the entire frame. The support used for the shift is finite. -/
theorem probability (q : ℤ × ℤ) {n k m : ℝ} (hm : 0 < m)
    (hh : ∀ x, m ≤ T.critMeasure.real (horizBlackCross T 0 x ((2 * k + 1.2) * n) n))
    (hv : ∀ x, m ≤ T.critMeasure.real (vertBlackCross T 0 x n ((2 * k + 1.2) * n))) :
    m ^ 4 ≤ T.critMeasure.real (shiftConfig T q ⁻¹' ⋂ i, rectangle T n k i) := by
  let E := rectangle T n k
  have hf : ∀ i, ∃ S, DependsOnFinset (E i) S := by
    intro i
    fin_cases i
    · exact ⟨_, dependsOnFinset_horizBlackCross T _ _ _ _⟩
    · exact ⟨_, dependsOnFinset_horizBlackCross T _ _ _ _⟩
    · exact ⟨_, dependsOnFinset_vertBlackCross T _ _ _ _⟩
    · exact ⟨_, dependsOnFinset_vertBlackCross T _ _ _ _⟩
  choose S hS using hf
  let D := Finset.univ.biUnion S
  have hd : ∀ i, DependsOnFinset (E i) D :=
    fun i => dependsOnFinset_mono (fun _ hz =>
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hz⟩) (hS i)
  have hu : ∀ i, IsUpperSet (E i) := by
    intro i
    fin_cases i
    · exact isUpperSet_horizBlackCross T _ _ _ _
    · exact isUpperSet_horizBlackCross T _ _ _ _
    · exact isUpperSet_vertBlackCross T _ _ _ _
    · exact isUpperSet_vertBlackCross T _ _ _ _
  have hl : ∀ i, m ≤ T.critMeasure.real (E i) := by
    intro i
    fin_cases i
    · exact hh _
    · exact hh _
    · exact hv _
    · exact hv _
  have hall : DependsOnFinset (⋂ i, E i) D := by
    intro η ξ he
    simp only [Set.mem_iInter, fun i => hd i η ξ he]
  unfold critMeasure
  rw [percMeasure_shift_eq T halfParam q hall]
  have hp := harris_fkg_finset T halfParam Finset.univ E D
    (fun i _ => hu i) (fun i _ => hd i)
  have hall' : (⋂ i ∈ (Finset.univ : Finset (Fin 4)), E i) = ⋂ i, E i := by
    ext η
    simp
  rw [hall'] at hp
  apply le_trans _ hp
  have hprod (I : Finset (Fin 4)) : m ^ I.card ≤ ∏ i ∈ I, T.critMeasure.real (E i) := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i I hi ih =>
      rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, pow_succ']
      exact mul_le_mul (hl i) ih (by positivity) (hm.le.trans (hl i))
  simpa only [critMeasure, Finset.card_univ, Fintype.card_fin] using hprod Finset.univ

/-- Frame parameters fitting between the two concentric squares. -/
def thickness (δ r : ℝ) := δ * r / 8

def ratio (δ : ℝ) := 4 / δ - 6

theorem ratio_ge (hδ : 0 < δ) (hsmall : δ < (2 : ℝ) ^ (-(13 : ℤ))) : 2 ≤ ratio δ := by
  have h : 8 ≤ 4 / δ := (le_div_iff₀ hδ).mpr (by norm_num at hsmall; linarith)
  unfold ratio
  linarith

theorem clearance (hδ : 0 < δ)
    (hn : 100 * (T.dMax + T.dLambda) ≤ thickness δ r) :
    0 < thickness δ r ∧
    (1 - 2 * δ) * r / 2 + T.dLambda < (ratio δ - 0.55) * thickness δ r - T.dMax ∧
    (ratio δ + 0.65) * thickness δ r + T.dMax + T.dLambda ≤ (1 - δ) * r / 2 := by
  have hd : 0 ≤ T.dLambda := by unfold dLambda; positivity
  have h : ratio δ * thickness δ r = r / 2 - 6 * thickness δ r := by
    unfold ratio thickness
    field_simp
    ring
  unfold thickness at *
  have hpos := T.dMax_pos
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Four given rectangular crossings force the circuit in the protected
square. Both the lattice displacement and the edge padding are included
in the clearance. -/
theorem subset_circuit {Q : Quad T R} {j : Fin (size r R)} (hQ : Q.Full r δ j)
    (hδ : 0 < δ) (hsmall : δ < (2 : ℝ) ^ (-(13 : ℤ)))
    (hn : 100 * (T.dMax + T.dLambda) ≤ thickness δ r)
    {q : ℤ × ℤ} (hq : ‖offset T q - center r R j‖ ≤ T.dLambda) :
    (shiftConfig T q ⁻¹' ⋂ i, rectangle T (thickness δ r) (ratio δ) i) ⊆ Q.A r δ j := by
  intro η hη
  let k := ratio δ
  let n := thickness δ r
  have hc : ∀ i, shiftConfig T q η ∈ rectangle T n k i := Set.mem_iInter.mp hη
  have hd : 0 ≤ T.dLambda := by unfold dLambda; positivity
  have hk : 2 ≤ k := ratio_ge hδ hsmall
  obtain ⟨hpos, hin, hout⟩ := clearance hδ hn
  obtain ⟨l, hl, _, hcol, hw⟩ := four_rects_frame_cycle T true
    (m := n) (n := n) (k := k)
    (pB := (-(k * n) : ℝ) * Complex.I) (pT := (k * n : ℝ) * Complex.I)
    (pL := (-(k * n) : ℝ)) (pR := (k * n : ℝ)) hn le_rfl hk
    (by simpa using hd) (by simpa using hd) (by simpa using hd) (by simpa using hd)
    (ω := shiftConfig T q η) (hc 0) (hc 1) (hc 2) (hc 3)
  have hhi : 0 < (k + 0.65) * n := mul_pos (by linarith) hpos
  refine insert hQ hq hhi hin hout hl ?_ (by rw [hw]; positivity)
  intro v hv
  obtain ⟨hblack, hx, hy, hxy⟩ := hcol v hv
  exact ⟨hblack, le_max_iff.mpr hxy, max_le hx hy⟩

/-- A uniform lower bound for the black essential circuit event on every
full grid square. All constants here may depend on δ. -/
theorem ring (hRSW : AllScalesRSWStatement T) (δ : ℝ)
    (hδ : 0 < δ) (hsmall : δ < (2 : ℝ) ^ (-(13 : ℤ))) :
    ∃ s a : ℝ, 0 < a ∧ ∀ {r R : ℝ} (Q : Quad T R) (j : Fin (size r R)),
      s ≤ r → Q.Full r δ j → a ≤ T.critMeasure.real (Q.A r δ j) := by
  obtain ⟨cRSW, r₀, _, hc, _, hrect, _⟩ := hRSW
  let k := ratio δ
  let w := 2 * k + 1.2
  have hk : 2 ≤ k := ratio_ge hδ hsmall
  have hw : 0 < w := by unfold w; linarith
  have hm := (hc w hw).1
  let d := max (100 * (T.dMax + T.dLambda)) (r₀ w)
  refine ⟨8 * d / δ, cRSW w ^ 4, by positivity, ?_⟩
  intro r R Q j hs hQ
  have hd : d ≤ thickness δ r := by
    unfold thickness
    linarith [(div_le_iff₀ hδ).mp hs]
  obtain ⟨hn, hr₀⟩ := max_le_iff.mp hd
  obtain ⟨q, hq⟩ := exists_lattice_approx T (center r R j)
  have h₁ (x : ℂ) := hrect w 0 (thickness δ r) x hw hr₀
  have hf := probability (T := T) (k := k) (n := thickness δ r) q hm
    (fun x => (h₁ x).1) (fun x => (h₁ x).2.2.2.2.1)
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  exact hf.trans (measureReal_mono (subset_circuit hQ hδ hsmall hn hq))

end Frame

/-! ## Direct reduction when the pivotal and error estimates are available -/

/-- With RSW, only the disk, pivotal and error estimates are required
at one chosen small thickness. The circuit probability is then a theorem. -/
def PivotalGeometry (T : PeriodicTriangulation) : Prop :=
  ∃ δ s p : ℝ, 0 < δ ∧ δ < (2 : ℝ) ^ (-(13 : ℤ)) ∧ 0 < p ∧
    ∀ {r R : ℝ}, s ≤ r → 1 ≤ r → 20 * T.dMax ≤ r → 100 * r ≤ R →
      ∃ Q : Quad T R, ∀ j,
        Q.Full r δ j ∧
        p * alphaArm T halfParam word4Alt r R ≤ T.critMeasure.real (Q.F r δ j) ∧
        T.critMeasure.real (Q.F r δ j \ Q.EB r δ j) ≤ 1 / 4 * T.critMeasure.real (Q.F r δ j) ∧
        T.critMeasure.real (Q.F r δ j \ Q.EW r δ j) ≤ 1 / 4 * T.critMeasure.real (Q.F r δ j)

theorem PivotalGeometry.to_step1 (hg : PivotalGeometry T)
    (hring : ∀ δ : ℝ, 0 < δ → δ < (2 : ℝ) ^ (-(13 : ℤ)) →
      ∃ s a : ℝ, 0 < a ∧ ∀ {r R : ℝ} (Q : Quad T R) (j : Fin (size r R)),
        s ≤ r → Q.Full r δ j → a ≤ T.critMeasure.real (Q.A r δ j)) :
    Step1Geometry T := by
  obtain ⟨δ, s, p, hδ, hsmall, hp, hd⟩ := hg
  obtain ⟨sA, a, ha, hA⟩ := hring δ hδ hsmall
  refine ⟨δ, 1 / 4, hδ, le_rfl, max s sA, a, p, ha, hp, ?_⟩
  intro r R hs hr hm hR
  obtain ⟨hs', hsa⟩ := max_le_iff.mp hs
  obtain ⟨Q, hQ⟩ := hd hs' hr hm hR
  refine ⟨Q, fun j => ?_⟩
  obtain ⟨hfull, hpiv, hB, hW⟩ := hQ j
  exact ⟨hA Q j hsa hfull, hpiv, hB, hW⟩

/-- Full strict estimate from one-arm decay and the four Step 1
probability estimates on a common quadrilateral at each large scale. -/
theorem Step1Geometry.strict (hg : Step1Geometry T) (hone : OneArmDecayStatement T) :
    FourArmStrictStatement T := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := hone
  obtain ⟨C₄, hC₄, h₄⟩ := hg.decay hc₁ hC₁ (h₁ true)
  exact ⟨c₁ / 2, C₄, by linarith, hC₄, h₄⟩

/-! ## Reducing the local covers to obstructions away from the corners -/

/-- A site on the exterior vertex boundary of U joined in D outside U
to an arc L, whose black cluster does not reach K from that arc. -/
def Blocked (T : PeriodicTriangulation) (D U K L : Finset T.V) (η : T.V → Bool)
    (v : T.V) : Prop :=
  (∃ z ∈ U, T.G.Adj v z) ∧ Cluster.Connected T.G (D \ U) L η v ∧
    η ∉ Cluster.crossing T.G D L K

theorem pivotal_contact (hl : Disjoint L U)
    (hf : ω ∈ pivotal U (Cluster.crossing T.G D L B)) :
    ∃ v, (∃ z ∈ U, T.G.Adj v z) ∧ Cluster.Connected T.G (D \ U) L ω v := by
  let S : Fin 1 → Finset T.V := fun _ => U
  let η := fill U ω (fun _ => false)
  let ξ := fill U ω (fun _ => true)
  have hhit : η ∈ (Cluster.trace T.G D L S).hit 0 := by
    by_contra hmiss
    have he : Agree (D \ S 0) η ξ := fun v hv =>
      (fill_outside ω (fun _ => false) v hv).trans (fill_outside ω (fun _ => true) v hv).symm
    have hh := Cluster.noHit T.G D L B S 0 η ξ he hmiss
    have hη : η ∉ Cluster.crossing T.G D L B := hf.2
    have hξ : ξ ∈ Cluster.crossing T.G D L B := hf.1
    norm_num [crossingScore, eventValue, hη, hξ] at hh
  obtain ⟨z, hz, v, ha, u, hu, w, hw⟩ := Cluster.hit_neighbor (j := 0) hl hhit
  refine ⟨v, ⟨z, hz, ha⟩, u, hu, w, fun y hy => ?_⟩
  obtain ⟨hd, hc⟩ := hw y hy
  have hny : y ∉ U := by intro h; simp [η, fill, h] at hc
  exact ⟨Finset.mem_sdiff.mpr ⟨hd, hny⟩, by simpa [η, fill, hny] using hc⟩

theorem crossing_reverse :
    Cluster.crossing T.G D L B ⊆ Cluster.crossing T.G D B L := by
  rintro η ⟨a, ha, b, hb, w, hw⟩
  exact ⟨b, hb, a, ha, w.reverse, fun z hz => hw _ (by simpa using hz)⟩

theorem pivotal_reverse (hf : ω ∈ pivotal U (Cluster.crossing T.G D L B)) :
    ω ∈ pivotal U (Cluster.crossing T.G D B L) :=
  ⟨crossing_reverse hf.1, fun h => hf.2 (crossing_reverse h)⟩

/-- On a failure at least one of the two arcs has a blocked contact.
The search in pivotal_contact is run with the protected sites white. -/
theorem blocked_of_error (hl : Disjoint L U) (hb : Disjoint B U)
    (hf : ω ∈ pivotal U (Cluster.crossing T.G D L B)) (he : ω ∉ both T D L B K) :
    ∃ A, (A = L ∨ A = B) ∧ ∃ v, Blocked T D U K A ω v := by
  by_cases ha : ω ∈ Cluster.crossing T.G D L K
  · obtain ⟨v, hv, hc⟩ := pivotal_contact hb (pivotal_reverse hf)
    exact ⟨B, Or.inr rfl, v, hv, hc, fun h => he ⟨ha, h⟩⟩
  · obtain ⟨v, hv, hc⟩ := pivotal_contact hl hf
    exact ⟨L, Or.inl rfl, v, hv, hc, ha⟩

/-- Use black paths for either color by changing the view of the bits. -/
def view (c : Bool) (η : T.V → Bool) : T.V → Bool :=
  if c then η else flipConfig η

theorem Blocked.corner {z : ℂ} {v : T.V}
    (h : Blocked T D U K L (view (T := T) c ω) v) (hr : 0 < r) (hR : 100 * r ≤ R)
    (hδ : 0 < δ) (hsmall : δ < (2 : ℝ) ^ (-(13 : ℤ)))
    (hfar : ∀ u ∈ L, R / 4 ≤ ‖T.pos u - x‖) (hz : ‖z - x‖ ≤ r)
    (hv : ‖T.pos v - z‖ ≤ δ ^ (1 / 4 : ℝ) * r) :
    ω ∈ armEvent T (fun _ : Fin 1 => c) z (2 * δ ^ (1 / 4 : ℝ) * r) (r / 4) := by
  obtain ⟨u, hu, w, hw⟩ := h.2.1
  have hcolor (y : T.V) (hy : y ∈ w.support) : ω y = c := by
    have hc := (hw y hy).2
    cases c <;> simpa [view, flipConfig] using hc
  have hu' : r / 4 ≤ ‖T.pos u - z‖ := by
    have ht := norm_add_le (T.pos u - z) (z - x)
    rw [sub_add_sub_cancel] at ht
    linarith [hfar u hu]
  have hw' : 2 * δ ^ (1 / 4 : ℝ) * r < r / 4 := by
    linarith [mul_le_mul_of_nonneg_right (root_bounds hδ hsmall).1 hr.le]
  have hstart : ‖T.pos v - z‖ < 2 * δ ^ (1 / 4 : ℝ) * r := by
    linarith [show 0 < δ ^ (1 / 4 : ℝ) * r by positivity]
  obtain ⟨l, hl⟩ := exists_arm_of_monochromatic_walk T Set.univ c z hw' ω w
    (fun y hy => ⟨hcolor y hy, Set.mem_univ _⟩) hstart hu'
  exact ⟨fun _ => l, 0, fun _ => hl, fun _ _ h => (h (Subsingleton.elim _ _)).elim,
    fun _ _ h => by omega⟩

namespace Quad

variable (Q : Quad T R)

/-- The other direction of Hex is useful in extracting white contacts.
The direct Step 1 theorem needs only the exclusion in Quad. -/
def Complete : Prop :=
  Q.Hᶜ ⊆ flipConfig ⁻¹' Cluster.crossing T.G Q.disk Q.bottom Q.top

variable {Q}

theorem Complete.white_pivotal (hh : Q.Complete) (hf : ω ∈ pivotal U Q.H) :
    flipConfig ω ∈ pivotal U (Cluster.crossing T.G Q.disk Q.bottom Q.top) := by
  have he (c : Bool) : fill U (flipConfig ω) (fun _ => !c) = flipConfig (fill U ω (fun _ => c)) := by
    funext z
    by_cases hz : z ∈ U <;> simp [fill, flipConfig, hz]
  constructor
  · rw [show true = !false from rfl, he false]
    exact hh hf.2
  · rw [show false = !true from rfl, he true]
    exact Set.disjoint_left.mp Q.exclude hf.1

end Quad

/-- The geometric alternative left on the flat sides. For four proposed
corner centers z, only a blocked contact farther than δ^(1/4) r from
all four must be accounted for by a side test. The union and the
angular ordering here are those of the actual half-plane events. -/
def FlatCover (T : PeriodicTriangulation) (D U K L B : Finset T.V) (x : ℂ)
    (c : Bool) (r δ N : ℝ) (E : Set (T.V → Bool)) : Prop :=
  ∃ (z : Fin 4 → ℂ) (m : ℕ) (s : Fin m → Side),
    (∀ k, ‖z k - x‖ ≤ r) ∧ (m : ℝ) * δ ≤ N ∧
    (∀ k, ‖(s k).anchor T - x‖ ≤ r) ∧
    ∀ η ∈ E, ∀ A, A = L ∨ A = B → ∀ v, Blocked T D U K A (view (T := T) c η) v →
      (∀ k, δ ^ (1 / 4 : ℝ) * r < ‖T.pos v - z k‖) →
      η ∈ ⋃ k, (s k).test T c (3 * δ * r) (δ ^ (1 / 4 : ℝ) * r / 2)

theorem FlatCover.localCover {N : ℝ} {E : Set (T.V → Bool)}
    (h : FlatCover T D U K L B x c r δ N E) (hr : 0 < r) (hR : 100 * r ≤ R)
    (hδ : 0 < δ) (hsmall : δ < (2 : ℝ) ^ (-(13 : ℤ)))
    (hl : Disjoint L U) (hb : Disjoint B U)
    (hfar : ∀ A, A = L ∨ A = B → ∀ u ∈ A, R / 4 ≤ ‖T.pos u - x‖)
    (hbad : ∀ η ∈ E, view (T := T) c η ∈ pivotal U (Cluster.crossing T.G D L B) ∧
      view (T := T) c η ∉ both T D L B K) :
    LocalCover T x c r δ N E := by
  obtain ⟨z, m, s, hz, hm, hs, hside⟩ := h
  refine ⟨z, m, s, hz, hm, hs, ?_⟩
  intro η hη
  obtain ⟨hf, he⟩ := hbad η hη
  obtain ⟨A, hA, v, hv⟩ := blocked_of_error hl hb hf he
  by_cases hcorner : ∃ k, ‖T.pos v - z k‖ ≤ δ ^ (1 / 4 : ℝ) * r
  · obtain ⟨k, hk⟩ := hcorner
    exact Or.inl (Set.mem_iUnion.mpr ⟨k, hv.corner hr hR hδ hsmall (hfar A hA) (hz k) hk⟩)
  · exact Or.inr (hside η hη A hA v hv fun k => lt_of_not_ge fun hk => hcorner ⟨k, hk⟩)

/-- A constructor for the detailed input requiring only the flat-side
obstruction analysis in the two local covers. -/
theorem Quad.Cover.of_flat {Q : Quad T R} {j : Fin (size r R)} {p N : ℝ}
    (hr : 0 < r) (hR : 100 * r ≤ R) (hδ : 0 < δ) (hsmall : δ < (2 : ℝ) ^ (-(13 : ℤ)))
    (hm : 20 * T.dMax ≤ r) (hh : Q.Complete) (hfull : Q.Full r δ j)
    (hland : p * alphaArm T halfParam word4Alt r R ≤
      T.critMeasure.real (Q.EB r δ j ∩ Q.EW r δ j))
    (hout : Q.F r δ j ⊆ outer T (center r R j) r R)
    (hB : FlatCover T Q.disk (Q.square r δ j) (Q.core r δ j) Q.left Q.right
      (center r R j) true r δ N (Q.F r δ j \ Q.EB r δ j))
    (hW : FlatCover T Q.disk (Q.square r δ j) (Q.core r δ j) Q.bottom Q.top
      (center r R j) false r δ N (Q.F r δ j \ Q.EW r δ j)) :
    Q.Cover r δ p N j := by
  have hsep : 6 * r ≤ R := by linarith
  obtain ⟨hl, hu, hb, ht⟩ := Q.outside hr hsep hδ hm j
  refine ⟨hfull, hland, hout, ?_, ?_⟩
  · exact hB.localCover hr hR hδ hsmall hl hu
      (fun A hA => Q.sides_far hr hsep hm j A (Or.inl hA)) (fun _ h => h)
  · exact hW.localCover hr hR hδ hsmall hb ht
      (fun A hA => Q.sides_far hr hsep hm j A (Or.inr hA))
      (fun _ h => ⟨hh.white_pivotal h.1, h.2⟩)

/-! ## Exterior arms forced by pivotality

Here we prove the paths, their colors, and vertex disjointness, retaining
the boundary arc to which each arm belongs. The bulk event also
tests the polar angles at the outer *vertices*. We keep this ordering
issue separate from disjointness.
-/

theorem no_common_site {v : T.V}
    (hf : ω ∈ pivotal U (Cluster.crossing T.G D L B))
    (hl : Cluster.Connected T.G (D \ U) L ω v) (hb : Cluster.Connected T.G (D \ U) B ω v) :
    False := by
  obtain ⟨a, ha, w, hw⟩ := hl
  obtain ⟨b, hb, q, hq⟩ := hb
  apply hf.2
  refine ⟨b, hb, a, ha, q.reverse.append w, fun z hz => ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
  obtain ⟨hD, hω⟩ := hz.elim (hq z) (hw z)
  exact ⟨(Finset.mem_sdiff.mp hD).1, by simp [fill, (Finset.mem_sdiff.mp hD).2, hω]⟩

/-- On a pivotal configuration one can trim the arm to a specified
annulus while preserving connectivity to its own boundary arc. -/
theorem arm_to_arc (hfar : ∀ u ∈ L, b ≤ ‖T.pos u - x‖)
    (hnear : ∀ z ∈ U, ‖T.pos z - x‖ + T.dMax < a) (hab : a < b)
    (hl : Disjoint L U)
    (hf : view (T := T) c ω ∈ pivotal U (Cluster.crossing T.G D L B)) :
    ∃ l, IsArmIn T Set.univ c x a b ω l ∧
      ∀ v ∈ l, Cluster.Connected T.G (D \ U) L (view (T := T) c ω) v := by
  obtain ⟨v, ⟨z, hz, ha⟩, u, hu, w, hw⟩ := pivotal_contact hl hf
  have hv : ‖T.pos v - x‖ < a := by
    have ht := norm_add_le (T.pos v - T.pos z) (T.pos z - x)
    rw [sub_add_sub_cancel] at ht
    linarith [T.edge_dist_le_dMax ha, hnear z hz]
  let S := {y : ℂ | ∃ t ∈ w.support, T.pos t = y}
  have hc (y : T.V) (hy : y ∈ w.support) : ω y = c ∧ T.pos y ∈ S := by
    have h := (hw y hy).2
    refine ⟨?_, y, hy, rfl⟩
    cases c <;> simpa [view, flipConfig] using h
  obtain ⟨l, hn, hnd, hw', hcol, hi, hstart, hend⟩ :=
    exists_arm_of_monochromatic_walk T S c x hab ω w hc hv (hfar u hu)
  refine ⟨l, ⟨hn, hnd, hw', fun y hy => ⟨(hcol y hy).1, Set.mem_univ _⟩, hi, hstart, hend⟩, ?_⟩
  intro y hy
  obtain ⟨t, ht, he⟩ := (hcol y hy).2
  obtain rfl := T.pos_injective he
  exact ⟨u, hu, w.dropUntil t ht, fun _ h => hw _ (w.support_dropUntil_subset_support ht h)⟩

namespace Quad

abbrev arc (Q : Quad T R) : Fin 4 → Finset T.V := ![Q.left, Q.bottom, Q.right, Q.top]

/-- A collection of arm witnesses indexed by the four specified arcs.
The complete disk is needed to see the vertical white paths. -/
theorem Complete.exterior {Q : Quad T R} (hh : Q.Complete)
    (hr : 0 < r) (hR : 100 * r ≤ R) (hδ : 0 < δ) (hm : 20 * T.dMax ≤ r)
    {j : Fin (size r R)} (hf : ω ∈ Q.F r δ j) :
    ∃ l : Fin 4 → List T.V,
      (∀ i, IsArmIn T Set.univ (word4Alt i) (center r R j)
        (2 * r + 2 * T.dMax) (R / 4) ω (l i)) ∧
      (∀ i k, i ≠ k → ∀ v ∈ l i, v ∉ l k) ∧
      (∀ i, ∀ v ∈ l i, Cluster.Connected T.G (Q.disk \ Q.square r δ j) (Q.arc i)
        (view (T := T) (word4Alt i) ω) v) := by
  have hsep : 6 * r ≤ R := by linarith
  have hn (z : T.V) (hz : z ∈ Q.square r δ j) :
      ‖T.pos z - center r R j‖ + T.dMax < 2 * r + 2 * T.dMax := by
    linarith [near hr hδ hm j z hz, T.dMax_nonneg]
  have hab : 2 * r + 2 * T.dMax < R / 4 := by linarith
  obtain ⟨hl, hu, hb, ht⟩ := Q.outside hr hsep hδ hm j
  have hfw := hh.white_pivotal hf
  have hfar := Q.sides_far hr hsep hm j
  have hex (i : Fin 4) : ∃ l, IsArmIn T Set.univ (word4Alt i) (center r R j)
        (2 * r + 2 * T.dMax) (R / 4) ω l ∧
      ∀ v ∈ l, Cluster.Connected T.G (Q.disk \ Q.square r δ j) (Q.arc i)
        (view (T := T) (word4Alt i) ω) v := by
    fin_cases i
    · exact arm_to_arc (B := Q.right) (c := true) (hfar _ (Or.inl (Or.inl rfl))) hn hab hl hf
    · exact arm_to_arc (B := Q.top) (c := false) (hfar _ (Or.inr (Or.inl rfl))) hn hab hb hfw
    · exact arm_to_arc (B := Q.left) (c := true) (hfar _ (Or.inl (Or.inr rfl))) hn hab hu
        (pivotal_reverse hf)
    · exact arm_to_arc (B := Q.bottom) (c := false) (hfar _ (Or.inr (Or.inr rfl))) hn hab ht
        (pivotal_reverse hfw)
  choose l harm hlink using hex
  refine ⟨l, harm, ?_, hlink⟩
  intro i k hik v hvi hvk
  have he : word4Alt i = word4Alt k :=
    ((harm i).choose_spec.2.2.1 v hvi).1.symm.trans ((harm k).choose_spec.2.2.1 v hvk).1
  have hi := hlink i v hvi
  have hk := hlink k v hvk
  fin_cases i <;> fin_cases k <;> first
    | exact hik rfl
    | exact (by decide : word4Alt 0 ≠ word4Alt 1) he
    | exact (by decide : word4Alt 1 ≠ word4Alt 0) he
    | exact no_common_site hf hi hk
    | exact no_common_site hf hk hi
    | exact no_common_site hfw hi hk
    | exact no_common_site hfw hk hi

theorem Complete.unordered {Q : Quad T R} (hh : Q.Complete)
    (hr : 0 < r) (hR : 100 * r ≤ R) (hδ : 0 < δ) (hm : 20 * T.dMax ≤ r)
    (j : Fin (size r R)) :
    Q.F r δ j ⊆ unorderedArmEvent T Set.univ word4Alt (center r R j)
      (2 * r + 2 * T.dMax) (R / 4) := by
  intro η hη
  obtain ⟨l, ha, hd, _⟩ := hh.exterior hr hR hδ hm hη
  exact ⟨l, ha, hd⟩

end Quad

/-- Given only the disk, pivotal and error estimates, all the needed
circuit and one-arm estimates follow from RSW. -/
theorem PivotalGeometry.strict (hg : PivotalGeometry T) (hRSW : AllScalesRSWStatement T) :
    FourArmStrictStatement T :=
  (hg.to_step1 (Frame.ring hRSW)).strict (thm_prop_2_14_part1_one_arm_decay T hRSW)

/-- With the more detailed geometric cover, the critical three-arm
upper bounds suffice in place of the two error estimates. -/
theorem CoverGeometry.strict (hg : CoverGeometry T) (hRSW : AllScalesRSWStatement T)
    {s₀ K₀ : ℝ} (hc : OuterJoin T s₀ K₀)
    (hfive : CriticalFiveArmStatement T) : FourArmStrictStatement T := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hone⟩ := thm_prop_2_14_part1_one_arm_decay T hRSW
  obtain ⟨c₅, C₅, r₅, hc₅, hcC, _, hb⟩ := hfive
  have h₃ : ∀ (c : Bool) {u v : ℝ}, r₅ ≤ u → u ≤ v → ∀ φ,
      alphaHalfPlane T halfParam φ (sideWord c) u v ≤ C₅ * (u / v) ^ 2 := by
    intro c u v hu hv φ
    obtain ⟨_, _, _, _, hhp⟩ := hb hu hv
    cases c
    · exact (hhp φ).2.2.1
    · exact (hhp φ).2.2.2
  obtain ⟨C₄, hC₄, h₄⟩ := hg.decay hc hc₁ hC₁ (hc₅.trans_le hcC) (Frame.ring hRSW) hone h₃
  exact ⟨c₁ / 2, C₄, by linarith, hC₄, h₄⟩

end

end PercolationRSW.Garban.Grid
