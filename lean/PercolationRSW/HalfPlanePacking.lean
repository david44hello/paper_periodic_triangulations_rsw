-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ArmsAndPlugs
public import PercolationRSW.ArmCorridors
public import PercolationRSW.ArmLanding
public import PercolationRSW.PlanarCrossings
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Half-plane packing for Proposition 2.17(2)

Work in rotated coordinates in a fixed rectangular window. Paths are
continuous traces on monochromatic straight primal edges, so they may stop partway
along an edge. Only the two colors on this finite window enter the selections.

For two arms select the leftmost foot connected to the right. For three arms look
downward from ends of opposite-color paths from the top. At each such column take
the highest lower endpoint among edges met on horizontal crossings, then minimize
that height over the columns. This version avoids a separate highest-path theorem.
A deterministic choice among ties suffices, even for a horizontal row of vertices.

`two_packing` and `three_packing` give the bounds from local trace probabilities.
`Layout.Works.prob` derives those probabilities from exterior landing estimates
and finite lists of RSW rectangles by locally monotone Harris--FKG. The remaining
input to `upper` is the construction of the layouts in `TwoData` and `ThreeData`.
`UniformData.bounds` combines it with the comparable-scale result.
-/

namespace PercolationRSW.HalfPlanePacking

open MeasureTheory

noncomputable section

variable {T : PeriodicTriangulation} {c : Bool} {ω : T.V → Bool} {r R : ℝ}

abbrev J := Set.Icc (0 : ℝ) 1

/-- A choice of local coordinates and finite support, common to all packing cells. -/
structure Window (T : PeriodicTriangulation) where
  origin : ℂ
  angle : ℝ
  sites : Finset T.V
  L : ℝ

variable (D : Window T)

def Window.view (z : ℂ) : ℂ :=
  Complex.exp (-(D.angle * Complex.I)) * (z - D.origin)

def Window.atSite (v : T.V) : ℂ := D.view (T.pos v)

theorem Window.view_dist (z w : ℂ) : ‖D.view z - D.view w‖ = ‖z - w‖ := by
  unfold Window.view
  rw [← mul_sub, sub_sub_sub_cancel_right, norm_mul,
    show -(D.angle * Complex.I) = ((-D.angle : ℝ) : ℂ) * Complex.I by simp,
    Complex.norm_exp_ofReal_mul_I, one_mul]

theorem Window.view_injective : Function.Injective D.view := by
  intro z w he
  have h := D.view_dist z w
  rwa [he, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at h

theorem Window.segment {z w p : ℂ} (h : p ∈ closedSeg (D.view z) (D.view w)) :
    ∃ q ∈ closedSeg z w, D.view q = p := by
  obtain ⟨t, ht, ht', rfl⟩ := h
  refine ⟨_, ⟨t, ht, ht', rfl⟩, ?_⟩
  unfold Window.view
  push_cast
  ring

theorem Window.map_segment {z w p : ℂ} (h : p ∈ closedSeg z w) :
    D.view p ∈ closedSeg (D.view z) (D.view w) := by
  obtain ⟨t, ht, ht', rfl⟩ := h
  refine ⟨t, ht, ht', ?_⟩
  unfold Window.view
  push_cast
  ring

/-- The part of the finite window colored `c`. -/
def ink (ω : T.V → Bool) (c : Bool) : Set T.V := {v | v ∈ D.sites ∧ ω v = c}

/-- A point on an edge with both endpoints in the indicated set. -/
def track (A : Set T.V) : Set ℂ :=
  {z | ∃ u ∈ A, ∃ v ∈ A, T.G.Adj u v ∧ z ∈ closedSeg (D.atSite u) (D.atSite v)}

def Trace (A : Set T.V) (γ : ℝ → ℂ) : Prop :=
  ContinuousOn γ J ∧ ∀ t ∈ J, γ t ∈ track D A

theorem track_mono {A B : Set T.V} (h : A ⊆ B) : track D A ⊆ track D B := by
  rintro z ⟨u, hu, v, hv, a, hs⟩
  exact ⟨u, h hu, v, h hv, a, hs⟩

theorem track_disjoint {A B : Set T.V} (h : Disjoint A B) :
    Disjoint (track D A) (track D B) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨u, hu, v, hv, a, hs⟩ ⟨w, hw, x, hx, b, ht⟩
  obtain ⟨p, hp, hp'⟩ := D.segment hs
  obtain ⟨q, hq, hq'⟩ := D.segment ht
  have he := D.view_injective (hp'.trans hq'.symm)
  subst q
  exact Set.disjoint_left.mp (T.disjoint_closedSeg_of_disjoint_endpoints a b
    (fun e => Set.disjoint_left.mp h hu (e.symm ▸ hw))
    (fun e => Set.disjoint_left.mp h hu (e.symm ▸ hx))
    (fun e => Set.disjoint_left.mp h hv (e.symm ▸ hw))
    (fun e => Set.disjoint_left.mp h hv (e.symm ▸ hx))) hp hq

theorem ink_disjoint (ω : T.V → Bool) (c : Bool) :
    Disjoint (ink D ω c) (ink D ω (!c)) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨_, h⟩ ⟨_, h'⟩
  cases c <;> simp_all

/-- A nontrivial primal walk provides a trace with the prescribed endpoints. -/
theorem trace_of_walk {A : Set T.V} {l : List T.V} (hl : 2 ≤ l.length)
    (hw : IsVertexWalk T.G l) (ha : ∀ v ∈ l, v ∈ A) :
    ∃ γ, Trace D A γ ∧ γ 0 = D.atSite (l[0]'(by omega)) ∧
      γ 1 = D.atSite (l[l.length - 1]'(by omega)) := by
  have hn : 2 ≤ (l.map D.atSite).length := by simpa using hl
  refine ⟨plCurve (l.map D.atSite), ⟨plCurve_continuousOn _ hn, ?_⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨k, hk, h⟩ := plCurve_mem_seg _ hn ht
    rw [List.length_map] at hk
    rw [List.getElem_map, List.getElem_map] at h
    exact ⟨_, ha _ (List.getElem_mem _), _, ha _ (List.getElem_mem _), hw k hk, h⟩
  · rw [plCurve_zero _ hn, List.getElem_map]
  · simp only [plCurve_one _ hn, List.getElem_map, List.length_map]

/-- Concatenate curves, recording which piece contains each point. -/
private theorem join_curves {f g : ℝ → ℂ} (hf : ContinuousOn f J) (hg : ContinuousOn g J)
    (he : f 1 = g 0) :
    ∃ h : ℝ → ℂ, ContinuousOn h J ∧ h 0 = f 0 ∧ h 1 = g 1 ∧
      ∀ t ∈ J, (∃ s ∈ J, h t = f s) ∨ (∃ s ∈ J, h t = g s) := by
  let h := fun t : ℝ => if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1)
  refine ⟨h, ?_, by norm_num [h], by norm_num [h], ?_⟩
  · have hJ : J = Set.Icc 0 (1 / 2) ∪ Set.Icc (1 / 2) 1 := by
      ext t
      simp only [J, Set.mem_Icc, Set.mem_union]
      constructor
      · rintro ⟨a,b⟩
        rcases le_total t (1 / 2) with h' | h'
        · exact Or.inl ⟨a,h'⟩
        · exact Or.inr ⟨h',b⟩
      · rintro (⟨a,b⟩ | ⟨a,b⟩) <;> constructor <;> linarith
    rw [hJ]
    apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
    · have hh : ContinuousOn (fun t => f (2 * t)) (Set.Icc 0 (1 / 2)) :=
        hf.comp (by fun_prop) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      exact hh.congr fun t ht => ite_eq_left ht.2
    · have hh : ContinuousOn (fun t => g (2 * t - 1)) (Set.Icc (1 / 2) 1) :=
        hg.comp (by fun_prop) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      apply hh.congr
      intro t ht
      by_cases h' : t ≤ 1 / 2
      · rw [le_antisymm h' ht.1]
        norm_num [h, he]
      · exact ite_eq_right h'
  · intro t ht
    by_cases h' : t ≤ 1 / 2
    · exact Or.inl ⟨2*t, ⟨by linarith [ht.1], by linarith⟩, ite_eq_left h'⟩
    · exact Or.inr ⟨2*t-1, ⟨by linarith, by linarith [ht.2]⟩, ite_eq_right h'⟩

section TraceJoining

variable {D} {A : Set T.V} {f g : ℝ → ℂ}

/-- Traverse the portion between two contacts in either direction. -/
theorem Trace.between (h : Trace D A f) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    ∃ q, Trace D A q ∧ q 0 = f s ∧ q 1 = f t ∧
      ∀ u ∈ J, ∃ v ∈ J, q u = f v := by
  let a (u : ℝ) := (1 - u) * s + u * t
  have ha : Set.MapsTo a J J := by
    intro u hu
    unfold a
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) hs.1) (mul_nonneg hu.1 ht.1),
      by linarith [mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr hu.2),
        mul_le_mul_of_nonneg_left ht.2 hu.1]⟩
  refine ⟨f ∘ a, ⟨h.1.comp (by unfold a; fun_prop) ha, fun _ hu => h.2 _ (ha hu)⟩,
    by simp [a], by simp [a], fun u hu => ⟨a u, ha hu, rfl⟩⟩

/-- Glue same-color traces at any common point, with no new points in the result. -/
theorem Trace.splice (hf : Trace D A f) (hg : Trace D A g) {s t : ℝ}
    (hs : s ∈ J) (ht : t ∈ J) (he : f s = g t) :
    ∃ q, Trace D A q ∧ q 0 = f 0 ∧ q 1 = g 1 ∧
      ∀ u ∈ J, (∃ v ∈ J, q u = f v) ∨ (∃ v ∈ J, q u = g v) := by
  obtain ⟨a, ha, ha₀, ha₁, hao⟩ := hf.between (show (0 : ℝ) ∈ J from ⟨le_rfl, zero_le_one⟩) hs
  obtain ⟨b, hb, hb₀, hb₁, hbo⟩ := hg.between ht (show (1 : ℝ) ∈ J from ⟨zero_le_one, le_rfl⟩)
  obtain ⟨q, hq, hq₀, hq₁, hqo⟩ :=
    join_curves ha.1 hb.1 (ha₁.trans (he.trans hb₀.symm))
  refine ⟨q, ⟨hq, ?_⟩, hq₀.trans ha₀, hq₁.trans hb₁, ?_⟩
  · intro u hu
    rcases hqo u hu with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
    · rw [e]; exact ha.2 v hv
    · rw [e]; exact hb.2 v hv
  · intro u hu
    rcases hqo u hu with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
    · rw [e]; exact Or.inl (hao v hv)
    · rw [e]; exact Or.inr (hbo v hv)

end TraceJoining

/-! ## Finite extremal selections -/

variable {α : Type} {S : Finset α} {P : α → Prop} {f : α → ℝ}

/-- Fix ties once as a function of the set and score. -/
def select (S : Finset α) (P : α → Prop) (f : α → ℝ) : Option α := by
  classical
  let s := S.filter P
  exact if h : s.Nonempty then some (Classical.choose (s.exists_min_image f h)) else none

theorem select_spec {x : α} (hx : x ∈ S) (hp : P x) (f : α → ℝ) :
    ∃ y, select S P f = some y ∧ y ∈ S ∧ P y ∧ ∀ z ∈ S, P z → f y ≤ f z := by
  classical
  let s := S.filter P
  have hn : s.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx,hp⟩⟩
  unfold select
  rw [dite_eq_left hn]
  refine ⟨_, rfl, ?_⟩
  have hs := Classical.choose_spec (s.exists_min_image f hn)
  exact ⟨(Finset.mem_filter.mp hs.1).1, (Finset.mem_filter.mp hs.1).2,
    fun z hz hz' => hs.2 z (Finset.mem_filter.mpr ⟨hz,hz'⟩)⟩

/-- Membership of the selected site in a cell. -/
def selectedIn (choice : (T.V → Bool) → Option α) (U : Set α) : Set (T.V → Bool) :=
  {ω | ∃ a ∈ U, choice ω = some a}

theorem selectedIn_disjoint {ι : Type} (choice : (T.V → Bool) → Option α)
    {U : ι → Set α} (h : Pairwise fun i j => Disjoint (U i) (U j)) :
    Pairwise fun i j => Disjoint (selectedIn (T := T) choice (U i)) (selectedIn choice (U j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro ω ⟨a, ha, e⟩ ⟨b, hb, e'⟩
  have he : a = b := Option.some.inj (e.symm.trans e')
  exact Set.disjoint_left.mp (h hij) ha (he.symm ▸ hb)

theorem measurable_selection (g : Set T.V → Set T.V → Option α) (c : Bool) (U : Set α) :
    MeasurableSet (selectedIn (T := T) (fun ω => g (ink D ω c) (ink D ω (!c))) U) := by
  let E := selectedIn (T := T) (fun ω => g (ink D ω c) (ink D ω (!c))) U
  have dep : DependsOnFinset E D.sites := by
    intro ω ω' he
    have h (b : Bool) : ink D ω b = ink D ω' b := by
      ext v
      exact and_congr_right fun hv => by rw [he v hv]
    simp only [E, selectedIn, Set.mem_ofPred_eq, h]
  have heq : E = D.sites.restrict ⁻¹' {f : D.sites → Bool | extendFalse D.sites f ∈ E} := by
    ext ω
    apply dep
    intro v hv
    simp [extendFalse, hv, Finset.restrict]
  change MeasurableSet E
  rw [heq]
  exact (Finset.measurable_restrict _) MeasurableSet.of_discrete

/-! ## The two-arm event -/

/-- Intersection with height zero, for an edge oriented from nonpositive to positive. -/
def footPoint (e : T.V × T.V) : ℂ :=
  let a := D.atSite e.1
  let b := D.atSite e.2
  let t := -a.im / (b.im - a.im)
  ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b

def foot (e : T.V × T.V) : ℝ := (footPoint D e).re

def Bottom (A : Set T.V) (e : T.V × T.V) : Prop :=
  e.1 ∈ A ∧ e.2 ∈ A ∧ T.G.Adj e.1 e.2 ∧ (D.atSite e.1).im ≤ 0 ∧ 0 < (D.atSite e.2).im

variable {D} {A B : Set T.V} {e e' : T.V × T.V}

theorem Bottom.point (h : Bottom D A e) :
    footPoint D e ∈ track D A ∧ (footPoint D e).im = 0 := by
  obtain ⟨ha, hb, hadj, h₁, h₂⟩ := h
  have hd : 0 < (D.atSite e.2).im - (D.atSite e.1).im := by linarith
  constructor
  · refine ⟨_, ha, _, hb, hadj, - (D.atSite e.1).im / _, ?_, ?_, rfl⟩
    · exact div_nonneg (neg_nonneg.mpr h₁) hd.le
    · rw [div_le_iff₀ hd]
      linarith
  · simp only [footPoint, Complex.add_im, Complex.im_ofReal_mul]
    field_simp
    ring

/-- The right-hand arm stays to the right of the left exit and below height L. -/
def ToRight (D : Window T) (A : Set T.V) (e : T.V × T.V) : Prop :=
  Bottom D A e ∧ ∃ γ, Trace D A γ ∧ γ 0 = footPoint D e ∧ D.L ≤ (γ 1).re ∧
    ∀ t ∈ J, -D.L < (γ t).re ∧ 0 ≤ (γ t).im ∧ (γ t).im ≤ D.L

/-- The opposite arm has only its foot on the base and exits on the left. -/
def ToLeft (D : Window T) (B : Set T.V) (e : T.V × T.V) : Prop :=
  Bottom D B e ∧ ∃ γ, Trace D B γ ∧ γ 0 = footPoint D e ∧ (γ 1).re ≤ -D.L ∧
    (γ 1).im ≤ D.L ∧
    ∀ t ∈ J, -2 * D.L ≤ (γ t).re ∧ (γ t).re ≤ D.L ∧ (0 < t → 0 < (γ t).im)

private theorem continuous_mk {f g : ℝ → ℝ} (hf : ContinuousOn f J)
    (hg : ContinuousOn g J) : ContinuousOn (fun t => (⟨f t, g t⟩ : ℂ)) J := by
  have hc : ContinuousOn (fun t => (f t : ℂ) + (g t : ℂ) * Complex.I) J := by fun_prop
  exact hc.congr fun t _ => by apply Complex.ext <;> simp

/-- Extend the right path along the base from the far left, and the left path upward
at its exit. An intersection can only occur on the base, at the left foot. -/
theorem foot_order (hab : Disjoint A B) (ha : ToRight D A e) (hb : ToLeft D B e') :
    foot D e' ≤ foot D e := by
  obtain ⟨he, f, hf, hf₀, hf₁, hfr⟩ := ha
  obtain ⟨he', g, hg, hg₀, hg₁, hgL, hgr⟩ := hb
  have hfim : (f 0).im = 0 := by rw [hf₀, he.point.2]
  have hgim : (g 0).im = 0 := by rw [hg₀, he'.point.2]
  have h0 : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ J := ⟨zero_le_one, le_rfl⟩
  have hL : 0 < D.L := ((hgr 1 h1).2.2 zero_lt_one).trans_le hgL
  let a : ℝ → ℂ := fun t => ⟨(1 - t) * (-2 * D.L) + t * (f 0).re, 0⟩
  let b : ℝ → ℂ := fun t => ⟨(g 1).re, (1 - t) * (g 1).im + t * D.L⟩
  have ha : ContinuousOn a J := by unfold a; apply continuous_mk <;> fun_prop
  have hb : ContinuousOn b J := by unfold b; apply continuous_mk <;> fun_prop
  obtain ⟨F, hF, hF₀, hF₁, hFp⟩ := join_curves ha hf.1 (by apply Complex.ext <;> simp [a, hfim])
  obtain ⟨G, hG, hG₀, hG₁, hGp⟩ := join_curves hg.1 hb (by apply Complex.ext <;> simp [b])
  have hhor : ∀ t ∈ J, 0 ≤ (F t).im ∧ (F t).im ≤ D.L := by
    intro t ht
    rcases hFp t ht with ⟨s, _, h⟩ | ⟨s, hs, h⟩
    · rw [h]; exact ⟨le_rfl, hL.le⟩
    · rw [h]; exact (hfr s hs).2
  have hver : ∀ t ∈ J, -2 * D.L ≤ (G t).re ∧ (G t).re ≤ D.L := by
    intro t ht
    rcases hGp t ht with ⟨s, hs, h⟩ | ⟨s, _, h⟩
    · rw [h]; exact ⟨(hgr s hs).1, (hgr s hs).2.1⟩
    · rw [h]; exact ⟨(hgr 1 h1).1, (hgr 1 h1).2.1⟩
  obtain ⟨t, ht, u, hu, eq⟩ := continuous_crossings_intersect hF hG hhor
    (by simp [hF₀, a]) (by rwa [hF₁]) hver (by rw [hG₀, hgim]) (by simp [hG₁, b])
  rcases hGp u hu with ⟨s, hs, h⟩ | ⟨s, hs, h⟩
  · rw [h] at eq
    rcases hFp t ht with ⟨q, hq, h'⟩ | ⟨q, hq, h'⟩
    · have heq := h'.symm.trans eq
      have hs0 : s = 0 := by
        by_contra hs0
        have hp := (hgr s hs).2.2 (lt_of_le_of_ne hs.1 (Ne.symm hs0))
        rw [← heq] at hp
        exact lt_irrefl (0 : ℝ) hp
      subst s
      unfold foot
      rw [← hg₀, ← hf₀, ← heq]
      change (1 - q) * (-2 * D.L) + q * (f 0).re ≤ _
      nlinarith [hq.2, (hfr 0 h0).1]
    · exact False.elim (Set.disjoint_left.mp (track_disjoint D hab) (hf.2 q hq)
        ((h'.symm.trans eq).symm ▸ hg.2 s hs))
  · rw [h] at eq
    rcases hFp t ht with ⟨q, _, h'⟩ | ⟨q, hq, h'⟩
    · have him := congrArg Complex.im (h'.symm.trans eq)
      change 0 = (1 - s) * (g 1).im + s * D.L at him
      have hpos := (hgr 1 h1).2.2 zero_lt_one
      rcases eq_or_lt_of_le hs.1 with hs' | hs'
      · rw [← hs'] at him
        linarith
      · linarith [mul_nonneg (sub_nonneg.mpr hs.2) hpos.le, mul_pos hs' hL]
    · have hre := congrArg Complex.re (h'.symm.trans eq)
      change (f q).re = (g 1).re at hre
      linarith [(hfr q hq).1]

/-- Pick the minimum among all eligible oriented bottom edges. -/
def minFoot (D : Window T) (A : Set T.V) : Option (T.V × T.V) :=
  select (D.sites ×ˢ D.sites) (ToRight D A) (foot D)

def footEvent (D : Window T) (c : Bool) (U : Set ℝ) : Set (T.V → Bool) :=
  selectedIn (T := T) (fun ω => minFoot D (ink D ω c)) (foot D ⁻¹' U)

theorem measurable_footEvent (D : Window T) (c : Bool) (U : Set ℝ) :
    MeasurableSet (footEvent D c U) :=
  measurable_selection D (fun A _ => minFoot D A) c (foot D ⁻¹' U)

theorem disjoint_footEvent (D : Window T) (c : Bool) {ι : Type} {U : ι → Set ℝ}
    (h : Pairwise fun i j => Disjoint (U i) (U j)) :
    Pairwise fun i j => Disjoint (footEvent D c (U i)) (footEvent D c (U j)) :=
  selectedIn_disjoint (T := T) _ (fun _ _ hne => (h hne).preimage (foot D))

/-- The two local paths needed from the separated arms and the bottom corridors.
Only the outer two inequalities of the narrower landing intervals are used. -/
def twoPaths (D : Window T) (c : Bool) (x r : ℝ) : Set (T.V → Bool) :=
  {ω | (∃ e, ToRight D (ink D ω c) e ∧ foot D e ≤ x + 2 * r) ∧
       (∃ e, ToLeft D (ink D ω (!c)) e ∧ x - 2 * r ≤ foot D e)}

theorem twoPaths_subset (D : Window T) (c : Bool) (x r : ℝ) :
    twoPaths D c x r ⊆ footEvent D c (Set.Icc (x - 2 * r) (x + 2 * r)) := by
  rintro ω ⟨⟨e, he, hx⟩, e', he', hx'⟩
  have hm : e ∈ D.sites ×ˢ D.sites := Finset.mem_product.mpr ⟨he.1.1.1, he.1.2.1.1⟩
  obtain ⟨v, hv, _, hv', hmin⟩ := select_spec hm he (foot D)
  exact ⟨v, ⟨hx'.trans (foot_order (ink_disjoint D ω c) hv' he'), (hmin e hm he).trans hx⟩, hv⟩

/-! ## The three-arm event -/

/-- A horizontal crossing in a strip of height 2L. -/
def Across (D : Window T) (A : Set T.V) (γ : ℝ → ℂ) : Prop :=
  Trace D A γ ∧ (γ 0).re ≤ -D.L ∧ D.L ≤ (γ 1).re ∧
    ∀ t ∈ J, -D.L ≤ (γ t).im ∧ (γ t).im ≤ D.L

/-- A point reachable from the top, with the trace directed towards the top. -/
def FromTop (D : Window T) (B : Set T.V) (w : ℂ) : Prop :=
  -D.L ≤ w.im ∧ ∃ g, Trace D B g ∧ g 0 = w ∧ D.L ≤ (g 1).im ∧
    ∀ t ∈ J, -D.L ≤ (g t).re ∧ (g t).re ≤ D.L

theorem Across.mono {γ : ℝ → ℂ} (h : Across D A γ) (h' : A ⊆ B) : Across D B γ :=
  ⟨⟨h.1.1, fun t ht => track_mono D h' (h.1.2 t ht)⟩, h.2⟩

/-- Join the two exterior arms by the inner crossing. The two contacts can occur
in either order along the bridge. The vertex restriction A is retained, in
particular when A imposes the outside-height condition of the three-arm cell. -/
theorem Across.of_bridge {f g b : ℝ → ℂ} (hf : Trace D A f) (hg : Trace D A g)
    (hb : Trace D A b) (hleft : (f 0).re ≤ -D.L) (hright : D.L ≤ (g 1).re)
    (h₁ : ∃ s ∈ J, ∃ u ∈ J, f s = b u) (h₂ : ∃ t ∈ J, ∃ v ∈ J, g t = b v)
    (hstrip : ∀ s ∈ J, ∀ z ∈ ({f s, b s, g s} : Set ℂ), -D.L ≤ z.im ∧ z.im ≤ D.L) :
    ∃ q, Across D A q := by
  obtain ⟨s, hs, u, hu, he⟩ := h₁
  obtain ⟨t, ht, v, hv, he'⟩ := h₂
  obtain ⟨m, hm, hm₀, hm₁, hmo⟩ := hb.between hu hv
  obtain ⟨p, hp, hp₀, hp₁, hpo⟩ :=
    hf.splice hm hs (show (0 : ℝ) ∈ J from ⟨le_rfl, zero_le_one⟩) (he.trans hm₀.symm)
  obtain ⟨q, hq, hq₀, hq₁, hqo⟩ :=
    hp.splice hg (show (1 : ℝ) ∈ J from ⟨zero_le_one, le_rfl⟩) ht
      (hp₁.trans (hm₁.trans he'.symm))
  refine ⟨q, hq, by rwa [hq₀, hp₀], by rwa [hq₁], ?_⟩
  intro a ha
  rcases hqo a ha with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
  · rw [e]
    rcases hpo z hz with ⟨d, hd, e'⟩ | ⟨d, hd, e'⟩
    · rw [e']; exact hstrip d hd _ (by simp)
    · obtain ⟨w, hw, hw'⟩ := hmo d hd
      rw [e', hw']; exact hstrip w hw _ (by simp)
  · rw [e]; exact hstrip z hz _ (by simp)

/-- Every horizontal crossing intersects the downward ray from a top-connected
point in the other color. Only primal planarity and strip crossing are used. -/
theorem Across.hits_ray {γ : ℝ → ℂ} {w : ℂ}
    (h : Across D A γ) (hw : FromTop D B w) (hab : Disjoint A B) :
    ∃ t ∈ J, (γ t).re = w.re ∧ (γ t).im ≤ w.im := by
  obtain ⟨hbot, g, hg, hg₀, hg₁, hgr⟩ := hw
  let f : ℝ → ℂ := fun s => ⟨w.re, (1 - s) * (-D.L) + s * w.im⟩
  have hf : ContinuousOn f J := by unfold f; apply continuous_mk <;> fun_prop
  obtain ⟨G, hG, hG₀, hG₁, hGp⟩ := join_curves hf hg.1 (by rw [hg₀]; apply Complex.ext <;> simp [f])
  have hstrip : ∀ u ∈ J, -D.L ≤ (G u).re ∧ (G u).re ≤ D.L := by
    intro u hu
    rcases hGp u hu with ⟨s, _, h'⟩ | ⟨s, hs, h'⟩
    · rw [h']
      have hr := hgr 0 ⟨le_rfl, zero_le_one⟩
      rw [hg₀] at hr
      exact hr
    · rw [h']; exact hgr s hs
  obtain ⟨t, ht, u, hu, e⟩ := continuous_crossings_intersect h.1.1 hG h.2.2.2
    h.2.1 h.2.2.1 hstrip (by simp [hG₀, f]) (by rwa [hG₁])
  rcases hGp u hu with ⟨s, hs, h'⟩ | ⟨s, hs, h'⟩
  · refine ⟨t, ht, ?_⟩
    rw [e, h']
    exact ⟨rfl, show (1 - s) * (-D.L) + s * w.im ≤ w.im by nlinarith [hs.2]⟩
  · have hi := h.1.2 t ht
    rw [e, h'] at hi
    exact False.elim (Set.disjoint_left.mp (track_disjoint D hab) hi (hg.2 s hs))

/-- A lower endpoint of an edge at the specified point. At a vertex hit
we take the vertex itself, regardless of the other incident edges. -/
def LowerAt (D : Window T) (A : Set T.V) (z : ℂ) (v : T.V) : Prop :=
  v ∈ A ∧ (D.atSite v).im ≤ z.im ∧ ∃ u ∈ A, T.G.Adj v u ∧
    z ≠ D.atSite u ∧ z ∈ closedSeg (D.atSite v) (D.atSite u)

theorem exists_lowerAt {z : ℂ} (hz : z ∈ track D A) : ∃ v, LowerAt D A z v := by
  obtain ⟨u, hu, v, hv, hadj, hseg⟩ := hz
  by_cases heq : z = D.atSite v
  · subst z
    exact ⟨v, hv, le_rfl, u, hu, hadj.symm,
      fun h => hadj.ne (T.pos_injective (D.view_injective h.symm)), 0, le_rfl, zero_le_one,
      by simp⟩
  by_cases h : (D.atSite u).im ≤ z.im
  · exact ⟨u, hu, h, v, hv, hadj, heq, hseg⟩
  · obtain ⟨s, hs, hs', he⟩ := hseg
    refine ⟨v, hv, ?_, u, hu, hadj.symm, ?_, 1 - s, by linarith, by linarith, ?_⟩
    · have him := congrArg Complex.im he
      simp only [Complex.add_im, Complex.im_ofReal_mul] at him
      by_contra! h'
      nlinarith [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr (le_of_not_ge h)),
        mul_nonneg hs (sub_nonneg.mpr h'.le), lt_of_not_ge h]
    · exact fun e => h (le_of_eq (congrArg Complex.im e.symm))
    · rw [he]; push_cast; ring

theorem LowerAt.mono {z : ℂ} {v : T.V} (h : LowerAt D A z v) (hs : A ⊆ B) :
    LowerAt D B z v := by
  obtain ⟨hv, hle, u, hu, ha, he⟩ := h
  exact ⟨hs hv, hle, u, hs hu, ha, he⟩

theorem LowerAt.near {z : ℂ} {v : T.V} (h : LowerAt D A z v) :
    |(D.atSite v).re - z.re| ≤ T.dMax := by
  obtain ⟨_, _, u, _, hadj, _, s, hs, hs', he⟩ := h
  have hdist : ‖D.atSite v - D.atSite u‖ ≤ T.dMax := by
    unfold Window.atSite
    rw [D.view_dist]
    exact T.edge_dist_le_dMax hadj
  have heq : D.atSite v - z = (s : ℂ) * (D.atSite v - D.atSite u) := by
    rw [he]; push_cast; ring
  refine (Complex.abs_re_le_norm (D.atSite v - z)).trans ?_
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs').trans hdist

/-- Candidate edges along all horizontal crossings, on the ray below w. -/
def Below (D : Window T) (A : Set T.V) (w : ℂ) (v : T.V) : Prop :=
  ∃ γ, Across D A γ ∧ ∃ t ∈ J, (γ t).re = w.re ∧ (γ t).im ≤ w.im ∧ LowerAt D A (γ t) v

theorem Below.bounds {w : ℂ} {v : T.V} (h : Below D A w v) :
    (D.atSite v).im ≤ w.im ∧ |(D.atSite v).re - w.re| ≤ T.dMax := by
  obtain ⟨γ, _, t, _, h₁, h₂, h₃⟩ := h
  exact ⟨h₃.2.1.trans h₂, h₁ ▸ h₃.near⟩

/-- Project one specified crossing onto the column. We retain membership in its
restricted vertex set even though selection compares against all crossings. -/
theorem Across.below {A' : Set T.V} {γ : ℝ → ℂ} {w : ℂ} (h : Across D A' γ)
    (hs : A' ⊆ A) (hw : FromTop D B w) (hab : Disjoint A B) :
    ∃ v ∈ A', Below D A w v := by
  have h' := h.mono hs
  obtain ⟨t, ht, hre, him⟩ := h'.hits_ray hw hab
  obtain ⟨v, hv⟩ := exists_lowerAt (h.1.2 t ht)
  exact ⟨v, hv.1, γ, h', t, ht, hre, him, hv.mono hs⟩

/-- Maximize within a column and then minimize over columns. Both extrema only
range over vertices of a fixed finite set. The witnessing points may be arbitrary. -/
def HighestBelow (D : Window T) (A B : Set T.V) (v : T.V) : Prop :=
  ∃ w, FromTop D B w ∧ Below D A w v ∧
    ∀ u ∈ D.sites, Below D A w u → (D.atSite u).im ≤ (D.atSite v).im

def minHeight (D : Window T) (A B : Set T.V) : Option T.V :=
  select D.sites (HighestBelow D A B) (fun v => (D.atSite v).im)

def heightEvent (D : Window T) (c : Bool) (U : Set ℂ) : Set (T.V → Bool) :=
  selectedIn (T := T) (fun ω => minHeight D (ink D ω c) (ink D ω (!c))) (D.atSite ⁻¹' U)

theorem measurable_heightEvent (D : Window T) (c : Bool) (U : Set ℂ) :
    MeasurableSet (heightEvent D c U) :=
  measurable_selection D (minHeight D) c (D.atSite ⁻¹' U)

theorem disjoint_heightEvent (D : Window T) (c : Bool) {ι : Type} {U : ι → Set ℂ}
    (h : Pairwise fun i j => Disjoint (U i) (U j)) :
    Pairwise fun i j => Disjoint (heightEvent D c (U i)) (heightEvent D c (U j)) :=
  selectedIn_disjoint (T := T) _ (fun _ _ hne => (h hne).preimage D.atSite)

theorem minHeight_le {γ : ℝ → ℂ} {w : ℂ} (h : Across D A γ) (hw : FromTop D B w)
    (hab : Disjoint A B) (hs : ∀ v ∈ A, v ∈ D.sites) :
    ∃ v, minHeight D A B = some v ∧ HighestBelow D A B v ∧ (D.atSite v).im ≤ w.im := by
  classical
  obtain ⟨u, hu, hu'⟩ := h.below (Set.Subset.refl _) hw hab
  let S := D.sites.filter (Below D A w)
  have hn : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hs u hu, hu'⟩⟩
  obtain ⟨a, ha, hamax⟩ := S.exists_max_image (fun v => (D.atSite v).im) hn
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_filter.mp ha
  have hh : HighestBelow D A B a :=
    ⟨w, hw, ha₂, fun v hv hv' => hamax v (Finset.mem_filter.mpr ⟨hv, hv'⟩)⟩
  obtain ⟨v, hv, _, hv', hmin⟩ := select_spec ha₁ hh (fun v => (D.atSite v).im)
  exact ⟨v, hv, hv', (hmin a ha₁ hh).trans ha₂.bounds.1⟩

/-- Moving vertically towards the center and then sideways by at most d
increases distance by at most d. -/
theorem closer {u v x : ℂ} {d : ℝ} (h₁ : u.im ≤ v.im) (h₂ : v.im ≤ x.im)
    (h₃ : |v.re - u.re| ≤ d) : ‖v - x‖ ≤ ‖u - x‖ + d := by
  let q : ℂ := ⟨u.re, v.im⟩
  have hq : ‖q - x‖ ≤ ‖u - x‖ := by
    have hs : ‖q - x‖ ^ 2 ≤ ‖u - x‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, q]
      nlinarith
    nlinarith [norm_nonneg (u - x)]
  have hd : ‖q - v‖ ≤ d := by
    have he : q - v = ((u.re - v.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [q]
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact h₃
  have ht := dist_triangle v q x
  simp only [dist_eq_norm] at ht
  linarith [norm_sub_rev v q]

/-- The horizontal crossing stays high outside the local disk. The opposite path
reaches below the center. No information on any extremum occurs in these data. -/
def threePaths (D : Window T) (c : Bool) (x : ℂ) (r : ℝ) : Set (T.V → Bool) :=
  {ω | (∃ γ, Across D {v | v ∈ ink D ω c ∧
      (D.atSite v ∈ openDisk x (9 * r / 2) ∨ x.im + r ≤ (D.atSite v).im)} γ) ∧
    (∃ w, FromTop D (ink D ω (!c)) w ∧ w.im < x.im)}

/-- The extra half of r in the radius absorbs the horizontal offset of
two edge endpoints. No assumption on the slope of a crossing is necessary. -/
theorem threePaths_subset (D : Window T) (c : Bool) (x : ℂ) (hr : 0 < r)
    (hd : 4 * T.dMax ≤ r) : threePaths D c x r ⊆ heightEvent D c (openDisk x (5 * r)) := by
  rintro ω ⟨⟨γ, hγ⟩, w, hw, hx⟩
  have ha := ink_disjoint D ω c
  obtain ⟨v, hv, ⟨w', hw', hb, hmax⟩, hle⟩ :=
    minHeight_le (hγ.mono (fun _ h => h.1)) hw ha (fun _ h => h.1)
  obtain ⟨u, ⟨hu, hu'⟩, hu''⟩ := hγ.below (fun _ h => h.1) hw' ha
  have h₁ := hmax u hu.1 hu''
  have h₂ : (D.atSite v).im ≤ x.im := hle.trans hx.le
  have h₃ : |(D.atSite v).re - (D.atSite u).re| ≤ 2 * T.dMax := by
    have h₄ := abs_le.mp hb.bounds.2
    have h₅ := abs_le.mp hu''.bounds.2
    exact abs_le.mpr ⟨by linarith [h₄.1, h₅.2], by linarith [h₄.2, h₅.1]⟩
  refine ⟨v, ?_, hv⟩
  change ‖D.atSite v - x‖ < 5 * r
  rcases hu' with hu' | hu'
  · change ‖D.atSite u - x‖ < 9 * r / 2 at hu'
    linarith [closer h₁ h₂ h₃]
  · linarith

/-! ## Packing on the line and in the square -/

/-- A symmetric one-dimensional grid. Open cells may touch at their boundaries.
The two-arm intervals below are closed and strictly narrower than these cells. -/
theorem axis_grid {a b : ℝ} (ha : 0 < a) (hb : 2 * a ≤ b) :
    ∃ m : ℕ, 0 < m ∧ b ≤ 2 * a * m ∧ ∃ x : Fin m → ℝ,
      (∀ i, |x i| + a ≤ b) ∧ ∀ i j, |x i - x j| < 2 * a → i = j := by
  have hb' : 0 < b := by linarith
  let m := ⌊b / a⌋₊
  have hm : (m : ℝ) * a ≤ b := (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
  have hm' : b < ((m : ℝ) + 1) * a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have hn : 0 < m := by
    by_contra! hh
    have hz : m = 0 := by omega
    rw [hz, Nat.cast_zero] at hm'
    linarith
  let x (i : Fin m) := (2 * (i.val : ℝ) + 1 - m) * a
  have step (i j : Fin m) (hij : i < j) : 2 * a ≤ x j - x i := by
    have h : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    dsimp [x]
    linarith [mul_le_mul_of_nonneg_right h ha.le]
  refine ⟨m, hn, by linarith, x, ?_, ?_⟩
  · intro i
    have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
    rw [← le_sub_iff_add_le, abs_le]
    dsimp [x]
    exact ⟨by linarith [show 0 ≤ i.val * a by positivity],
      by linarith [mul_le_mul_of_nonneg_right hi ha.le]⟩
  · intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · linarith [(abs_lt.mp h).1, step i j hij]
    · exact hij
    · linarith [(abs_lt.mp h).2, step j i hij]

theorem interval_grid (hr : 0 < r) (hscale : 40 * r ≤ R) :
    ∃ m : ℕ, 0 < m ∧ R ≤ 20 * r * m ∧ ∃ x : Fin m → ℝ,
      (∀ i, |x i| + 2 * r ≤ R / 4) ∧
      Pairwise fun i j => Disjoint (Set.Icc (x i - 2 * r) (x i + 2 * r))
        (Set.Icc (x j - 2 * r) (x j + 2 * r)) := by
  obtain ⟨m, hm, hsize, x, hx, hsep⟩ :=
    axis_grid (a := 5 * r / 2) (b := R / 4) (by positivity) (by linarith)
  refine ⟨m, hm, by linarith, x, fun i => by linarith [hx i], ?_⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨a,b⟩ ⟨c,d⟩
  exact hij (hsep i j (abs_lt.mpr ⟨by linarith, by linarith⟩))

theorem disk_grid (hr : 0 < r) (hscale : 40 * r ≤ R) :
    ∃ M : ℕ, 0 < M ∧ R ^ 2 ≤ 1600 * r ^ 2 * M ∧ ∃ x : Fin M → ℂ,
      (∀ i, |(x i).re| + 5 * r ≤ R / 4 ∧ |(x i).im| + 5 * r ≤ R / 4) ∧
      Pairwise fun i j => Disjoint (openDisk (x i) (5 * r)) (openDisk (x j) (5 * r)) := by
  obtain ⟨m, hm, hsize, x, hx, hsep⟩ :=
    axis_grid (a := 5 * r) (b := R / 4) (by positivity) (by linarith)
  let E : Fin (m * m) ≃ Fin m × Fin m := finProdFinEquiv.symm
  let y (i) : ℂ := ⟨x (E i).1, x (E i).2⟩
  refine ⟨m * m, by positivity, ?_, y, fun i => ⟨hx _, hx _⟩, ?_⟩
  · have hR : 0 < R := by linarith
    have hle : R ≤ 40 * r * m := by linarith
    calc
      _ ≤ (40 * r * m) ^ 2 := by gcongr
      _ = _ := by push_cast; ring
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    change ‖z - y i‖ < 5 * r at hi
    change ‖z - y j‖ < 5 * r at hj
    have h : ‖y i - y j‖ < 2 * (5 * r) := by
      rw [norm_sub_rev] at hi
      have ht := dist_triangle (y i) z (y j)
      simp only [dist_eq_norm] at ht
      linarith
    exact hij (E.injective (Prod.ext (hsep _ _ ((Complex.abs_re_le_norm _).trans_lt h))
      (hsep _ _ ((Complex.abs_im_le_norm _).trans_lt h))))

/-! ## Packing estimates for an arbitrary target event -/

/-- A single window suffices for all intervals. Each comparison only needs paths
from the two colors, with no minimality condition. -/
theorem two_packing (D : Window T) (p : unitInterval) (c : Bool)
    (hr : 0 < r) (hscale : 40 * r ≤ R) {k α : ℝ} (hk : 0 < k)
    (hlocal : ∀ x : ℝ, |x| + 2 * r ≤ R / 4 →
      k * α ≤ (T.percMeasure p).real (twoPaths D c x r)) :
    α ≤ 20 / k * (r / R) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  obtain ⟨m, hm, hsize, x, hx, hsep⟩ := interval_grid hr hscale
  have hR : 0 < R := by linarith
  have hm' : 0 < (m : ℝ) := by positivity
  refine (arm_upper_of_disjoint_packing T p hm hk
    (fun i => footEvent D c (Set.Icc (x i - 2 * r) (x i + 2 * r)))
    (fun _ => measurable_footEvent D c _) (disjoint_footEvent D c hsep)
    (fun i => (hlocal _ (hx i)).trans (measureReal_mono (twoPaths_subset D c _ _)))).trans ?_
  field_simp
  linarith

/-- The two-dimensional packing with the same common-window requirement. -/
theorem three_packing (D : Window T) (p : unitInterval) (c : Bool)
    (hr : 0 < r) (hd : 4 * T.dMax ≤ r) (hscale : 40 * r ≤ R) {k α : ℝ} (hk : 0 < k)
    (hlocal : ∀ x : ℂ, |x.re| + 5 * r ≤ R / 4 → |x.im| + 5 * r ≤ R / 4 →
      k * α ≤ (T.percMeasure p).real (threePaths D c x r)) :
    α ≤ 1600 / k * (r / R) ^ 2 := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  obtain ⟨m, hm, hsize, x, hx, hsep⟩ := disk_grid hr hscale
  have hR : 0 < R := by linarith
  have hm' : 0 < (m : ℝ) := by positivity
  refine (arm_upper_of_disjoint_packing T p hm hk
    (fun i => heightEvent D c (openDisk (x i) (5 * r)))
    (fun _ => measurable_heightEvent D c _) (disjoint_heightEvent D c hsep)
    (fun i => (hlocal _ (hx i).1 (hx i).2).trans
      (measureReal_mono (threePaths_subset D c _ hr hd)))).trans ?_
  field_simp
  linarith

/-! ## Local RSW rectangles and locally monotone Harris--FKG -/

/-- One Euclidean rectangle, crossed along the first coordinate in its own frame. -/
structure Box where
  center : ℂ
  angle : ℝ
  ratio : ℝ
  side : ℝ

namespace Box

variable (b : Box)

def crossing (T : PeriodicTriangulation) (c : Bool) : Set (T.V → Bool) :=
  {ω | HasColorCrossing T c (rotatedRect b.angle b.center (b.ratio * b.side) b.side)
    (rectLeftSide b.angle b.center (b.ratio * b.side) b.side)
    (rectRightSide b.angle b.center (b.ratio * b.side) b.side) ω}

def Fits (rStar L₀ : ℝ) : Prop :=
  0 < b.ratio ∧ rStar ≤ b.side ∧ b.side ≤ L₀ ∧ rStar ≤ b.ratio * b.side ∧ b.ratio * b.side ≤ L₀

theorem upper (T : PeriodicTriangulation) : IsUpperSet (b.crossing T true) :=
  isUpperSet_horizBlackCross T _ _ _ _

theorem lower (T : PeriodicTriangulation) : IsLowerSet (b.crossing T false) :=
  isLowerSet_horizWhiteCross T _ _ _ _

theorem rsw {p : unitInterval} {rStar L₀ : ℝ} {cRSW : ℝ → ℝ}
    (h : HasUniformEuclideanRSW T p rStar L₀ cRSW) (hb : b.Fits rStar L₀) (c : Bool) :
    cRSW b.ratio ≤ (T.percMeasure p).real (b.crossing T c) := by
  obtain ⟨hρ, h₁, h₂, h₃, h₄⟩ := hb
  have he := h.2.2 _ _ b.angle b.center hρ h₁ h₂ h₃ h₄
  cases c
  · exact he.2.2.1
  · exact he.1

/-- Include internal vertices and the outer endpoints of both side contacts in
S. This accounts for the crossing convention. -/
def Inside (T : PeriodicTriangulation) (S : Finset T.V) : Prop :=
  let a := b.ratio * b.side
  (∀ u v, T.G.Adj u v → T.pos u ∈ rotatedRect b.angle b.center a b.side → u ∈ S) ∧
  (∀ u v, T.G.Adj u v → ∀ z ∈ closedSeg (T.pos u) (T.pos v),
    z ∈ rectLeftSide b.angle b.center a b.side → u ∈ S) ∧
  (∀ u v, T.G.Adj u v → ∀ z ∈ closedSeg (T.pos u) (T.pos v),
    z ∈ rectRightSide b.angle b.center a b.side → v ∈ S)

theorem supported {S : Finset T.V} (h : b.Inside T S) (hω : ω ∈ b.crossing T c) :
    let a := b.ratio * b.side
    ∃ (l : List T.V) (hl : 2 ≤ l.length), IsVertexWalk T.G l ∧
      (∀ u ∈ l, u ∈ S ∧ ω u = c) ∧
      (∀ (i : ℕ) (_ : 0 < i) (hi : i + 1 < l.length),
        T.pos l[i] ∈ rotatedRect b.angle b.center a b.side) ∧
      (∃ z ∈ closedSeg (T.pos (l[0]'(by omega))) (T.pos (l[1]'(by omega))),
        z ∈ rectLeftSide b.angle b.center a b.side) ∧
      (∃ z ∈ closedSeg (T.pos (l[l.length - 2]'(by omega))) (T.pos (l[l.length - 1]'(by omega))),
        z ∈ rectRightSide b.angle b.center a b.side) := by
  obtain ⟨l, hl, hw, hc, hi, hL, hR⟩ := hω
  refine ⟨l, hl, hw, ?_, hi, hL, hR⟩
  intro u hu
  refine ⟨?_, hc u hu⟩
  obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hu
  by_cases h₀ : i = 0
  · subst i
    obtain ⟨z, hz, hz'⟩ := hL
    exact h.2.1 _ _ (hw 0 (by omega)) z hz hz'
  by_cases h₁ : i + 1 < l.length
  · exact h.1 _ _ (hw i h₁) (hi i (by omega) h₁)
  have hi₂ : i = l.length - 1 := by omega
  subst i
  obtain ⟨z, hz, hz'⟩ := hR
  have hstep := hw (l.length - 2) (by omega)
  simp only [show l.length - 2 + 1 = l.length - 1 by omega] at hstep
  exact h.2.2 _ _ hstep z hz hz'

theorem depends {S : Finset T.V} (h : b.Inside T S) (c : Bool) :
    DependsOnFinset (b.crossing T c) S := by
  suffices ht : ∀ (ω ω' : T.V → Bool), (∀ v ∈ S, ω v = ω' v) →
      ω ∈ b.crossing T c → ω' ∈ b.crossing T c from
    fun ω ω' he => ⟨ht ω ω' he, ht ω' ω (fun v hv => (he v hv).symm)⟩
  intro ω ω' he hω
  obtain ⟨l, hl, hw, hc, hi, hL, hR⟩ := b.supported h hω
  exact ⟨l, hl, hw, fun u hu => (he u (hc u hu).1).symm.trans (hc u hu).2, hi, hL, hR⟩

/-- Trim both end edges to their side contacts. The resulting trace lives
on actual colored edges and never overshoots the rectangle. -/
theorem trace {S : Finset T.V} (h : b.Inside T S) (hω : ω ∈ b.crossing T c)
    (hw : 0 ≤ b.ratio * b.side) (ha : ∀ u ∈ S, ω u = c → u ∈ A) :
    let a := b.ratio * b.side
    ∃ γ : ℝ → ℂ, Trace D A (D.view ∘ γ) ∧
      γ 0 ∈ rectLeftSide b.angle b.center a b.side ∧
      γ 1 ∈ rectRightSide b.angle b.center a b.side ∧
      ∀ t ∈ J, γ t ∈ rotatedRect b.angle b.center a b.side := by
  obtain ⟨l, hl, hadj, hc, hi, hL, hR⟩ := b.supported h hω
  have hw' : 0 ≤ b.ratio * b.side / 2 := by linarith
  obtain ⟨γ, hγ, hγ₀, hγ₁, hr, hseg⟩ := crossing_trimmed_curve T
    (S₁ := rectLeftSide b.angle b.center (b.ratio * b.side) b.side)
    (S₂ := rectRightSide b.angle b.center (b.ratio * b.side) b.side)
    (fun _ hz => ⟨by rw [hz.1, abs_neg, abs_of_nonneg hw'], hz.2⟩)
    (fun _ hz => ⟨by rw [hz.1, abs_of_nonneg hw'], hz.2⟩) hl hi hL hR
  refine ⟨γ, ⟨?_, ?_⟩, hγ₀, hγ₁, hr⟩
  · have hv : Continuous D.view := by unfold Window.view; fun_prop
    exact hv.comp_continuousOn hγ
  · intro t ht
    obtain ⟨i, hi', h⟩ := hseg t ht
    have hmem : ∀ u ∈ l, u ∈ A := fun u hu => ha u (hc u hu).1 (hc u hu).2
    exact ⟨_, hmem _ (List.getElem_mem _), _, hmem _ (List.getElem_mem _), hadj i hi',
      D.map_segment h⟩

end Box

/-- Several crossings of one color may overlap. Each box has its own aspect ratio. -/
def corridor (T : PeriodicTriangulation) (c : Bool) : List Box → Set (T.V → Bool)
  | [] => Set.univ
  | b :: l => b.crossing T c ∩ corridor T c l

def cost (cRSW : ℝ → ℝ) : List Box → ℝ
  | [] => 1
  | b :: l => cRSW b.ratio * cost cRSW l

theorem corridor_upper (T : PeriodicTriangulation) (l : List Box) :
    IsUpperSet (corridor T true l) := by
  induction l with
  | nil => exact fun _ _ _ _ => Set.mem_univ _
  | cons b l ih => exact fun _ _ h hw => ⟨b.upper T h hw.1, ih h hw.2⟩

theorem corridor_lower (T : PeriodicTriangulation) (l : List Box) :
    IsLowerSet (corridor T false l) := by
  induction l with
  | nil => exact fun _ _ _ _ => Set.mem_univ _
  | cons b l ih => exact fun _ _ h hw => ⟨b.lower T h hw.1, ih h hw.2⟩

theorem corridor_depends {l : List Box} {S : Finset T.V} (c : Bool)
    (h : ∀ b ∈ l, b.Inside T S) : DependsOnFinset (corridor T c l) S := by
  induction l with
  | nil => exact fun _ _ _ => Iff.rfl
  | cons b l ih =>
    exact fun ω ω' he => and_congr (b.depends (h b (by simp)) c ω ω' he)
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) ω ω' he)

variable {p : unitInterval} {rStar L₀ : ℝ} {cRSW : ℝ → ℝ}

theorem corridor_rsw (hrsw : HasUniformEuclideanRSW T p rStar L₀ cRSW)
    {l : List Box} {S : Finset T.V} (c : Bool)
    (h : ∀ b ∈ l, b.Fits rStar L₀ ∧ b.Inside T S) :
    0 < cost cRSW l ∧ cost cRSW l ≤ (T.percMeasure p).real (corridor T c l) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  induction l with
  | nil => simp [cost, corridor]
  | cons b l ih =>
    obtain ⟨hf, hs⟩ := h b (by simp)
    have hl : ∀ a ∈ l, a.Fits rStar L₀ ∧ a.Inside T S :=
      fun a ha => h a (List.mem_cons_of_mem _ ha)
    obtain ⟨hpos, hprob⟩ := ih hl
    have hρ := (hrsw.2.1 _ hf.1).1
    refine ⟨mul_pos hρ hpos, ?_⟩
    have hdep := corridor_depends c (fun a ha => (hl a ha).2)
    refine (mul_le_mul (b.rsw hrsw hf c) hprob hpos.le measureReal_nonneg).trans ?_
    cases c
    · exact harris_fkg_lower T p (b.lower T) (corridor_lower T l) (b.depends hs false) hdep
    · exact harris_fkg_upper T p (b.upper T) (corridor_upper T l) (b.depends hs true) hdep

/-- A separated outer configuration for each color is specified by families of
vertex sets. A witness can be the union of several arms and their landing fences.
The common region is labelled `none`, the two private regions `some c`. -/
structure Layout (T : PeriodicTriangulation) where
  active : Finset T.V
  zone : T.V → Option Bool
  witnesses : Bool → Set (Finset T.V)
  boxes : Bool → List Box

namespace Layout

variable (L : Layout T)

def sites (z : Option Bool) : Finset T.V := L.active.filter fun v => L.zone v = z

theorem separate {z w : Option Bool} (h : z ≠ w) : Disjoint (L.sites z) (L.sites w) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  exact h ((Finset.mem_filter.mp hv).2.symm.trans (Finset.mem_filter.mp hw).2)

def outer (c : Bool) : Set (T.V → Bool) :=
  {ω | ∃ A ∈ L.witnesses c, ∀ v ∈ A, ω v = c}

theorem outer_upper : IsUpperSet (L.outer true) := by
  rintro ω ω' he ⟨A,hA,h⟩
  exact ⟨A,hA,fun v hv => Bool.eq_true_of_true_le ((h v hv) ▸ he v : true ≤ ω' v)⟩

theorem outer_lower : IsLowerSet (L.outer false) := by
  rintro ω ω' he ⟨A,hA,h⟩
  refine ⟨A,hA,fun v hv => ?_⟩
  have hle := he v
  rw [h v hv] at hle
  cases e : ω' v with
  | false => rfl
  | true => rw [e] at hle; cases Bool.le_iff_imp.mp hle rfl

theorem outer_depends {S : Finset T.V} (c : Bool) (h : ∀ A ∈ L.witnesses c, A ⊆ S) :
    DependsOnFinset (L.outer c) S := by
  intro ω ω' he
  exact ⟨fun ⟨A,hA,h'⟩ => ⟨A,hA,fun v hv => (he v (h A hA hv)).symm.trans (h' v hv)⟩,
    fun ⟨A,hA,h'⟩ => ⟨A,hA,fun v hv => (he v (h A hA hv)).trans (h' v hv)⟩⟩

/-- Remaining data at a cell. The sole probabilistic input `landing` concerns
the separated exterior arms only. The cost inequality is arithmetic in the RSW
profile. The joining implication must produce the two actual traces. -/
structure Works (p : unitInterval) (rStar L₀ : ℝ) (cRSW : ℝ → ℝ) (η δ : ℝ)
    (source paths : Set (T.V → Bool)) : Prop where
  support : ∀ c, ∀ A ∈ L.witnesses c, A ⊆ L.sites none ∪ L.sites (some c)
  rectangles : ∀ c, ∀ b ∈ L.boxes c, b.Fits rStar L₀ ∧ b.Inside T (L.sites (some c))
  price : δ ≤ cost cRSW (L.boxes true) * cost cRSW (L.boxes false)
  landing : η * (T.percMeasure p).real source ≤ (T.percMeasure p).real (L.outer true ∩ L.outer false)
  join : L.outer true ∩ L.outer false ∩ (corridor T true (L.boxes true) ∩
    corridor T false (L.boxes false)) ⊆ paths

variable {L} {source paths : Set (T.V → Bool)} {η δ : ℝ}

theorem Works.prob (h : L.Works p rStar L₀ cRSW η δ source paths)
    (hrsw : HasUniformEuclideanRSW T p rStar L₀ cRSW) (hδ : 0 < δ) :
    η * δ * (T.percMeasure p).real source ≤ (T.percMeasure p).real paths := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  have hb := corridor_rsw hrsw true (h.rectangles true)
  have hw := corridor_rsw hrsw false (h.rectangles false)
  have hcost := h.price.trans (mul_le_mul hb.2 hw.2 hw.1.le measureReal_nonneg)
  rw [mul_right_comm]
  refine (mul_le_mul h.landing hcost hδ.le measureReal_nonneg).trans ?_
  refine le_trans ?_ (measureReal_mono h.join)
  exact locally_monotone_fkg T p (L.separate (by decide : none ≠ some true))
    (L.separate (by decide : none ≠ some false)) (L.separate (by decide : some true ≠ some false))
    L.outer_upper L.outer_lower (corridor_upper T _) (corridor_lower T _)
    (L.outer_depends true (h.support true)) (L.outer_depends false (h.support false))
    (corridor_depends true (fun b hb => (h.rectangles true b hb).2))
    (corridor_depends false (fun b hb => (h.rectangles false b hb).2))

end Layout

/-! ## Translation to the local half-planes -/

def boundaryPoint (φ t : ℝ) : ℂ := Complex.exp (φ * Complex.I) * (t : ℂ)

def latticeVector (T : PeriodicTriangulation) (a : ℤ × ℤ) : ℂ :=
  a.1 * T.v₁ + a.2 * T.v₂

theorem shift_relative (T : PeriodicTriangulation) (a : ℤ × ℤ) (v : T.V) (x : ℂ) :
    T.pos (T.shiftV a v) - (x + latticeVector T a) = T.pos v - x := by
  rw [T.shiftV_pos]
  unfold latticeVector
  ring

theorem undo_rotation (φ : ℝ) (z : ℂ) :
    Complex.exp (-(φ * Complex.I)) * (Complex.exp (φ * Complex.I) * z) = z := by
  rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- The half-plane whose boundary passes through z, with exactly the outer
ordering about z. The original event is recovered on the original boundary. -/
def localArms (T : PeriodicTriangulation) (φ : ℝ) {j : ℕ} (word : Fin j → Bool)
    (z : ℂ) (r R : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ arms : Fin j → List T.V,
    (∀ i, IsArmIn T {u | u - z ∈ rotHalfPlane φ} (word i) z r R ω (arms i)) ∧
    (∀ i k, i ≠ k → ∀ v ∈ arms i, v ∉ arms k) ∧
    (∀ i k : Fin j, i.val < k.val →
      ∀ u ∈ (arms i).getLast?, ∀ v ∈ (arms k).getLast?,
        posAngle (Complex.exp (-(φ * Complex.I)) * (T.pos u - z)) <
        posAngle (Complex.exp (-(φ * Complex.I)) * (T.pos v - z)))}

variable {j : ℕ} {word : Fin j → Bool} {φ t : ℝ} {z : ℂ}

theorem localArms_boundary (T : PeriodicTriangulation) (φ t : ℝ) (word : Fin j → Bool)
    (r R : ℝ) : localArms T φ word (boundaryPoint φ t) r R =
      halfPlaneArmEvent T φ word (boundaryPoint φ t) r R := by
  have h : {u | u - boundaryPoint φ t ∈ rotHalfPlane φ} = rotHalfPlane φ := by
    ext u
    simp only [rotHalfPlane, Set.mem_ofPred_eq, boundaryPoint, mul_sub, undo_rotation,
      Complex.sub_im, Complex.ofReal_im, sub_zero]
  unfold localArms halfPlaneArmEvent
  rw [h]

theorem shift_local_arm (a : ℤ × ℤ) {l : List T.V}
    (h : IsArmIn T {u | u - z ∈ rotHalfPlane φ} c z r R (shiftConfig T a ω) l) :
    IsArmIn T {u | u - (z + latticeVector T a) ∈ rotHalfPlane φ} c
      (z + latticeVector T a) r R ω (l.map (T.shiftV a)) := by
  obtain ⟨hl, hn, hw, hc, hi, ⟨u, hu, hu'⟩, v, hv, hv'⟩ := h
  refine ⟨by simpa using hl, hn.map (T.shiftV_bijective a).injective, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h
    simp only [List.length_map] at h
    simp only [List.getElem_map]
    exact (T.shiftV_adj a _ _).mpr (hw i h)
  · intro w h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    exact ⟨(hc q hq).1, by simp only [Set.mem_ofPred_eq, shift_relative]; exact (hc q hq).2⟩
  · intro i hi₀ hi'
    simp only [List.length_map] at hi'
    simp only [List.getElem_map, shift_relative]
    exact hi i hi₀ hi'
  · refine ⟨T.shiftV a u, ?_, by rwa [shift_relative]⟩
    simp only [List.getElem_map, T.shiftV_adj]
    exact hu.imp (congrArg (T.shiftV a)) id
  · refine ⟨T.shiftV a v, ?_, by rwa [shift_relative]⟩
    simp only [List.length_map, List.getElem_map, T.shiftV_adj]
    exact hv.imp (congrArg (T.shiftV a)) id

private theorem last_map {l : List T.V} {v : T.V} {a : ℤ × ℤ}
    (h : v ∈ (l.map (T.shiftV a)).getLast?) :
    ∃ u ∈ l.getLast?, T.shiftV a u = v := by
  rw [List.getLast?_map] at h
  cases he : l.getLast? with
  | none => simp [he] at h
  | some u =>
    refine ⟨u, rfl, ?_⟩
    simpa [he] using h

theorem localArms_translate (a : ℤ × ℤ) :
    shiftConfig T a ⁻¹' localArms T φ word z r R ⊆
      localArms T φ word (z + latticeVector T a) r R := by
  rintro ω ⟨arms, h, hd, ho⟩
  refine ⟨fun i => (arms i).map (T.shiftV a), fun i => shift_local_arm a (h i), ?_, ?_⟩
  · intro i k hik v hv hv'
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    obtain ⟨w, hw, he⟩ := List.mem_map.mp hv'
    obtain rfl := (T.shiftV_bijective a).injective he
    exact hd i k hik _ hu hw
  · intro i k hik v hv w hw
    obtain ⟨u, hu, rfl⟩ := last_map hv
    obtain ⟨q, hq, rfl⟩ := last_map hw
    rw [shift_relative, shift_relative]
    exact ho i k hik _ hu _ hq

theorem preimage_localArms (a : ℤ × ℤ) :
    shiftConfig T a ⁻¹' localArms T φ word z r R =
      localArms T φ word (z + latticeVector T a) r R := by
  apply Set.Subset.antisymm (localArms_translate a)
  intro ω h
  have hω : shiftConfig T (-a) (shiftConfig T a ω) = ω := by
    funext v
    simp only [shiftConfig, T.shiftV_add_neg_cancel]
  have hz : z + latticeVector T a + latticeVector T (-a) = z := by
    simp [latticeVector]
    ring
  have h' : shiftConfig T a ω ∈ shiftConfig T (-a) ⁻¹'
      localArms T φ word (z + latticeVector T a) r R := by
    rw [Set.mem_preimage, hω]
    exact h
  have hh := localArms_translate (-a) h'
  rw [hz] at hh
  exact hh

theorem localArms_enlarge_inner {s : ℝ} (hrs : r ≤ s) :
    localArms T φ word z r R ⊆ localArms T φ word z s R := by
  rintro ω ⟨arms, h, hd, ho⟩
  obtain ⟨arms', ha, hd', _, he⟩ := trim_inner_disjoint_arms h hd hrs
  refine ⟨arms', ha, hd', ?_⟩
  intro i k hik
  rw [he i, he k]
  exact ho i k hik

/-- The original ordered arms may be translated without any symmetry of the lattice
other than its period action. Enlarging the inner radius keeps their outer order. -/
theorem shifted_probability (T : PeriodicTriangulation) (p : unitInterval) (φ t : ℝ)
    (word : Fin j → Bool) (a : ℤ × ℤ) (hr : 0 < r) (hw : r + T.dMax ≤ R) :
    (T.percMeasure p).real (halfPlaneArmEvent T φ word (boundaryPoint φ t) r R) ≤
      (T.percMeasure p).real
        (localArms T φ word (boundaryPoint φ t + latticeVector T a) (3 * r) R) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  rw [← percMeasure_shift_eq T p a (ArmLanding.depends_halfPlane hw),
    ← localArms_boundary]
  exact measureReal_mono ((localArms_translate a).trans (localArms_enlarge_inner (by linarith)))

/-- A way to supply the exterior landing comparison from the separated-arm
clause of Proposition 2.16(5). The geometric input in this version takes every
translated separated witness into the required exterior events. -/
theorem Layout.landing_of_separated (L : Layout T) (p : unitInterval) (φ t : ℝ)
    (word : Fin j → Bool) (a : ℤ × ℤ) (arcsIn arcsOut : Fin j → AngleArc)
    (hw : r + T.dMax ≤ R) {η : ℝ}
    (hsep : η * (T.percMeasure p).real (halfPlaneArmEvent T φ word (boundaryPoint φ t) r R) ≤
      (T.percMeasure p).real
        (halfPlaneArmEventSeparated T φ word arcsIn arcsOut (boundaryPoint φ t) r R))
    (hlink : shiftConfig T a ⁻¹'
      halfPlaneArmEventSeparated T φ word arcsIn arcsOut (boundaryPoint φ t) r R ⊆
        L.outer true ∩ L.outer false) :
    η * (T.percMeasure p).real
      (localArms T φ word (boundaryPoint φ t + latticeVector T a) r R) ≤
        (T.percMeasure p).real (L.outer true ∩ L.outer false) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  have hdep : DependsOnFinset
      (halfPlaneArmEventSeparated T φ word arcsIn arcsOut (boundaryPoint φ t) r R)
      (T.annulusVertsFinset (boundaryPoint φ t) (r - T.dMax) (R + T.dMax)) := by
    intro ω ω' he
    simp only [halfPlaneArmEventSeparated, Set.mem_ofPred_eq, ArmLanding.arm_congr hw he]
  rw [← preimage_localArms, localArms_boundary,
    percMeasure_shift_eq T p a (ArmLanding.depends_halfPlane hw)]
  refine hsep.trans ?_
  rw [← percMeasure_shift_eq T p a hdep]
  exact measureReal_mono hlink

/-- In the local coordinates a lattice shift can hit a small one-sided target,
for all rotations. -/
theorem choose_shift (D : Window T) (z₀ : ℂ) (x y : ℝ) :
    ∃ a : ℤ × ℤ, let q := D.view (z₀ + latticeVector T a)
      |q.re - x| ≤ T.dLambda ∧ y + T.dLambda ≤ q.im ∧ q.im ≤ y + 3 * T.dLambda := by
  let w : ℂ := ⟨x, y + 2 * T.dLambda⟩
  let b := Complex.exp (D.angle * Complex.I) * w
  obtain ⟨a, ha⟩ := exists_lattice_approx T (D.origin + b - z₀)
  let q := D.view (z₀ + latticeVector T a)
  have he : D.view (D.origin + b) = w := by
    rw [Window.view, add_sub_cancel_left]
    exact undo_rotation _ _
  have hd : ‖q - w‖ ≤ T.dLambda := by
    change ‖D.view (z₀ + latticeVector T a) - w‖ ≤ T.dLambda
    rw [← he, D.view_dist,
      show z₀ + latticeVector T a - (D.origin + b) =
        latticeVector T a - (D.origin + b - z₀) by ring]
    exact ha
  have hre := (Complex.abs_re_le_norm _).trans hd
  have him := abs_le.mp ((Complex.abs_im_le_norm _).trans hd)
  change -T.dLambda ≤ q.im - (y + 2 * T.dLambda) ∧
    q.im - (y + 2 * T.dLambda) ≤ T.dLambda at him
  exact ⟨a, hre, by linarith [him.1], by linarith [him.2]⟩

/-! ## Uniform bounds for the half-plane words -/

/-- Relative to a cell at x, a translated source just above height s. -/
def Near (D : Window T) (x s : ℝ) (z : ℂ) : Prop :=
  |(D.view z).re - x| ≤ T.dLambda ∧ s + T.dLambda ≤ (D.view z).im ∧
    (D.view z).im ≤ s + 3 * T.dLambda

/-- A vertical offset s leaves the full translated half-plane above the target
level. Bound the displacement relative to the unshifted cell center. -/
theorem Near.geometry {x : ℂ} {s : ℝ} (hs : 0 ≤ s) (h : Near D x.re (x.im + s) z) (r : ℝ) :
    (∀ u : ℂ, u - z ∈ rotHalfPlane D.angle → x.im + s < (D.view u).im) ∧
    (∀ u ∈ openDisk z (3 * r), ‖D.view u - x‖ < 3 * r + s + 4 * T.dLambda) := by
  have h₀ : 0 ≤ T.dLambda := by unfold PeriodicTriangulation.dLambda; positivity
  constructor
  · intro u hu
    have he : D.view u - D.view z = Complex.exp (-(D.angle * Complex.I)) * (u - z) := by
      unfold Window.view
      ring
    have hpos : 0 < (D.view u - D.view z).im := by rw [he]; exact hu
    rw [Complex.sub_im] at hpos
    linarith [h.2.1]
  · intro u hu
    change ‖u - z‖ < 3 * r at hu
    have hdist := Complex.norm_le_abs_re_add_abs_im (D.view z - x)
    rw [Complex.sub_re, Complex.sub_im, abs_of_nonneg (show 0 ≤ (D.view z).im - x.im by
      linarith [h.2.1])] at hdist
    have ht := dist_triangle (D.view u) (D.view z) x
    simp only [dist_eq_norm, D.view_dist] at ht
    linarith [h.1, h.2.2]

theorem Near.two_geometry {x : ℝ} (hr : 0 < r) (hΛ : 100 * T.dLambda ≤ r)
    (h : Near D x 0 z) :
    (∀ u : ℂ, u - z ∈ rotHalfPlane D.angle → 0 < (D.view u).im) ∧
    (∀ u ∈ openDisk z (3 * r), D.view u ∈ openDisk (x : ℂ) (4 * r)) := by
  have h' : Near D (x : ℂ).re ((x : ℂ).im + 0) z := by simpa using h
  obtain ⟨hp, hb⟩ := h'.geometry le_rfl r
  refine ⟨by simpa using hp, fun u hu => ?_⟩
  change ‖D.view u - x‖ < 4 * r
  linarith [hb u hu]

theorem Near.three_geometry {x : ℂ} (hr : 0 < r) (hΛ : 100 * T.dLambda ≤ r)
    (h : Near D x.re (x.im + 6 * r / 5) z) :
    (∀ u : ℂ, u - z ∈ rotHalfPlane D.angle → x.im + r ≤ (D.view u).im) ∧
    (∀ u ∈ openDisk z (3 * r), D.view u ∈ openDisk x (9 * r / 2)) := by
  obtain ⟨hp, hb⟩ := h.geometry (by positivity) r
  refine ⟨fun u hu => by linarith [hp u hu], fun u hu => ?_⟩
  change ‖D.view u - x‖ < 9 * r / 2
  linarith [hb u hu]

/-- Local hypothesis at one cell. Only centers obtained by a lattice shift of
the original boundary are needed. We keep the original outer radius and order. -/
def CellData (D : Window T) (p : unitInterval) (rStar L₀ : ℝ) (cRSW : ℝ → ℝ)
    (η δ r R : ℝ) {j : ℕ} (word : Fin j → Bool) (x s : ℝ) (paths : Set (T.V → Bool)) : Prop :=
  ∀ (t : ℝ) (a : ℤ × ℤ), let z := boundaryPoint D.angle t + latticeVector T a
    Near D x s z → ∃ L : Layout T,
    L.Works p rStar L₀ cRSW η δ (localArms T D.angle word z (3 * r) R) paths

variable {η δ : ℝ} {paths : Set (T.V → Bool)}

theorem CellData.pointwise {x s : ℝ}
    (h : CellData D p rStar L₀ cRSW η δ r R word x s paths)
    (hrsw : HasUniformEuclideanRSW T p rStar L₀ cRSW)
    (hη : 0 < η) (hδ : 0 < δ) (hr : 0 < r) (hw : r + T.dMax ≤ R) (t : ℝ) :
    η * δ * (T.percMeasure p).real
      (halfPlaneArmEvent T D.angle word (boundaryPoint D.angle t) r R) ≤
      (T.percMeasure p).real paths := by
  obtain ⟨a, ha⟩ := choose_shift D (boundaryPoint D.angle t) x s
  obtain ⟨L, hL⟩ := h t a ha
  exact (mul_le_mul_of_nonneg_left (shifted_probability T p D.angle t word a hr hw)
    (mul_pos hη hδ).le).trans (hL.prob hrsw hδ)

theorem CellData.uniform {x s : ℝ}
    (h : CellData D p rStar L₀ cRSW η δ r R word x s paths)
    (hrsw : HasUniformEuclideanRSW T p rStar L₀ cRSW)
    (hη : 0 < η) (hδ : 0 < δ) (hr : 0 < r) (hw : r + T.dMax ≤ R) :
    η * δ * alphaHalfPlane T p D.angle word r R ≤ (T.percMeasure p).real paths := by
  have hlt : r < R := by linarith [T.dMax_pos]
  have hk := mul_pos hη hδ
  rw [mul_comm, ← le_div_iff₀ hk, alphaHalfPlane, ite_eq_right (not_le.mpr hlt)]
  apply ciSup_le
  intro t
  rw [le_div_iff₀ hk, mul_comm]
  exact h.pointwise hrsw hη hδ hr hw t

def twoWord (c : Bool) : Fin 2 → Bool := if c then word2BW else word2WB

def threeWord (c : Bool) : Fin 3 → Bool := if c then word3BWB else word3WBW

/-- Specialize any of the uniform estimates below to an individual boundary point. -/
theorem pointwise_of_upper {K : ℝ} (h : alphaHalfPlane T p φ word r R ≤ K) (t : ℝ) :
    (T.percMeasure p).real (halfPlaneArmEvent T φ word (boundaryPoint φ t) r R) ≤ K := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  refine le_trans ?_ h
  unfold alphaHalfPlane
  split
  · exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · exact le_ciSup (f := fun u : ℝ => (T.percMeasure p).real
        (halfPlaneArmEvent T φ word (boundaryPoint φ u) r R))
      ⟨1, by rintro _ ⟨u, rfl⟩; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩ t

/-- Local data are required with one fixed coordinate system and support for
each color and rotation. Each cell may have its own exterior and rectangles. -/
def TwoData (D : Window T) (p : unitInterval) (rStar L₀ : ℝ) (cRSW : ℝ → ℝ)
    (η δ r R : ℝ) (c : Bool) : Prop :=
  ∀ x : ℝ, |x| + 2 * r ≤ R / 4 →
    CellData D p rStar L₀ cRSW η δ r R (twoWord c) x 0 (twoPaths D c x r)

def ThreeData (D : Window T) (p : unitInterval) (rStar L₀ : ℝ) (cRSW : ℝ → ℝ)
    (η δ r R : ℝ) (c : Bool) : Prop :=
  ∀ x : ℂ, |x.re| + 5 * r ≤ R / 4 → |x.im| + 5 * r ≤ R / 4 →
    CellData D p rStar L₀ cRSW η δ r R (threeWord c) x.re (x.im + 6 * r / 5)
      (threePaths D c x r)

theorem TwoData.upper (h : TwoData D p rStar L₀ cRSW η δ r R c)
    (hrsw : HasUniformEuclideanRSW T p rStar L₀ cRSW)
    (hη : 0 < η) (hδ : 0 < δ) (hr : 0 < r) (hw : r + T.dMax ≤ R) (hscale : 40 * r ≤ R) :
    alphaHalfPlane T p D.angle (twoWord c) r R ≤ 20 / (η * δ) * (r / R) :=
  two_packing D p c hr hscale (mul_pos hη hδ)
    (fun x hx => (h x hx).uniform hrsw hη hδ hr hw)

theorem ThreeData.upper (h : ThreeData D p rStar L₀ cRSW η δ r R c)
    (hrsw : HasUniformEuclideanRSW T p rStar L₀ cRSW)
    (hη : 0 < η) (hδ : 0 < δ) (hr : 0 < r) (hd : 4 * T.dMax ≤ r) (hscale : 40 * r ≤ R) :
    alphaHalfPlane T p D.angle (threeWord c) r R ≤ 1600 / (η * δ) * (r / R) ^ 2 :=
  three_packing D p c hr hd hscale (mul_pos hη hδ)
    (fun x hx hy => (h x hx hy).uniform hrsw hη hδ hr (by linarith))

/-- Assemble exactly the four half-plane conclusions of Proposition 2.17 in the
large-scale regime. Both colors are treated at p, without a color-flip law.
The same constant works for all centers, orientations and both exponents. -/
theorem upper (hrsw : HasUniformEuclideanRSW T p rStar L₀ cRSW)
    (hη : 0 < η) (hδ : 0 < δ) (hr : 0 < r) (hd : 4 * T.dMax ≤ r) (hscale : 40 * r ≤ R)
    (h₂ : ∀ (φ : ℝ) (c : Bool), ∃ D : Window T,
      D.angle = φ ∧ TwoData D p rStar L₀ cRSW η δ r R c)
    (h₃ : ∀ (φ : ℝ) (c : Bool), ∃ D : Window T,
      D.angle = φ ∧ ThreeData D p rStar L₀ cRSW η δ r R c) :
    ∀ φ : ℝ,
      alphaHalfPlane T p φ word2BW r R ≤ 1600 / (η * δ) * (r / R) ∧
      alphaHalfPlane T p φ word2WB r R ≤ 1600 / (η * δ) * (r / R) ∧
      alphaHalfPlane T p φ word3BWB r R ≤ 1600 / (η * δ) * (r / R) ^ 2 ∧
      alphaHalfPlane T p φ word3WBW r R ≤ 1600 / (η * δ) * (r / R) ^ 2 := by
  intro φ
  have hR : 0 < R := by linarith
  have two (c : Bool) :
      alphaHalfPlane T p φ (twoWord c) r R ≤ 1600 / (η * δ) * (r / R) := by
    obtain ⟨D, rfl, hD⟩ := h₂ φ c
    refine (hD.upper hrsw hη hδ hr (by linarith) hscale).trans ?_
    gcongr
    norm_num
  have three (c : Bool) :
      alphaHalfPlane T p φ (threeWord c) r R ≤ 1600 / (η * δ) * (r / R) ^ 2 := by
    obtain ⟨D, rfl, hD⟩ := h₃ φ c
    exact hD.upper hrsw hη hδ hr hd hscale
  exact ⟨two true, two false, three true, three false⟩

/-- The geometric and landing input, with the order of the uniform
constants explicit. Only the scale threshold can depend on rStar. -/
def UniformData (T : PeriodicTriangulation) (cRSW : ℝ → ℝ) : Prop :=
  ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧
    ∀ rStar : ℝ, 10 * (T.dMax + T.dLambda) ≤ rStar →
      ∃ r₀ : ℝ, ∀ (p : unitInterval) (L₀ : ℝ),
        HasUniformEuclideanRSW T p rStar L₀ cRSW →
        ∀ {r R : ℝ}, r₀ ≤ r → 40 * r ≤ R → R ≤ L₀ →
          (∀ (φ : ℝ) (c : Bool), ∃ D : Window T,
            D.angle = φ ∧ TwoData D p rStar L₀ cRSW η δ r R c) ∧
          (∀ (φ : ℝ) (c : Bool), ∃ D : Window T,
            D.angle = φ ∧ ThreeData D p rStar L₀ cRSW η δ r R c)

/-- The half-plane part of Proposition 2.17 with the quantifier order.
The existing comparable-scale estimate covers the remaining range, including
the convention at r = R. -/
theorem UniformData.bounds (h : UniformData T cRSW) :
    ∃ C₅ : ℝ, 0 < C₅ ∧
      ∀ (rStar : ℝ), 10 * (T.dMax + T.dLambda) ≤ rStar →
        ∃ r₅ : ℝ, max 1 rStar ≤ r₅ ∧
          ∀ (p : unitInterval) (L₀ : ℝ),
            HasUniformEuclideanRSW T p rStar L₀ cRSW →
            ∀ {r R : ℝ}, r₅ ≤ r → r ≤ R → R ≤ L₀ →
              ∀ φ : ℝ,
                alphaHalfPlane T p φ word2BW r R ≤ C₅ * (r / R) ∧
                alphaHalfPlane T p φ word2WB r R ≤ C₅ * (r / R) ∧
                alphaHalfPlane T p φ word3BWB r R ≤ C₅ * (r / R) ^ 2 ∧
                alphaHalfPlane T p φ word3WBW r R ≤ C₅ * (r / R) ^ 2 := by
  obtain ⟨η, δ, hη, hδ, h⟩ := h
  refine ⟨max 1600 (1600 / (η * δ)), by positivity, ?_⟩
  intro rStar hstar
  obtain ⟨r₀, hdata⟩ := h rStar hstar
  refine ⟨max (max 1 rStar) r₀, le_max_left _ _, ?_⟩
  intro p L₀ hrsw r R hr hrR hL φ
  have hr₁ : 1 ≤ r := (le_max_left _ rStar).trans ((le_max_left _ r₀).trans hr)
  have hsr : rStar ≤ r := (le_max_right 1 _).trans ((le_max_left _ r₀).trans hr)
  have hpos : 0 < r := by linarith
  have hratio : 0 ≤ r / R := div_nonneg hpos.le (hpos.le.trans hrR)
  rcases le_total R (40 * r) with hR | hR
  · have h₁ := mul_le_mul_of_nonneg_right (le_max_left 1600 (1600 / (η * δ))) hratio
    have h₂ := mul_le_mul_of_nonneg_right (le_max_left 1600 (1600 / (η * δ))) (sq_nonneg (r / R))
    exact ⟨(ArmCorridors.halfPlane_upper T p hpos hrR hR φ word2BW).2.trans h₁,
      (ArmCorridors.halfPlane_upper T p hpos hrR hR φ word2WB).2.trans h₁,
      (ArmCorridors.halfPlane_upper T p hpos hrR hR φ word3BWB).1.trans h₂,
      (ArmCorridors.halfPlane_upper T p hpos hrR hR φ word3WBW).1.trans h₂⟩
  · have hd : 4 * T.dMax ≤ r := by
      have hΛ : 0 ≤ T.dLambda := by unfold PeriodicTriangulation.dLambda; positivity
      linarith [T.dMax_nonneg]
    obtain ⟨h₂, h₃⟩ := hdata p L₀ hrsw ((le_max_right _ _).trans hr) hR hL
    obtain ⟨ha,hb,hc,hd'⟩ := upper hrsw hη hδ hpos hd hR h₂ h₃ φ
    have hlin := mul_le_mul_of_nonneg_right (le_max_right 1600 (1600 / (η * δ))) hratio
    have hsq := mul_le_mul_of_nonneg_right (le_max_right 1600 (1600 / (η * δ))) (sq_nonneg (r / R))
    exact ⟨ha.trans hlin, hb.trans hlin, hc.trans hsq, hd'.trans hsq⟩

end

end PercolationRSW.HalfPlanePacking
