-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import PercolationRSW.SingleArmRSW

@[expose] public section

/-!
# Buffered landings for a single arm

Splice at transverse paths in the annuli from 2r to 4r and from R/4
to R/2. Only the prescribed radial arms can supply sites below 2r or
at and above R/2. The relative price is the product of four fixed-scale
crossing bounds, since the original arm already spans the middle annulus.
-/

namespace PercolationRSW
namespace Annular

open MeasureTheory PeriodicTriangulation
open RadialArm (event)

variable {T : PeriodicTriangulation} {H U V : Set ℂ} {x : ℂ} {r s R : ℝ}
  {ω : T.V → Bool} {c : Bool} {word : Fin 1 → Bool} {I J : Fin 1 → AngleArc}

/-- Join two radial crossings across a common transverse path. The inner
crossing supplies every site below s, and the outer crossing supplies
every site at radius at least 2s. Only contacts and internal sites of
the transverse path are used, so its endpoints may lie outside H. -/
theorem splice_at_transverse (hs : 0 < s) (hr : r ≤ s) (hR : 2 * s ≤ R)
    (hU : U ⊆ H) (hV : V ⊆ H)
    (hi : ω ∈ event T U c x r (2 * s)) (ho : ω ∈ event T V c x s R)
    (ht : ω ∈ transverse T H c x s) :
    ω ∈ event T (windows x s (2 * s) H U V) c x r R := by
  classical
  obtain ⟨l, hl, ⟨_, _, wl, cl, il, _⟩, hl₀, hl₁⟩ := RadialArm.witness hi
  obtain ⟨k, hk, ⟨_, _, wk, ck, ik, _⟩, hk₀, hk₁⟩ := RadialArm.witness ho
  obtain ⟨C, _, wC, cC, iC, hit⟩ := ht
  obtain ⟨a, hal, haC⟩ := hit l hl wl (fun z hz => hU (cl z hz).2) (hl₀.trans_le hr) hl₁
  obtain ⟨b, hbk, hbC⟩ := hit k hk wk (fun z hz => hV (ck z hz).2) hk₀ (hR.trans hk₁)
  let W := windows x s (2 * s) H U V
  let τ := fun z => if T.pos z ∈ W then ω z else !c
  have leftSite {z : T.V} (hz : z ∈ l) (hd : ‖T.pos z - x‖ < 2 * s) : τ z = c := by
    obtain ⟨h, hu⟩ := cl z hz
    have he : T.pos z ∈ W := ⟨hU hu, fun _ => hu, fun h' => (hd.not_ge h').elim⟩
    exact (ite_eq_left he).trans h
  have rightSite {z : T.V} (hz : z ∈ k) (hd : s ≤ ‖T.pos z - x‖) : τ z = c := by
    obtain ⟨h, hv⟩ := ck z hz
    have he : T.pos z ∈ W := ⟨hV hv, fun h' => (hd.not_gt h').elim, fun _ => hv⟩
    exact (ite_eq_left he).trans h
  have ha := leftSite hal (cC a haC).2.2
  have hb := rightSite hbk (cC b hbC).2.1
  have left : Link T τ c l[0] a :=
    link_of_middle wl (fun i hi hj => leftSite (List.getElem_mem _) (il i hi hj).2)
      (List.getElem_mem _) hal (leftSite (List.getElem_mem _) (by linarith)) ha
  have mid : Link T τ c a b := by
    refine link_of_middle wC ?_ haC hbC ha hb
    intro i hi hj
    obtain ⟨h, h₁, h₂⟩ := cC C[i] (List.getElem_mem _)
    have he : T.pos C[i] ∈ W :=
      ⟨iC i hi hj, fun h' => (h₁.not_gt h').elim, fun h' => (h₂.not_ge h').elim⟩
    exact (ite_eq_left he).trans h
  have right : Link T τ c b k[k.length - 1] :=
    link_of_middle wk (fun i hi hj => rightSite (List.getElem_mem _) (ik i hi hj).1)
      hbk (List.getElem_mem _) hb (rightSite (List.getElem_mem _) (by linarith))
  obtain ⟨path, hp⟩ := (left.trans mid).trans right
  refine RadialArm.of_walk path (by linarith) ?_ hl₀ hk₁
  intro z hz
  have he := hp z hz
  dsimp [τ] at he
  split at he
  · exact ⟨he, by assumption⟩
  · cases c <;> simp at he

/-- Splicing twice leaves a protected band at each end of the annulus. -/
theorem splice_buffered_windows (hr : 0 < r) (hR : 8 * r ≤ R)
    (hU : U ⊆ H) (hV : V ⊆ H)
    (hm : ω ∈ event T H c x (2 * r) (R / 2))
    (hi : ω ∈ event T U c x r (4 * r)) (ho : ω ∈ event T V c x (R / 4) R)
    (ht : ω ∈ transverse T H c x (2 * r)) (ht' : ω ∈ transverse T H c x (R / 4)) :
    ω ∈ event T (windows x (2 * r) (R / 2) H U V) c x r R := by
  rw [show 4 * r = 2 * (2 * r) by ring] at hi
  have h := splice_at_transverse (by linarith) (by linarith) (by linarith)
    hU (Set.Subset.refl H) hi hm ht
  rw [show R / 2 = 2 * (R / 4) by ring] at h
  have hW : windows x (2 * r) (2 * (2 * r)) H U H ⊆ H := fun _ hz => hz.1
  have h' := splice_at_transverse (by linarith) (by linarith) (by linarith) hW hV h ho ht'
  refine RadialArm.mono_domain ?_ h'
  intro z hz
  exact ⟨hz.1, fun hd => (hz.2.1 (by linarith)).2.1 hd, fun hd => hz.2.2 (by linarith)⟩

variable {angle : ℂ → ℝ}

/-- At depth 1/2 the closed inner band is strictly below 2r, and the
closed outer band starts exactly at R/2. -/
theorem buffered_windows_subset (hr : 0 < r)
    (hi : ∀ z ∈ U, (I 0).lo ≤ angle z ∧ angle z ≤ (I 0).hi)
    (ho : ∀ z ∈ V, (J 0).lo ≤ angle z ∧ angle z ≤ (J 0).hi) :
    event T (windows x (2 * r) (R / 2) H U V) (word 0) x r R ⊆
      bufferedEvent T H angle word I J x (1 / 2) r R := by
  rintro ω ⟨l, ⟨hl, hn, hw, hc, hint, hs, he⟩, h₀, h₁⟩
  refine ⟨fun _ => l, ?_, fun i j h => (h (Subsingleton.elim i j)).elim,
    fun _ => h₀, fun _ => h₁, ?_⟩
  · intro i
    rw [Subsingleton.elim i 0]
    exact ⟨hl, hn, hw, fun z hz => ⟨(hc z hz).1, (hc z hz).2.1⟩, hint, hs, he⟩
  · intro i z hz
    rw [Subsingleton.elim i 0]
    have h := (hc z hz).2
    exact ⟨fun hd => hi _ (h.2.1 (by linarith)), fun hd => ho _ (h.2.2 (by linarith))⟩

variable {p : unitInterval} {q d : ℝ}

local notation "P" => Measure.real (PeriodicTriangulation.percMeasure T p)

/-- Harris–FKG for the middle arm, the two radial crossings and the two
transverse paths. The middle arm costs only the original one-arm probability. -/
theorem buffered_windows_bound (hr : 2 * T.dMax ≤ r) (hR : 8 * r ≤ R)
    (hU : U ⊆ H) (hV : V ⊆ H)
    (hI : ∀ z ∈ U, (I 0).lo ≤ angle z ∧ angle z ≤ (I 0).hi)
    (hJ : ∀ z ∈ V, (J 0).lo ≤ angle z ∧ angle z ≤ (J 0).hi)
    (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hi : q ≤ P (event T U (word 0) x r (4 * r)))
    (ho : q ≤ P (event T V (word 0) x (R / 4) R))
    (ht : d ≤ P (transverse T H (word 0) x (2 * r)))
    (ht' : d ≤ P (transverse T H (word 0) x (R / 4))) :
    q ^ 2 * d ^ 2 * P (unorderedArmEvent T H word x r R) ≤
      P (bufferedEvent T H angle word I J x (1 / 2) r R) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by unfold percMeasure; infer_instance
  have hpos : 0 < r := by linarith [T.dMax_pos]
  have hm : unorderedArmEvent T H word x r R ⊆ event T H (word 0) x (2 * r) (R / 2) := by
    have h := middle_real_endpoints (T := T) (H := H) (word := word) (x := x)
      (r := 2 * r) (R := R / 2) (by linarith) (by linarith)
    rwa [show 2 * r / 2 = r by ring, show 2 * (R / 2) = R by ring] at h
  have hmid := radial_bound (by linarith) measureReal_nonneg
    (measureReal_mono (μ := T.percMeasure p) hm)
  have h₁ := radial_bound (by linarith) hq hi
  have h₂ := radial_bound (by linarith) hq ho
  have h₃ := transverse_bound hd ht
  have h₄ := transverse_bound hd ht'
  have hlow := ((((hmid.inter h₁).inter h₂).inter h₃).inter h₄).lower
  refine le_trans (le_of_eq (by ring)) (hlow.trans (measureReal_mono ?_ (measure_ne_top _ _)))
  rintro ω ⟨⟨⟨⟨hm, hi⟩, ho⟩, ht⟩, ht'⟩
  exact buffered_windows_subset hpos hI hJ
    (splice_buffered_windows hpos hR hU hV hm hi ho ht ht')

open RadialArm (sector halfSector)

/-- Uniform over both colors, all centers and both domains. The radial
crossings span a factor of four in radius and the transverse paths a factor of two. -/
theorem buffered_one_of_rsw (rsw : AllScalesRSWStatement T)
    {η η' : ℝ} (hp : 0 < η) (hp' : 0 < η') :
    ∃ c s : ℝ, 0 < c ∧ 1 ≤ s ∧ ∀ (word : Fin 1 → Bool) (r R : ℝ),
      s ≤ r → 8 * r ≤ R → BufferedAt T word η η' (1 / 2) c r R := by
  have boxes : BlackBoxes T := by
    obtain ⟨f, r₀, _, hf, _, hrect, _⟩ := rsw
    intro ρ hρ
    exact ⟨f ρ, r₀ ρ, (hf ρ hρ).1, fun θ r x hr => (hrect ρ θ r x hρ hr).1⟩
  obtain ⟨q, a, hq, ha, radial⟩ := RadialArm.critical_lower T boxes (lt_min hp hp')
  obtain ⟨d, b, hd, bars⟩ := transverse_of_rsw rsw
  refine ⟨q ^ 2 * d ^ 2, max a (max (2 * T.dMax) b), by positivity,
    ha.trans (le_max_left _ _), ?_⟩
  intro word r R hr hR
  obtain ⟨har, hr'⟩ := max_le_iff.mp hr
  obtain ⟨hmesh, hbr⟩ := max_le_iff.mp hr'
  have inner (x : ℂ) (A : AngleArc) (h : η ≤ A.hi - A.lo) :=
    radial (word 0) x A (r := r) (R := 4 * r) ((min_le_left _ _).trans h)
      har (by linarith) (by linarith)
  have outer (x : ℂ) (A : AngleArc) (h : η' ≤ A.hi - A.lo) :=
    radial (word 0) x A (r := R / 4) (R := R) ((min_le_right _ _).trans h)
      (by linarith) (by linarith) (by linarith)
  have ht := bars (word 0) (2 * r) (by linarith)
  have ht' := bars (word 0) (R / 4) (by linarith)
  constructor
  · intro x I J hi ho
    rw [armEvent_one_eq_unordered]
    exact buffered_windows_bound (p := halfParam) hmesh hR
      (Set.subset_univ (sector x (I 0))) (Set.subset_univ (sector x (J 0)))
      (fun _ hz => ⟨hz.1.le, hz.2.le⟩) (fun _ hz => ⟨hz.1.le, hz.2.le⟩)
      hq.le hd.le (inner x (I 0) (hi.2.1 0)).1 (outer x (J 0) (ho.2.1 0)).1
      (ht.1 x) (ht'.1 x)
  · intro φ t I J hi ho x
    have hx := (RadialArm.on_boundary φ t).ge
    have h₁ := (inner x (I 0) (hi.2.1 0).2.2).2 φ (by linarith [(hi.2.1 0).2.1]) hx
    have h₂ := (outer x (J 0) (ho.2.1 0).2.2).2 φ (by linarith [(ho.2.1 0).2.1]) hx
    rw [halfPlaneArmEvent_one_eq_unordered]
    exact buffered_windows_bound (p := halfParam) (U := halfSector φ x (I 0))
      (V := halfSector φ x (J 0)) hmesh hR Set.inter_subset_left Set.inter_subset_left
      (fun _ hz => ⟨hz.2.1.le, hz.2.2.le⟩) (fun _ hz => ⟨hz.2.1.le, hz.2.2.le⟩)
      hq.le hd.le h₁ h₂ (ht.2 φ t) (ht'.2 φ t)

end Annular

/-- Buffered one-arm separation on long annuli from the rectangle input. -/
theorem buffered_one {T : PeriodicTriangulation} (br : BollobasRiordanLR T)
    (word : Fin 1 → Bool) {η η' : ℝ} (hp : 0 < η) (hp' : 0 < η') :
    ∃ δ c s : ℝ, 0 < δ ∧ 0 < c ∧ 1 ≤ s ∧ ∀ r R : ℝ, s ≤ r → 256 * r ≤ R →
      BufferedAt T word η η' δ c r R := by
  obtain ⟨c, s, hc, hs, h⟩ := Annular.buffered_one_of_rsw
    (thm_thm_2_13_all_scales_rsw T br) hp hp'
  exact ⟨1 / 2, c, s, by norm_num, hc, hs, fun r R hr hR => h word r R hr (by linarith)⟩

end PercolationRSW
