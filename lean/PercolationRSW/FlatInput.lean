-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatArrival
public import PercolationRSW.FlatRates

@[expose] public section

/-!
# Input paths for the flat sweep

Stop at the first visit to the last three mesh lengths before the square.
The same pairs of corner circuits protect the original paths in both
directions, including any excursions before or after the stopping point.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat

open MeasureTheory PeriodicTriangulation GuardAnnuli

variable {T : PeriodicTriangulation} {R t : ℝ} {out : Bool} {l : List T.V}

theorem level_le (out : Bool) (R : ℝ) (z w : ℂ) :
    level out R z ≤ level out R w + ‖z - w‖ := by
  have h := box_le w z
  rw [norm_sub_rev] at h
  cases out <;> simp [level, sign] <;> linarith [box_le z w]

private lemma first_above {V : Type*} {g : V → ℝ} {a : ℝ} {w : List V}
    (hit : ∃ v ∈ w, a ≤ g v) :
    ∃ u x, u ++ [x] <+: w ∧ a ≤ g x ∧ ∀ v ∈ u, g v < a := by
  induction w with
  | nil => simp at hit
  | cons v w ih =>
    rcases le_or_gt a (g v) with hv | hv
    · exact ⟨[], v, ⟨w, rfl⟩, hv, by simp⟩
    obtain ⟨y, hy, hy'⟩ := hit
    have hym : y ∈ w := (List.mem_cons.mp hy).resolve_left (by rintro rfl; exact hv.not_ge hy')
    obtain ⟨u, x, ⟨b, hb⟩, hx, hu⟩ := ih ⟨y, hym, hy'⟩
    exact ⟨v :: u, x, ⟨b, congrArg (v :: ·) hb⟩, hx, by simpa [hv] using hu⟩

/-- The last vertex of the retained prefix is the first one at level
at least `-3 * T.dMax`. A single step can raise the level by at most
one mesh length. -/
theorem trim_first (ht : Size T R t) (hs : l.Nodup) (hw : IsVertexWalk T.G l)
    (hstart : ∃ v ∈ l.head?, level out R (T.pos v) ≤ -R/4)
    (hreach : ∃ v ∈ l, 0 ≤ level out R (T.pos v))
    (ha : ∀ v ∈ l, Away R t (T.pos v)) :
    ∃ u x, u ++ [x] <+: l ∧ (u ++ [x]).head? = l.head? ∧
      (∀ v ∈ u, level out R (T.pos v) < -3*T.dMax) ∧
      -3*T.dMax ≤ level out R (T.pos x) ∧ Arrival T out R t (u ++ [x]) := by
  obtain ⟨a, hh, h₀⟩ := hstart
  obtain ⟨v, hv, hv'⟩ := hreach
  obtain ⟨u, x, hp, hx, hu⟩ := first_above (w := l) (g := fun z => level out R (T.pos z))
    (a := -3*T.dMax) ⟨v, hv, by linarith [T.dMax_pos]⟩
  have head : (u ++ [x]).head? = l.head? := by
    obtain ⟨b, rfl⟩ := hp
    cases u <;> rfl
  have chain : l.IsChain T.G.Adj := by rw [List.isChain_iff_getElem]; exact hw
  have walk := chain.prefix hp
  have last : level out R (T.pos x) ≤ -T.dMax := by
    cases u using List.reverseRecOn with
    | nil =>
      have hxa : x = a := Option.some.inj (head.trans hh)
      subst x
      linarith [ht.mesh, ht.small, T.dMax_pos]
    | append_singleton p y =>
      rw [List.append_assoc, List.singleton_append, List.isChain_append_cons_cons] at walk
      have e := walk.2.1
      linarith [hu y List.mem_concat_self, level_le out R (T.pos x) (T.pos y),
        T.edge_dist_le_dMax e.symm, T.dMax_pos]
  refine ⟨u, x, hp, head, hu, hx, hs.sublist hp.sublist, fun i hi => walk.getElem i hi,
    ⟨a, by rwa [head], by linarith [ht.small, ht.tp]⟩, ?_, ⟨x, List.mem_concat_self, hx⟩,
    fun z hz => ha z (hp.subset hz)⟩
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · linarith [hu z hz, T.dMax_pos]
  · rwa [List.mem_singleton.mp hz]

/-- The arrival keeps the original order and starting vertex. -/
theorem trim (ht : Size T R t) (hs : l.Nodup) (hw : IsVertexWalk T.G l)
    (hstart : ∃ v ∈ l.head?, level out R (T.pos v) ≤ -R/4)
    (hreach : ∃ v ∈ l, 0 ≤ level out R (T.pos v))
    (ha : ∀ v ∈ l, Away R t (T.pos v)) :
    ∃ q, q <+: l ∧ Arrival T out R t q := by
  obtain ⟨u, x, hp, _, _, _, hq⟩ := trim_first ht hs hw hstart hreach ha
  exact ⟨u ++ [x], hp, hq⟩

variable {η s L h δ : ℝ} {n : ℕ} {p : unitInterval} {ω : T.V → Bool} {c : Bool}

/-- Both endpoints of each half-side lie on the square. -/
theorem Face.box_corner (f : Face) (b : Bool) (hR : 0 ≤ R) :
    GuardAnnuli.box (f.corner R b) = R := by
  rw [← f.1.box_coord (f.corner R b), Face.corner, Face.point, Axis.coord_back]
  rcases f with ⟨e, d⟩
  cases b <;> cases d <;> simp [GuardAnnuli.box, sign, abs_of_nonneg hR, max_eq_left hR]

/-- One pair of circuits per endpoint label. Repetitions at a shared
endpoint have no effect on the event. -/
def outerGood (T : PeriodicTriangulation) (η R : ℝ) : ArmSeparation.Event T :=
  ⋂ i : Face × Bool, corners T (i.1.corner R i.2) η R

theorem prob_outerGood_compl
    (hp : ∀ z, (T.percMeasure p).real (corners T z η R)ᶜ ≤ δ/16) :
    (T.percMeasure p).real (outerGood T η R)ᶜ ≤ δ := by
  rw [outerGood, Set.compl_iInter]
  have h := ArmSeparation.prob_le_card_mul (T := T) p
    (fun i : Face × Bool => (corners T (i.1.corner R i.2) η R)ᶜ)
    (Set.Subset.refl _) (x := δ/16) (fun i => hp (i.1.corner R i.2))
  apply h.trans
  rw [Fintype.card_prod, show Fintype.card Face = 8 by decide, Fintype.card_bool]
  push_cast
  linarith

/-- Three scale gaps leave room for the corner clearance even when
the thickness is `η * (8 * R)`. -/
theorem outerGood_clear (sc : Scales s L η R n) :
    32 * (η * (8*R)) ≤ rad η R (1/8) := by
  have ha := ScreenGates.rad_gap sc (by norm_num : (1/8 : ℝ) + 1/32 ≤ 1/4)
  have hb := ScreenGates.rad_gap sc (by norm_num : (1/4 : ℝ) + 1/32 ≤ 1/2)
  have hc := ScreenGates.rad_gap sc (by norm_num : (1/2 : ℝ) + 1/32 ≤ 1)
  rw [show rad η R 1 = η * R by rw [rad, Real.rpow_one]] at hc
  linarith [sc.rad_pos (1/8)]

/-- The corner tests only inspect vertices in a fixed collar of the square. -/
theorem outerGood_local (sc : Scales s L η R n) (T : PeriodicTriangulation) :
    ∃ S : Finset T.V, DependsOnFinset (outerGood T η R) S ∧
      ∀ v ∈ S, 7*R/8 ≤ box (T.pos v) ∧ box (T.pos v) ≤ 9*R/8 := by
  have ha := ScreenGates.rad_gap sc (by norm_num : (0 : ℝ) + 1/32 ≤ 1/32)
  have hb := ScreenGates.rad_gap sc (by norm_num : (1/32 : ℝ) + 1/32 ≤ 1/16)
  rw [show rad η R 0 = R by rw [rad, Real.rpow_zero, one_mul]] at ha
  obtain ⟨S, dep, hS⟩ := centers_local sc T (fun i : Face × Bool => i.1.corner R i.2)
  refine ⟨S, dep, ?_⟩
  intro v hv
  obtain ⟨⟨f, b⟩, hd⟩ := hS v hv
  change ‖T.pos v - f.corner R b‖ ≤ _ at hd
  have h₁ := box_le (f.corner R b) (T.pos v)
  have h₂ := box_le (T.pos v) (f.corner R b)
  rw [norm_sub_rev] at h₁
  constructor <;> linarith [f.box_corner b sc.M_pos.le, sc.M_pos]

/-- A single far vertex protects the entire original walk, regardless of
its order, color, simplicity, or direction of approach. -/
theorem outerGood_away (sc : Scales s L η R n) (hclear : 32*t ≤ rad η R (1/8))
    (hω : ω ∈ outerGood T η R) (hw : IsVertexWalk T.G l) (hc : ∀ v ∈ l, ω v = c)
    {u : T.V} (hu : u ∈ l) (hfar : level out R (T.pos u) ≤ -R/4) :
    ∀ v ∈ l, Away R t (T.pos v) := by
  intro v hv f b
  have hd := level_le out R (f.corner R b) (T.pos u)
  have he : level out R (f.corner R b) = 0 := by
    simp [level, sign, f.box_corner b sc.M_pos.le]
  rw [he, norm_sub_rev] at hd
  have hdist : 0.9 * rad η R (1/16) ≤ ‖T.pos u - f.corner R b‖ := by
    linarith [sc.rad_small le_rfl, sc.M_pos]
  have htest : ω ∈ corners T (f.corner R b) η R := Set.mem_iInter.mp hω (f, b)
  have hx := corners_exclude sc htest l c hw hc (by simp) u hu hdist v hv
  linarith [sc.rad_pos (1/8)]

/-- A single test at scale R works for all input walks. The parameter
of the corner circuits here is also the relative panel thickness. -/
structure InputProtection (T : PeriodicTriangulation) (p : unitInterval) (R h δ : ℝ) : Prop where
  size : Size T R (h*(8*R))
  clear : 32 * (h*(8*R)) ≤ rad h R (1/8)
  prob : (T.percMeasure p).real (outerGood T h R)ᶜ ≤ δ
  support : ∃ S : Finset T.V, DependsOnFinset (outerGood T h R) S ∧
    ∀ v ∈ S, 7*R/8 ≤ box (T.pos v) ∧ box (T.pos v) ≤ 9*R/8
  away : ∀ {ω : T.V → Bool}, ω ∈ outerGood T h R →
    ∀ {out c : Bool} {l : List T.V}, IsVertexWalk T.G l → (∀ v ∈ l, ω v = c) →
      (∃ v ∈ l.head?, level out R (T.pos v) ≤ -R/4) →
      ∀ v ∈ l, Away R (h*(8*R)) (T.pos v)

theorem InputProtection.trim (H : InputProtection T p R h δ) (hω : ω ∈ outerGood T h R)
    (hs : l.Nodup) (hw : IsVertexWalk T.G l) (hc : ∀ v ∈ l, ω v = c)
    (hstart : ∃ v ∈ l.head?, level out R (T.pos v) ≤ -R/4)
    (hreach : ∃ v ∈ l, 0 ≤ level out R (T.pos v)) :
    ∃ q, q <+: l ∧ Arrival T out R (h*(8*R)) q :=
  Flat.trim H.size hs hw hstart hreach (H.away hω hw hc hstart)

/-- The common test permits simultaneous trimming with the original
indexing, starting vertices, disjointness and colors. -/
theorem InputProtection.trim_family (H : InputProtection T p R h δ)
    (hω : ω ∈ outerGood T h R) {m : ℕ} {src : Fin m → List T.V} {word : Fin m → Bool}
    (hs : Assign.Paths src) (hw : ∀ i, IsVertexWalk T.G (src i))
    (hc : ∀ i, ∀ v ∈ src i, ω v = word i)
    (hstart : ∀ i, ∃ v ∈ (src i).head?, level out R (T.pos v) ≤ -R/4)
    (hreach : ∀ i, ∃ v ∈ src i, 0 ≤ level out R (T.pos v)) :
    ∃ q : Fin m → List T.V, (∀ i, q i <+: src i) ∧
      (∀ i, (q i).head? = (src i).head?) ∧ Assign.Paths q ∧
      (∀ i, Arrival T out R (h*(8*R)) (q i)) ∧ ∀ i, ∀ v ∈ q i, ω v = word i := by
  have cut (i : Fin m) : ∃ l, l <+: src i ∧ l.head? = (src i).head? ∧
      Arrival T out R (h*(8*R)) l := by
    obtain ⟨u, x, hp, he, _, _, ha⟩ := trim_first H.size (hs.simple i) (hw i)
      (hstart i) (hreach i) (H.away hω (hw i) (hc i) (hstart i))
    exact ⟨u ++ [x], hp, he, ha⟩
  choose q hp he ha using cut
  refine ⟨q, hp, he, ⟨fun i => (ha i).simple, ?_⟩, ha,
    fun i v hv => hc i v ((hp i).subset hv)⟩
  exact fun i k hik _ hv hw => hs.disjoint i k hik ((hp i).subset hv) ((hp k).subset hw)

/-- Choose the thickness once, before the base scale, the triangulation,
the direction and the configuration. Only the estimate at aspect ratio
54 is used to protect all sixteen endpoint labels. -/
theorem uniform_input {f : ℝ → ℝ} (hδ : 0 < δ)
    (hf : ∀ a, 0 < a → 0 < f a ∧ f a ≤ 1/2) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/10000 ∧
      ∀ s : ℝ, ∃ s₀ : ℝ, 1 ≤ s₀ ∧
        ∀ {T : PeriodicTriangulation} {p : unitInterval} {R L : ℝ},
          HasUniformEuclideanRSW T p s L f → s₀ ≤ R → R ≤ L → InputProtection T p R h δ := by
  obtain ⟨n, h, _, hh, _, hsmall, base⟩ :=
    uniform_corners (by positivity : 0 < δ/16) (by norm_num : (0 : ℝ) < 1/10000)
      (hf 54 (by norm_num))
  refine ⟨h, hh, hsmall, fun s => ?_⟩
  obtain ⟨s₀, hs₀, hbase⟩ := base s
  refine ⟨s₀, hs₀, ?_⟩
  intro T p R L hR hmin hL
  obtain ⟨sc, hcorners, _⟩ := hbase hR hmin hL
  have ht : Size T R (h*(8*R)) := by
    constructor
    · linarith [(sc.mesh hR).1, T.dMax_pos]
    · linarith [mul_le_mul_of_nonneg_right hsmall sc.M_pos.le, sc.M_pos]
  refine ⟨ht, outerGood_clear sc, prob_outerGood_compl (fun z => (hcorners z).1),
    outerGood_local sc T, ?_⟩
  rintro ω hω out c l hw hc ⟨u, hu, hfar⟩
  exact outerGood_away sc (outerGood_clear sc) hω hw hc (List.mem_of_mem_head? hu) hfar

end PercolationRSW.ArmSweep.Flat
