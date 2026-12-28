-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.CornerPaths
public import PercolationRSW.SwitchConstruction

@[expose] public section

/-!
# Finding a switch by recoloring an entire crossing

Erase the horizontal crossing and the low eastern boundary. Off the
erased sites, keep all colors. In the erased set put white wherever
there is access to the upper eastern target and black elsewhere.
A black west-to-east crossing must meet the deleted path, by a vertical
walk with one exceptional black site. A white crossing must also meet it.
Hex therefore forces a common contact. The two original probes localize
that contact to the portion of the crossing with access to the bottom.
-/

namespace PercolationRSW.FiveQuad.Aim

open Garban.Grid.QuadDisk Garban.Grid SimpleGraph FiveArmSwitch SwitchConstruction
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {R : ℝ} {ω : T.V → Bool} {v w a b : T.V} {X : Set ℂ}

local notation "D" => domain T R
local notation "I" => ends T R
local notation "C" => disk T (2*R)

abbrev Line (T : PeriodicTriangulation) (R : ℝ) (ω : T.V → Bool) :=
  Span (domain T R) ω true (ends T R 3) (ends T R 0)

variable {H : Line T R ω}

def before (H : Line T R ω) (v : T.V) (hv : v ∈ H.trace) : Set T.V :=
  {z | z ∈ (H.path.takeUntil v hv).support}

def after (H : Line T R ω) (v : T.V) (hv : v ∈ H.trace) : Set T.V :=
  {z | z ∈ (H.path.dropUntil v hv).support}

theorem before_sub (hv : v ∈ H.trace) : before H v hv ⊆ H.trace :=
  fun _ h => H.path.support_takeUntil_subset_support hv h

theorem after_sub (hv : v ∈ H.trace) : after H v hv ⊆ H.trace :=
  fun _ h => H.path.support_dropUntil_subset_support hv h

theorem overlap (ha : a ∈ H.trace) (hv : v ∈ H.trace)
    (hp : w ∈ before H a ha) (hq : w ∈ after H v hv) : v ∈ before H a ha := by
  by_contra h
  have hpre : (H.path.takeUntil a ha).support <+: (H.path.takeUntil v hv).support :=
    (List.prefix_or_prefix_of_prefix (H.path.support_takeUntil_prefix_support ha)
      (H.path.support_takeUntil_prefix_support hv)).resolve_right
        (fun h' => h (h'.subset (H.path.takeUntil v hv).end_mem_support))
  have hne : w ≠ v := by rintro rfl; exact h hp
  exact Set.disjoint_left.mp (H.apart hv) ⟨hne, hpre.subset hp⟩ ⟨hne,hq⟩

def Touch (H : Line T R ω) (c : Bool) (U : Set T.V) (v : T.V) :=
  v ∈ U ∨ Contact D ω c H.traceᶜ U v

theorem Touch.walk {c : Bool} {U : Set T.V} (h : Touch H c U v) (hv : v ∈ C) :
    ∃ u ∈ U, ∃ p : T.G.Walk v u, ∀ z ∈ p.support,
      z ∈ C ∧ (z = v ∨ z ∉ H.trace ∧ ω z = c) := by
  rcases h with h | ⟨x, e, z, hz, p, hp⟩
  · exact ⟨v, h, .nil, by simpa using hv⟩
  refine ⟨z, hz, .cons e p, fun t ht => ?_⟩
  rcases List.mem_cons.mp ht with rfl | ht
  · exact ⟨hv, Or.inl rfl⟩
  · exact ⟨(hp t ht).1, Or.inr (hp t ht).2⟩

/-- Horizontal and vertical probes. Only the vertical probe has an
exceptional color, at its attachment site on the black line. -/
structure Tests (H : Line T R ω) (a b : T.V) : Prop where
  here : a ∈ H.trace
  there : b ∈ H.trace
  east : ∃ x ∈ I 3, ∃ y ∈ target T R 1, ∃ p : T.G.Walk x y, ∀ z ∈ p.support,
    z ∈ C ∧ ω z = true ∧ z ∉ low T R ∧ (z ∈ H.trace → z ∈ before H a here)
  north : ∃ u ∈ I 4, ∃ v ∈ I 2, ∃ q : T.G.Walk u v, ∀ z ∈ q.support,
    z ∈ C ∧ (z = b ∨ ω z = false)

theorem tests_of_contacts (ha : a ∈ H.trace) (hb : b ∈ H.trace)
    (clean : ∀ z ∈ before H a ha, z ∉ low T R)
    (east : Contact D ω true (H.trace ∪ low T R)ᶜ (target T R 1) a)
    (north : Contact D ω false Set.univ (I 2) b)
    (south : Contact D ω false Set.univ (I 4) b) : Tests H a b := by
  refine ⟨ha, hb, ?_, ?_⟩
  · obtain ⟨x, e, y, hy, w, hw⟩ := east
    let p : T.G.Walk H.x y := (H.path.takeUntil a ha).append (.cons e w)
    have base (z) (hz : z ∈ before H a ha) :
        z ∈ C ∧ ω z = true ∧ z ∉ low T R ∧ (z ∈ H.trace → z ∈ before H a ha) :=
      ⟨(H.good z (before_sub ha hz)).1, (H.good z (before_sub ha hz)).2, clean z hz, fun _ => hz⟩
    refine ⟨H.x, H.left, y, hy, p, fun z hz => ?_⟩
    rcases (Walk.mem_support_append_iff (H.path.takeUntil a ha) (.cons e w)).mp hz with hz | hz
    · exact base z hz
    rcases List.mem_cons.mp hz with h | hz
    · exact h.symm ▸ base a (H.path.takeUntil a ha).end_mem_support
    obtain ⟨hd, hn, hc⟩ := hw _ hz
    exact ⟨hd, hc, fun h => hn (Or.inr h), fun h => (hn (Or.inl h)).elim⟩
  · have arm {U : Set T.V} (h : Contact D ω false Set.univ U b) :
        ∃ z ∈ U, ∃ p : T.G.Walk b z, ∀ t ∈ p.support, t ∈ C ∧ (t = b ∨ ω t = false) := by
      obtain ⟨x, e, z, hz, p, hp⟩ := h
      refine ⟨z, hz, .cons e p, fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨(H.good _ hb).1, Or.inl rfl⟩
      · exact ⟨(hp _ ht).1, Or.inr (hp _ ht).2.2⟩
    obtain ⟨u, hu, p, hp⟩ := arm south
    obtain ⟨v, hv, q, hq⟩ := arm north
    refine ⟨u, hu, v, hv, p.reverse.append q, fun z hz => ?_⟩
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    exact hz.elim (hp z) (hq z)

theorem Tests.black (t : Tests H a b) (hR : 100*T.dMax ≤ R)
    {x y : T.V} (hx : x ∈ I 3) (hy : y ∈ side T (2*R) (QuadDisk.east T (2*R)))
    (p : T.G.Walk x y) (hp : ∀ z ∈ p.support, z ∈ C ∧ ω z = true) : b ∈ p.support := by
  obtain ⟨u, hu, v, hv, q, hq⟩ := t.north
  obtain ⟨z, hz, hz'⟩ := paths_meet (by linarith [T.dMax_pos] : T.dMax ≤ 2*R)
    hx hy hu hv p q (fun _ h => (hp _ h).1) (fun _ h => (hq _ h).1)
  have he := (hq _ hz').2.resolve_right fun h => (by decide : true ≠ false) ((hp _ hz).2.symm.trans h)
  exact he ▸ hz

theorem Tests.white (t : Tests H a b) (hR : 100*T.dMax ≤ R)
    {x y : T.V} (hx : x ∈ low T R) (hy : y ∈ I 2)
    (q : T.G.Walk x y) (hq : ∀ z ∈ q.support, z ∈ C) :
    ∃ z ∈ q.support, z ∉ low T R ∧ ω z = true ∧ (z ∈ H.trace → z ∈ before H a t.here) := by
  obtain ⟨v,hv,u, hu, p, hp⟩ := t.east
  obtain ⟨z, hz, hz'⟩ := corner_meet hR hv hu hx hy p q (fun _ h => (hp _ h).1) hq
  exact ⟨z, hz', (hp _ hz).2.2.1, (hp _ hz).2.1, (hp _ hz).2.2.2⟩

theorem Tests.not_low (t : Tests H a b) (hR : 100*T.dMax ≤ R)
    (hv : v ∈ low T R) (h : Touch H false (I 2) v) : False := by
  obtain ⟨y, hy, q, hq⟩ := h.walk (Finset.mem_filter.mp hv.1).1
  obtain ⟨z, hz, hn, hc, _⟩ := t.white hR hv hy q fun _ h => (hq _ h).1
  rcases (hq _ hz).2 with rfl | he
  · exact hn hv
  · exact (by decide : true ≠ false) (hc.symm.trans he.2)

theorem Tests.locate (t : Tests H a b) (hR : 100*T.dMax ≤ R)
    (hv : v ∈ H.trace) (east : Touch H true (I 1) v) (north : Touch H false (I 2) v) :
    b ∈ before H v hv ∧ v ∈ before H a t.here := by
  have hvd := (H.good _ hv).1
  obtain ⟨u, hu, p, hp⟩ := east.walk hvd
  obtain ⟨w, hw, q, hq⟩ := north.walk hvd
  constructor
  · let ps : T.G.Walk H.x v := H.path.takeUntil v hv
    have he : b ∈ (ps.append p).support := by
      apply t.black hR H.left hu.1
      intro z hz
      rcases (Walk.mem_support_append_iff _ _).mp hz with h | h
      · exact H.good _ (before_sub hv h)
      · rcases (hp z h).2 with rfl | h'
        · exact H.good _ hv
        exact ⟨(hp _ h).1, h'.2⟩
    rcases (Walk.mem_support_append_iff _ _).mp he with hb | hb
    · exact hb
    have eq := (hp _ hb).2.resolve_right (fun h => h.1 t.there)
    exact eq.symm ▸ ps.end_mem_support
  · let qs : T.G.Walk v H.y := H.path.dropUntil v hv
    have hl : H.y ∈ low T R := by
      have hh : |(T.pos H.y).im + R| ≤ R/8 := H.right.2
      exact ⟨H.right.1, by linarith [(abs_le.mp hh).2, T.dMax_pos]⟩
    have hall (z) (hz : z ∈ (qs.reverse.append q).support) : z ∈ C := by
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
      exact hz.elim (fun h => (H.good _ (after_sub hv h)).1) (fun h => (hq _ h).1)
    obtain ⟨z, hz, _, hc, ht⟩ := t.white hR hl hw _ hall
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with h | h
    · exact overlap t.here hv (ht (after_sub hv h)) h
    · have eq := (hq _ h).2.resolve_right fun h => (by decide : true ≠ false) (hc.symm.trans h.2)
      subst z
      exact ht hv

private theorem contact_at_erasure {x y : T.V} {c : Bool} {U : Set T.V}
    (p : T.G.Walk x y) (hx : x ∈ U)
    (hit : ∃ z ∈ p.support, z ∈ H.trace ∪ low T R)
    (good : ∀ z ∈ p.support, z ∉ H.trace ∪ low T R → z ∈ C ∧ ω z = c) :
    ∃ z ∈ p.support, z ∈ H.trace ∪ low T R ∧ Touch H c U z := by
  by_cases he : x ∈ H.trace ∪ low T R
  · exact ⟨x,p.start_mem_support,he,Or.inl hx⟩
  obtain ⟨v,hv,hpv,ht⟩ := first_contact («D» := D) p hx he hit good
  exact ⟨v,hpv,hv,Or.inr (ht.enlarge le_rfl
    (fun _ hd hn _ => ⟨hd, fun h => hn (Or.inl h)⟩) (Set.Subset.refl _))⟩

/-- Paint an erased site black exactly when it already has northern white
access. This blocks every vertical white crossing. The forced black
crossing has to see the deleted set from the upper eastern interval. -/
theorem Tests.common (t : Tests H a b) (hR : 100*T.dMax ≤ R) :
    ∃ v ∈ H.trace, Touch H true (I 1) v ∧ Touch H false (I 2) v := by
  let E := H.trace ∪ low T R
  let σ := fun z => if z ∈ E then decide (Touch H false (I 2) z) else ω z
  have black (v : T.V) (hv : v ∈ E) : σ v = true ↔ Touch H false (I 2) v := by
    simp only [σ, ite_eq_left hv, decide_eq_true_eq]
  have free (v : T.V) (hn : v ∉ E) : σ v = ω v := ite_eq_right hn
  have hbox : 2*T.dMax ≤ 4*R := by linarith [T.dMax_pos]
  have ha : T.dMax ≤ 2*R := by linarith [T.dMax_pos]
  have hex := quad_complete (T := T) hbox
  have cross : σ ∈ Garban.Cluster.crossing T.G C (side T (2*R) (west T (2*R)))
      (side T (2*R) (QuadDisk.east T (2*R))) ∨
      flipConfig σ ∈ Garban.Cluster.crossing T.G C
      (side T (2*R) (Escape T (2*R) (-1))) (side T (2*R) (Escape T (2*R) 1)) := by
    rw [← show 4*R/2 = 2*R by ring]
    exact or_iff_not_imp_left.mpr (fun h => hex (show σ ∈ (quad T hbox).Hᶜ from h))
  rcases cross with ⟨x,hx,y,hy,p,hp⟩ | ⟨x,hx,y,hy,p,hp⟩
  · have east' : x ∈ I 1 := by
      refine ⟨hx, le_of_not_gt ?_⟩
      intro h
      have hl : x ∈ low T R := ⟨hx, h⟩
      exact t.not_low hR hl ((black x (Or.inr hl)).mp (hp x p.start_mem_support).2)
    have good (z) (hz : z ∈ p.support) (he : z ∉ E) : z ∈ C ∧ ω z = true :=
      ⟨(hp z hz).1, (free z he).symm.trans (hp z hz).2⟩
    have hit : ∃ z ∈ p.support, z ∈ E := by
      by_contra! hn
      have hmem := t.black hR hy hx p.reverse (by
        simp only [Walk.support_reverse, List.mem_reverse]
        exact fun z hz => good z hz (hn z hz))
      rw [Walk.support_reverse, List.mem_reverse] at hmem
      exact hn b hmem (Or.inl t.there)
    obtain ⟨z,hz,he,hc⟩ := contact_at_erasure p east' hit good
    have hh := (black _ he).mp (hp _ hz).2
    exact ⟨z,he.resolve_right (fun hl => t.not_low hR hl hh), hc, hh⟩
  · exfalso
    have top : x ∈ I 2 := hx
    have good (z) (hz : z ∈ p.support) : z ∈ C ∧ σ z = false := by
      have h := (hp z hz).2
      exact ⟨(hp z hz).1, by simpa [flipConfig] using h⟩
    obtain ⟨z,hz,hz'⟩ := paths_meet ha H.left H.right.1 hy hx H.path p.reverse
      (fun _ h => (H.good _ h).1) (by
        simp only [Walk.support_reverse, List.mem_reverse]
        exact fun z hz => (hp z hz).1)
    rw [Walk.support_reverse, List.mem_reverse] at hz'
    obtain ⟨u,hu,he,hc⟩ := contact_at_erasure (H := H) (c := false) p top
      ⟨z,hz',Or.inl hz⟩ (fun w hw hn => ⟨(hp w hw).1, (free w hn).symm.trans (good w hw).2⟩)
    exact (by decide : true ≠ false) (((black u he).mpr hc).symm.trans (good u hu).2)

theorem switch_of_contacts (hR : 100*T.dMax ≤ R) (hv : v ∈ H.inner)
    (he : Contact D ω true H.traceᶜ (I 1) v)
    (hn : Contact D ω false H.traceᶜ (I 2) v)
    (hs : Contact D ω false Set.univ (I 4) v) : ω ∈ switchEvent D I true v := by
  let E := {z | Reaches D ω true H.traceᶜ (I 1) z}
  let N := {z | Reaches D ω false H.traceᶜ (I 2) z}
  let S := {z | Reaches D ω false Set.univ (I 4) z}
  have sep : Disjoint N S := by
    apply H.separates
    intro w hw b hb hw' hb'
    have ne {x y : T.V} (hx : x ∈ H.trace) (hy : ω y = false) : x ≠ y := by
      rintro rfl
      exact (by decide : true ≠ false) ((H.good _ hx).2.symm.trans hy)
    exact crosses T (by linarith [T.dMax_pos] : 20*T.dMax ≤ R) (Or.inl H.right) hw H.left hb
      (ne H.path.end_mem_support hw') (ne H.path.end_mem_support hb')
      (ne H.path.start_mem_support hw') (ne H.path.start_mem_support hb')
  have hE : Disjoint H.trace E := Set.disjoint_left.mpr fun _ h he => (Reaches.start he).2.1 h
  have hN : Disjoint H.trace N := Set.disjoint_left.mpr fun _ h hn => (Reaches.start hn).2.1 h
  have hS : Disjoint H.trace S := Set.disjoint_left.mpr fun _ h hs =>
    (by decide : true ≠ false) ((H.good _ h).2.symm.trans (Reaches.start hs).2.2)
  have hEN : Disjoint E N := Set.disjoint_left.mpr fun _ e n =>
    (by decide : true ≠ false) ((Reaches.start e).2.2.symm.trans (Reaches.start n).2.2)
  have hES : Disjoint E S := Set.disjoint_left.mpr fun _ e s =>
    (by decide : true ≠ false) ((Reaches.start e).2.2.symm.trans (Reaches.start s).2.2)
  let U : Fin 5 → Set T.V := ![H.after v hv.1, E, N, H.before v hv.1, S]
  have separate : Pairwise fun i j => Disjoint (U i) (U j) := by
    have h₁ := hE.mono_left (H.after_sub hv.1)
    have h₂ := hN.mono_left (H.after_sub hv.1)
    have h₃ := hS.mono_left (H.after_sub hv.1)
    have h₄ := (H.apart hv.1).symm
    have h₅ := (hE.mono_left (H.before_sub hv.1)).symm
    have h₆ := (hN.mono_left (H.before_sub hv.1)).symm
    have h₇ := hS.mono_left (H.before_sub hv.1)
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | assumption
      | apply Disjoint.symm; assumption
  have contact (i : Fin 5) : Contact D ω (word true i) (U i) (I i) v := by
    fin_cases i
    · exact (H.split hv).1
    · exact he.tails
    · exact hn.tails
    · exact (H.split hv).2
    · exact hs.tails
  have off (i : Fin 5) : v ∉ U i := by
    fin_cases i
    · exact fun h => h.1 rfl
    · exact Set.disjoint_left.mp hE hv.1
    · exact Set.disjoint_left.mp hN hv.1
    · exact fun h => h.1 rfl
    · exact Set.disjoint_left.mp hS hv.1
  choose l hl hsub using fun i => (contact i).arm (off i)
  exact ⟨l, (H.good _ hv.1).1, (H.good _ hv.1).2, hl, fun i j hij z hi hj =>
    Set.disjoint_left.mp (separate hij) (hsub i z hi) (hsub j z hj)⟩

theorem central (hR : 100*T.dMax ≤ R) (hv : ‖T.pos v‖ ≤ R) :
    v ∉ I 0 ∧ v ∉ I 1 ∧ v ∉ I 2 ∧ v ∉ I 3 := by
  have hp := T.dMax_pos
  have hx := abs_le.mp ((Complex.abs_re_le_norm _).trans hv)
  have hy := abs_le.mp ((Complex.abs_im_le_norm _).trans hv)
  have east' : v ∉ side T (2*R) (QuadDisk.east T (2*R)) := by
    intro h
    obtain ⟨_,u,hu,e⟩ := Finset.mem_filter.mp h
    unfold QuadDisk.east at hu
    linarith [edge_x (Or.inr e)]
  refine ⟨fun h => east' h.1, fun h => east' h.1, ?_, ?_⟩
  · intro h
    change v ∈ side T (2*R) (Escape T (2*R) 1) at h
    obtain ⟨_,u,hu,e⟩ := Finset.mem_filter.mp h
    linarith [(escape_end hu).2, edge_y (Or.inr e)]
  · intro h
    change v ∈ side T (2*R) (west T (2*R)) at h
    obtain ⟨_,u,hu,e⟩ := Finset.mem_filter.mp h
    unfold west at hu
    linarith [edge_x (Or.inr e)]

/-- A switch follows from the two probes and bottom access along the
interval they delimit. There is no assumption on the existence of a
disk above the path, on the order of the probes, or on a contact site. -/
theorem Tests.switch (t : Tests H a b) (hR : 100*T.dMax ≤ R)
    (middle : ∀ v, ∀ hv : v ∈ H.trace, b ∈ before H v hv → v ∈ before H a t.here →
      T.pos v ∈ X ∧ ‖T.pos v‖ ≤ R ∧ Contact D ω false Set.univ (I 4) v) :
    ω ∈ switchIn D I true X := by
  obtain ⟨v,hv,he,hn⟩ := t.common hR
  obtain ⟨hb,ha⟩ := t.locate hR hv he hn
  obtain ⟨hx,hd,hs⟩ := middle v hv hb ha
  obtain ⟨h₀,h₁,h₂,h₃⟩ := central hR hd
  have hi : v ∈ H.inner := ⟨hv, fun e => h₃ (e.symm ▸ H.left), fun e => h₀ (e.symm ▸ H.right)⟩
  exact ⟨v,hx,switch_of_contacts hR hi (he.resolve_left h₁) (hn.resolve_left h₂) hs⟩

end

end PercolationRSW.FiveQuad.Aim
