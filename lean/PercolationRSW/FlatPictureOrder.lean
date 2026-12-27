-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatPictureSplit

@[expose] public section

/-!
# Ordering exit edges by their actual boundary intersections

Any exit edge from a vertex off the stroke can be followed to the right
boundary without hitting the stroke. From there the vertical segment to
the appropriate corner is also clear. The two edge length errors occur
only when passing from the contacts to the requested vertex heights.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Strip

open Reroute
open Square (Split)

variable {T : PeriodicTriangulation} {D : Strip T}

namespace Attachments

variable (P : Attachments D) {l : List D.live} {U : Bool → Set ℂ}
  {w : D.live} {u v : T.V} {p : ℂ}

/-- An exit different from the tip is on the strict right side precisely
when its contact lies below the tip's contact. -/
theorem exit_side (hc : Crossing D.domain (l.map Subtype.val))
    (hw : (l.map Subtype.val).getLast? = some w.val)
    (cut : Split D.area (P.stroke l) D.bank U)
    (hu : u ∈ D.exitSites) (hne : u ≠ w.val) (s : Stub D u p) :
    T.pos u ∈ U true ↔ p.im < (P.point w).im := by
  have hi := (D.exit_live hu).2
  have hoff : u ∉ l.map Subtype.val :=
    fun h => hne (Option.some.inj ((hc.last _ h hu).symm.trans hw))
  let f : ℝ → ℂ := fun y => ⟨D.b,y⟩
  have hf : Continuous f := by
    have eq : f = fun y : ℝ => (D.b : ℂ) + (y : ℂ)*Complex.I := by
      funext y
      apply Complex.ext <;> simp [f]
    rw [eq]
    fun_prop
  have hp : f p.im = p := Complex.ext (s.exits hu).symm rfl
  have side (b : Bool) (I : Set ℝ) (hI : IsPreconnected I)
      (hsub : I ⊆ Set.Icc D.c D.d)
      (hbk : (if b then D.c else D.d) ∈ I)
      (hmem : p.im ∈ I) (hmiss : (P.point w).im ∉ I) :
      T.pos u ∈ U b := by
    have hA : f '' I ⊆ D.area := by
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨D.ab.le,le_rfl,hsub hy⟩
    have hclear : ∀ z ∈ f '' I, z ∉ P.stroke l := by
      rintro _ ⟨y,hy,rfl⟩ hz
      have eq : f y = P.point w := P.stroke_exit hc hw hz rfl
      exact hmiss (eq ▸ (show (f y).im ∈ I from hy))
    have hside : p ∈ U b :=
      cut.one_side (hI.image f hf.continuousOn) hA hclear
        ⟨_,hbk,rfl⟩ (cut.starts b).2 ⟨_,hmem,hp⟩
    exact cut.one_side (seg_connected (T.pos u) p) (fun _ hz => s.stays hz)
      (fun _ hz => P.clear s hi hoff hz) (last_mem _ _) hside (first_mem _ _)
  constructor
  · intro h
    rcases lt_trichotomy p.im (P.point w).im with hlt|heq|hgt
    · exact hlt
    · have e : p = P.point w := Complex.ext
        ((s.exits hu).trans ((P.stub w).exits (by
          obtain ⟨a,ha,he⟩ := hc.finish
          exact (Option.some.inj (he.symm.trans hw)) ▸ ha)).symm) heq
      exact (hne (s.unique (P.stub w) hi w.property.2 (last_mem _ _)
        (e.symm ▸ last_mem _ _))).elim
    exact (Set.disjoint_left.mp cut.disjoint h
      (side false (Set.Icc p.im D.d) isPreconnected_Icc
        (Set.Icc_subset_Icc s.wall.1.le le_rfl)
        ⟨s.wall.2.le,le_rfl⟩ ⟨le_rfl,s.wall.2.le⟩
        (fun hm => hgt.not_ge hm.1))).elim
  · intro h
    exact side true (Set.Icc D.c p.im) isPreconnected_Icc
      (Set.Icc_subset_Icc le_rfl s.wall.2.le)
      ⟨le_rfl,s.wall.1.le⟩ ⟨s.wall.1.le,le_rfl⟩
      (fun hm => h.not_ge hm.2)

private lemma im_bound {x y : ℂ} (h : ‖x-y‖ ≤ T.dMax) :
    -T.dMax ≤ x.im-y.im ∧ x.im-y.im ≤ T.dMax := by
  simpa only [Complex.sub_im] using abs_le.mp ((Complex.abs_im_le_norm _).trans h)

/-- Pass from exact side comparisons to an estimate valid for every
witness of every exit, including other witnesses at the tip itself. -/
theorem exit_order (hc : Crossing D.domain (l.map Subtype.val))
    (hw : (l.map Subtype.val).getLast? = some w.val)
    (cut : Split D.area (P.stroke l) D.bank U)
    (hu : u ∈ D.exitSites) (e : T.G.Adj u v)
    (hv : D.wall (T.pos v)) (hb : D.b < (T.pos v).re)
    {visible : Prop}
    (seen : visible ↔ T.pos u ∈ U true ∨ u ∈ l.map Subtype.val) :
    (visible → (T.pos v).im - (T.pos w.val).im ≤ 2*T.dMax) ∧
    (¬visible → -2*T.dMax ≤ (T.pos v).im - (T.pos w.val).im) := by
  by_cases he : u = w.val
  · subst u
    have h := im_bound (T.edge_dist_le_dMax e.symm)
    constructor <;> intro _ <;> linarith [T.dMax_pos,h.1,h.2]
  have hoff : u ∉ l.map Subtype.val :=
    fun h => he (Option.some.inj ((hc.last _ h hu).symm.trans hw))
  obtain ⟨p,s,hp⟩ := exit_contact hu e hv hb
  have side := P.exit_side hc hw cut hu he s
  have hvp := im_bound hp
  have htw := im_bound (P.stub w).near
  constructor
  · intro h
    have hlt := side.mp ((seen.mp h).resolve_right hoff)
    linarith [hvp.2,htw.1]
  · intro h
    have hle : (P.point w).im ≤ p.im :=
      le_of_not_gt (fun hlt => h (seen.mpr (Or.inl (side.mpr hlt))))
    linarith [hvp.1,htw.2]

end Attachments

end PercolationRSW.ArmSweep.Flat.Strip
