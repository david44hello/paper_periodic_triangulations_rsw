-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairBarsBase
public import PercolationRSW.FlatSource

@[expose] public section

/-!
# End controls for the linked sets with both bars

The two bars leave the middle of the original paths unchanged. In a
mesh collar at either boundary the opposite bar is absent. Thus the
single-grid cap and clearance estimates apply even to the enlarged sets.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Grid.Both

open GuardAnnuli MeasureTheory
open ArmSeparation (Event)
open scoped Classical

variable {T : PeriodicTriangulation} {half : Bool} {a b h η s L : ℝ} {m na nb : ℕ}
  {p : unitInterval} {profile : ℝ → ℝ} {u v : Index m η} {i k : Fin m}
  {ω σ : T.V → Bool} {word : Fin m → Bool} {x : T.V}

variable {R : ℝ} {out : Bool}

theorem Valid.patch_info (r : Valid T R h η s L na)
    (hu : Admissible out R (thickness h R) u) (hx : x ∈ patch T out R u i) :
    Side R (thickness h R) (faces u i) (T.pos x) ∧
      η*(8*R)/5 ≤ level out R (T.pos x) ∧ level out R (T.pos x) ≤ 4*(η*(8*R))/5 := by
  have hs := patch_side r.sc r.small hu hx
  exact ⟨hs,patch_level r.size hs hx⟩

namespace Joined

variable (e : Joined T half a b h word u v ω)

theorem inner_touch (i : Fin m) : ∃ x ∈ e.outer.paths i, x ∈ (e.inner i).path := by
  obtain ⟨x,hx,hw⟩ := (e.inner i).touch
  exact ⟨x,List.mem_reverse.mp hx,hw⟩

theorem support (hx : x ∈ e.arm i) :
    x ∈ e.outer.paths i ∨ x ∈ patch T false a u i ∨ x ∈ patch T true b v i := by
  rcases hx with ho | hi
  · exact (e.outer.support ho).imp_right Or.inr
  · exact .inr (.inl ((e.inner i).support x hi))

include e in
/-- A contact in the original path locates this entire half-side in the domain. -/
theorem inner_side (ha : Valid T a h η s L na) {z : ℂ}
    (hz : Side a (thickness h a) (faces u i) z) : InDomain half z := by
  obtain ⟨w,hw,hw'⟩ := e.inner_touch i
  have hs := (ha.patch_info (e.inside.admissible ha.sc) ((e.inner i).support w hw')).1
  exact fun hh => (hs.half hz ha.size.tp).mp (e.pair.domain i w hw hh)

include e in
theorem outer_side (hb : Valid T b h η s L nb) {z : ℂ}
    (hz : Side b (thickness h b) (faces v i) z) : InDomain half z := by
  obtain ⟨w,hw,hw'⟩ := (e.outer.bar i).touch
  have hs := (hb.patch_info (e.outer.onGrid.admissible hb.sc) ((e.outer.bar i).support w hw')).1
  exact fun hh => (hs.half hz hb.size.tp).mp (e.pair.domain i w hw hh)

def innerAttachment : Attachment T false a (thickness h a) word (fun _ _ _ => True) u ω :=
  ⟨rev (T := T) e.outer.paths,e.z,e.inside,
    fun i x hx => e.outer.paint i x (List.mem_reverse.mp hx),trivial,e.inner⟩

theorem near_inner (ha : Valid T a h η s L na) (hb : Valid T b h η s L nb)
    (hab : 4*a ≤ b) (hx : x ∈ e.arm i) (hl : -T.dMax < level false a (T.pos x)) :
    x ∈ e.innerAttachment.arm i := by
  rcases hx with ho | hi
  · rcases e.outer.support ho with hw | hp
    · exact .inl (List.mem_reverse.mpr hw)
    · have hu := (hb.patch_info (e.outer.onGrid.admissible hb.sc) hp).2.1
      simp only [level,sign,Bool.false_eq_true,↓reduceIte] at hl hu
      linarith [ha.size.mesh,ha.size.small,T.dMax_pos,mul_pos hb.sc.pos hb.sc.M_pos]
  · exact .inr hi

theorem near_outer (ha : Valid T a h η s L na) (hab : 4*a ≤ b)
    (hx : x ∈ e.arm i) (hl : -T.dMax < level true b (T.pos x)) :
    x ∈ e.outer.arm i := by
  rcases hx with ho | hi
  · exact ho
  · have hu := (ha.patch_info (e.inside.admissible ha.sc) ((e.inner i).support x hi)).2.1
    simp only [level,sign,Bool.false_eq_true,↓reduceIte] at hl hu
    linarith [ha.size.mesh,ha.size.small,T.dMax_pos,mul_pos ha.sc.pos ha.sc.M_pos]

theorem inner_cap (ha : Valid T a h η s L na) (hb : Valid T b h η s L nb)
    (hab : 4*a ≤ b) (hx : x ∈ e.arm i) (hl : -T.dMax < level false a (T.pos x)) :
    Side a (thickness h a) (faces u i) (T.pos x) ∧
      ‖(faces u i).view false a (T.pos x) - rounded a u i‖ ≤ 3*rad η (8*a) (3/4) :=
  e.innerAttachment.cap ha.sc ha.small (e.near_inner ha hb hab hx hl) hl

theorem outer_cap (ha : Valid T a h η s L na) (hb : Valid T b h η s L nb)
    (hab : 4*a ≤ b) (hx : x ∈ e.arm i) (hl : -T.dMax < level true b (T.pos x)) :
    Side b (thickness h b) (faces v i) (T.pos x) ∧
      ‖(faces v i).view true b (T.pos x) - rounded b v i‖ ≤ 3*rad η (8*b) (3/4) :=
  e.outer.cap hb.sc hb.small (e.near_outer ha hab hx hl) hl

theorem bounds (ha : Valid T a h η s L na) (hb : Valid T b h η s L nb)
    (hab : 4*a ≤ b) (hx : x ∈ e.arm i) :
    level false a (T.pos x) ≤ η*(8*a) + T.dMax ∧
      level true b (T.pos x) ≤ η*(8*b) + T.dMax := by
  constructor
  · rcases lt_or_ge (-T.dMax) (level false a (T.pos x)) with hl | hl
    · exact e.innerAttachment.bound ha.sc ha.size ha.small (e.near_inner ha hb hab hx hl)
    · linarith [T.dMax_pos,mul_pos ha.sc.pos ha.sc.M_pos]
  · rcases lt_or_ge (-T.dMax) (level true b (T.pos x)) with hl | hl
    · exact e.outer.bound hb.sc hb.size hb.small (e.near_outer ha hab hx hl)
    · linarith [T.dMax_pos,mul_pos hb.sc.pos hb.sc.M_pos]

theorem middle (ha : Valid T a h η s L na) (hb : Valid T b h η s L nb)
    (hl : level false a (T.pos x) < η*(8*a)/5) (hr : level true b (T.pos x) < η*(8*b)/5) :
    x ∈ e.arm i ↔ x ∈ e.outer.paths i := by
  refine ⟨fun hx => (e.support hx).resolve_right ?_,fun hx => Or.inl (Or.inl hx)⟩
  rintro (hi | ho)
  · exact hl.not_ge (ha.patch_info (e.inside.admissible ha.sc) hi).2.1
  · exact hr.not_ge (hb.patch_info (e.outer.onGrid.admissible hb.sc) ho).2.1

private theorem patch_incident (hx : x ∈ patch T out R u i) : ∃ w, T.G.Adj x w :=
  Square.incident_of_ball (T := (faces u i).moved out R T) (Finset.mem_filter.mp hx).1

theorem mem_band (ha : Valid T a h η s L na) (hb : Valid T b h η s L nb)
    (hab : 4*a ≤ b) (hx : x ∈ e.arm i) : x ∈ band T a b := by
  obtain ⟨hi,ho⟩ := e.bounds ha hb hab hx
  simp only [level,sign,Bool.false_eq_true,↓reduceIte] at hi ho
  have hs : η ≤ 1/100 := ha.sc.small.le.trans (by norm_num)
  have hl : 3*a/4 ≤ box (T.pos x) := by
    linarith [ha.size.mesh,ha.size.small,ha.size.rp,mul_le_mul_of_nonneg_right hs ha.size.rp.le]
  have hu : box (T.pos x) ≤ 5*b/4 := by
    linarith [hb.size.mesh,hb.size.small,hb.size.rp,mul_le_mul_of_nonneg_right hs hb.size.rp.le]
  have adj : ∃ w, T.G.Adj x w :=
    (e.support hx).elim (fun hw => e.outer.onGrid.adjacent hw)
      (fun hp => hp.elim patch_incident patch_incident)
  obtain ⟨w,hw⟩ := adj
  refine Finset.mem_filter.mpr ⟨T.mem_ballVertsFinset_of_adj _ _ hw ?_,hl,hu⟩
  rw [sub_zero]
  obtain ⟨hx,hy⟩ := max_le_iff.mp hu
  linarith [Complex.norm_le_abs_re_add_abs_im (T.pos x)]

/-- Both bar lists and their contact vertices survive a recolouring that
preserves the colour of the linked sets. -/
theorem transfer (he : ∀ i, ∀ x ∈ e.arm i, σ x = word i) :
    σ ∈ joined T half a b h word u v := by
  let outer : Attachment T true b (thickness h b) word (keep T half a h u) v σ :=
    { e.outer with
      paint := fun i x hx => he i x (.inl (.inl hx))
      bar := fun i => { e.outer.bar i with color := fun x hx => he i x (.inl (.inr hx)) } }
  exact ⟨⟨outer,e.z,e.inside,fun i =>
    { e.inner i with color := fun x hx => he i x (.inr hx) },e.separate⟩⟩

end Joined

theorem joined_dep (ha : Valid T a h η s L na) (hb : Valid T b h η s L nb) (hab : 4*a ≤ b) :
    DependsOnFinset (joined T half a b h word u v) (band T a b) := by
  have transport {ω σ : T.V → Bool} (he : ∀ x ∈ band T a b, ω x = σ x)
      (hw : ω ∈ joined T half a b h word u v) : σ ∈ joined T half a b h word u v := by
    obtain ⟨e⟩ := hw
    exact e.transfer fun i x hx => (he _ (e.mem_band ha hb hab hx)).symm.trans (e.color i x hx)
  intro ω σ he
  exact ⟨transport he,transport fun x hx => (he x hx).symm⟩

end PercolationRSW.ArmSweep.Flat.Grid.Both
