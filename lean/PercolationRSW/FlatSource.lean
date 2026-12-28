-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatPair
public import PercolationRSW.ArmBlockOrder

@[expose] public section

/-!
# Applying the two-end trial to an ordered source

The original event retains a possible ordered continuation outside its
collar. Its restriction gives the colour slots and disjoint paths, with
no assertion about how their angular order changes during restriction.
The final paired windows form a finite event in the intervening band.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat

open GuardAnnuli PeriodicTriangulation

variable {T : PeriodicTriangulation} {half : Bool} {a b r R h η δ : ℝ}
  {ω σ : T.V → Bool} {p : unitInterval} {m : ℕ} {word : Fin m → Bool}
  {u : Fin m → List T.V} {f g : Fin m → Face} {z y : Fin m → ℂ}

def source (T : PeriodicTriangulation) (half : Bool) {m : ℕ} (word : Fin m → Bool)
    (r R : ℝ) : ArmSeparation.Event T :=
  if half then Annular.block 0 (halfPlaneArmEvent T 0 word 0) r R
  else Annular.block 0 (armEvent T word 0) r R

theorem source_unordered (hr : 4*T.dMax ≤ r) (hR : 2*r ≤ R) :
    source T half word r R ⊆ unorderedArmEvent T {z | InDomain half z} word 0 r R := by
  cases half
  · simpa [source,InDomain] using
      (Annular.block_bulk_subset (x := 0) (word := word) hr hR)
  · simpa [source,InDomain,rotHalfPlane] using
      (Annular.block_halfPlane_subset (φ := 0) (x := 0) (word := word) hr hR)

private theorem link_dist {v w : T.V} (e : v = w ∨ T.G.Adj v w) :
    ‖T.pos w‖ ≤ ‖T.pos v‖ + T.dMax ∧ ‖T.pos v‖ ≤ ‖T.pos w‖ + T.dMax := by
  rcases e with rfl|e
  · constructor <;> linarith [T.dMax_pos]
  · have h := abs_le.mp ((abs_norm_sub_norm_le _ _).trans (T.edge_dist_le_dMax e))
    constructor <;> linarith

theorem unordered_span (hr : 4*T.dMax ≤ r) (ha : 32*r ≤ a) (hb : 32*b ≤ R)
    (hab : 4*a ≤ b)
    (hω : ω ∈ unorderedArmEvent T {z | InDomain half z} word 0 r R) :
    ∃ l, Span T half a b ω word l := by
  obtain ⟨l,hl,hd⟩ := hω
  refine ⟨l,⟨⟨fun i => (hl i).choose_spec.1,fun i j hij _ => hd i j hij _⟩,
    fun i => (hl i).choose_spec.2.1,fun i v hv => ((hl i).choose_spec.2.2.1 v hv).1,
    fun i v hv => ((hl i).choose_spec.2.2.1 v hv).2,?_,?_⟩⟩
  · intro i
    obtain ⟨hn,_,_,_,_,⟨v,e,hv⟩,_⟩ := hl i
    rw [sub_zero] at hv
    have hp := (link_dist e).1
    have hne : l i ≠ [] := List.ne_nil_of_length_pos (by omega)
    refine ⟨(l i)[0],by rw [List.head?_eq_some_head hne,List.head_eq_getElem]; rfl,?_⟩
    have h : box (T.pos (l i)[0]) ≤ ‖T.pos (l i)[0]‖ :=
      max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
    linarith [T.dMax_pos]
  · intro i
    obtain ⟨hn,_,_,_,_,_,⟨v,e,hv⟩⟩ := hl i
    rw [sub_zero] at hv
    have hp := (link_dist e).2
    let x := T.pos (l i)[(l i).length-1]
    refine ⟨_,List.getElem_mem (l := l i) (n := (l i).length-1) (by omega),?_⟩
    change b ≤ box x
    change ‖T.pos v‖ ≤ ‖x‖ + T.dMax at hp
    have hx : ‖x‖ ≤ 2*box x :=
      (Complex.norm_le_abs_re_add_abs_im x).trans
        (by unfold box; linarith [le_max_left |x.re| |x.im|,le_max_right |x.re| |x.im|])
    linarith [T.dMax_pos]

theorem paired_subset (hr : 4*T.dMax ≤ r) (ha : 32*r ≤ a) (hb : 32*b ≤ R)
    (hab : 4*a ≤ b) (he : 0 < η) (hsmall : rad η (8*b) (3/4) ≤ b/4)
    (inner : Test T p false a h η δ) (outer : Test T p true b h η δ) :
    source T half word r R ∩ (inner.event ∩ outer.event) ⊆ paired T half a b h η word := by
  rintro ω ⟨hω,hi,ho⟩
  obtain ⟨_,hspan⟩ := unordered_span hr ha hb hab
    (source_unordered hr (by linarith [T.dMax_pos]) hω)
  exact test_pair inner outer hab he hsmall hi ho hspan

def band (T : PeriodicTriangulation) (a b : ℝ) :=
  (T.ballVertsFinset 0 (5*b/2)).filter fun v =>
    3*a/4 ≤ box (T.pos v) ∧ box (T.pos v) ≤ 5*b/4

theorem Pair.support (h' : Pair T half a b h η ω word u f g z y)
    (sa : Size T a (thickness h a)) (sb : Size T b (thickness h b)) (he : η ≤ 1/100)
    (i) (v) (hv : v ∈ u i) : v ∈ band T a b := by
  have hi := (h'.inside.window i).bound v (List.mem_reverse.mpr hv)
  have ho := (h'.outside.window i).bound v hv
  simp only [level,sign,Bool.false_eq_true,↓reduceIte] at hi ho
  have hl : 3*a/4 ≤ box (T.pos v) := by
    linarith [sa.mesh,sa.small,sa.rp,mul_le_mul_of_nonneg_right he sa.rp.le]
  have hu : box (T.pos v) ≤ 5*b/4 := by
    linarith [sb.mesh,sb.small,sb.rp,mul_le_mul_of_nonneg_right he sb.rp.le]
  have len : 2 ≤ (u i).length := by
    obtain ⟨_,hp,_,_,hn,_⟩ := (h'.outside.window i).suffix
    exact hn.trans hp.length_le
  have adj : ∃ w, T.G.Adj v w := by
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hv
    cases k with
    | zero => exact ⟨_,h'.outside.walk i 0 (by omega)⟩
    | succ k => exact ⟨_,(h'.outside.walk i k hk).symm⟩
  obtain ⟨w,hw⟩ := adj
  refine Finset.mem_filter.mpr ⟨T.mem_ballVertsFinset_of_adj _ _ hw ?_,hl,hu⟩
  rw [sub_zero]
  obtain ⟨hx,hy⟩ := max_le_iff.mp hu
  linarith [Complex.norm_le_abs_re_add_abs_im (T.pos v)]

theorem paired_dep (sa : Size T a (thickness h a)) (sb : Size T b (thickness h b))
    (he : η ≤ 1/100) :
    DependsOnFinset (paired T half a b h η word) (band T a b) := by
  have transfer {ω σ : T.V → Bool} (e : ∀ v ∈ band T a b, ω v = σ v)
      (h' : ω ∈ paired T half a b h η word) : σ ∈ paired T half a b h η word := by
    obtain ⟨u,f,g,z,y,hu⟩ := h'
    exact ⟨u,f,g,z,y,{hu with color := fun i v hv =>
      (e _ (hu.support sa sb he i v hv)).symm.trans (hu.color i v hv)}⟩
  intro ω σ e
  exact ⟨transfer e,transfer fun v hv => (e v hv).symm⟩

end PercolationRSW.ArmSweep.Flat
