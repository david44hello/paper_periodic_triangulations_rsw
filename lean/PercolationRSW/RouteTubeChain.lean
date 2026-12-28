-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RouteTubeBar

@[expose] public section

/-!
# Crossings along a finite sequence of centers

Keep the two actual lists at a center. Thus even two independently
extracted chains meet when their end centers agree. All vertices, including
the outer ends of the side contacts, are incident to edges and lie in the
fivefold disks.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Grid.RouteTube

open RadialArm (Chain)
open MeasureTheory

variable {T : PeriodicTriangulation} {c : Bool} {ω : T.V → Bool}
  {b a d s L : ℝ} {x y : ℂ} {N : ℕ} {f : ℕ → ℂ}
  {p : unitInterval} {profile : ℝ → ℝ}

private structure Span (T : PeriodicTriangulation) (ω : T.V → Bool) (c : Bool)
    (x : ℂ) (a d : ℝ) (A D : Set ℂ) where
  path : List T.V
  len : 2 ≤ path.length
  walk : IsVertexWalk T.G path
  color : ∀ v ∈ path, ω v = c
  inside : ∀ j : ℕ, 0 < j → ∀ hj : j+1 < path.length, T.pos path[j] ∈ rotatedRect 0 x a d
  first : ∃ z ∈ closedSeg (T.pos path[0]) (T.pos path[1]), z ∈ A
  last : ∃ z ∈ closedSeg (T.pos path[path.length-2]) (T.pos path[path.length-1]), z ∈ D

private theorem Span.near {A D : Set ℂ} (h : Span T ω c x a d A D)
    (hA : A ⊆ rotatedRect 0 x a d) (hD : D ⊆ rotatedRect 0 x a d)
    (hb : T.dMax ≤ b) (he : a+d = 5*b) (v : T.V) (hv : v ∈ h.path) :
    (∃ w, T.G.Adj v w) ∧ ‖T.pos v - x‖ ≤ 5*b := by
  have hn := h.len
  have hd := T.dMax_pos
  have aux {z : ℂ} {u : T.V} (hz : z ∈ rotatedRect 0 x a d)
      (hu : ‖T.pos u - z‖ ≤ T.dMax) : ‖T.pos u - x‖ ≤ 5*b := by
    have htri := norm_add_le (T.pos u-z) (z-x)
    rw [sub_add_sub_cancel] at htri
    linarith [rotatedRect_norm_le hz]
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hv
  by_cases hj' : j+1 < h.path.length
  · have hstep := h.walk j hj'
    refine ⟨⟨_,hstep⟩,?_⟩
    by_cases h0 : j = 0
    · subst j
      obtain ⟨z,hz,hz'⟩ := h.first
      exact aux (hA hz') (Annular.edge_near hstep hz).1
    exact aux (h.inside j (by omega) hj') (by rw [sub_self,norm_zero]; exact hd.le)
  rw [show h.path[j] = h.path[h.path.length-1] by congr 1; omega]
  have hstep := h.walk (h.path.length-2) (by omega)
  simp only [show h.path.length-2+1 = h.path.length-1 by omega] at hstep
  obtain ⟨z,hz,hz'⟩ := h.last
  exact ⟨⟨_,hstep.symm⟩,aux (hD hz') (Annular.edge_near hstep hz).2⟩

private structure Cross (T : PeriodicTriangulation) (ω : T.V → Bool) (c : Bool)
    (x : ℂ) (b : ℝ) where
  h : Span T ω c x (4*b) b (rectLeftSide 0 x (4*b) b) (rectRightSide 0 x (4*b) b)
  v : Span T ω c x b (4*b) (rectBottomSide 0 x b (4*b)) (rectTopSide 0 x b (4*b))

private theorem cross_of_plus (h : ω ∈ RadialArm.Chain.plus T c x b) :
    Nonempty (Cross T ω c x b) := by
  obtain ⟨⟨l,n,w,r,j,e,f⟩,k,m,v,t,a,g,d⟩ := h
  exact ⟨⟨⟨l,n,w,r,j,e,f⟩,⟨k,m,v,t,a,g,d⟩⟩⟩

namespace Cross

private def body (C : Cross T ω c x b) : Set T.V :=
  {z | z ∈ C.h.path} ∪ {z | z ∈ C.v.path}

private theorem meet (C : Cross T ω c x b) (D : Cross T ω c y b) (h : ‖x-y‖ ≤ b) :
    ∃ z ∈ C.h.path, z ∈ D.v.path := by
  have hb := (norm_nonneg _).trans h
  have hx := abs_le.mp ((Complex.abs_re_le_norm _).trans h)
  have hy := abs_le.mp ((Complex.abs_im_le_norm _).trans h)
  rw [Complex.sub_re] at hx
  rw [Complex.sub_im] at hy
  exact overlapping_rect_crossings_share_vertex T 0
    (x₁ := x) (x₂ := y) (c₁ := c) (c₂ := c) (ω₁ := ω) (ω₂ := ω)
    (by positivity : 0 ≤ 4*b) hb hb (by positivity : 0 ≤ 4*b)
    (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    C.h.len C.h.walk C.h.inside C.h.first C.h.last
    D.v.len D.v.walk D.v.inside D.v.first D.v.last

private theorem linked (C : Cross T ω c x b) (hb : 0 ≤ b) : Annular.Linked T C.body :=
  (Annular.Linked.list C.h.walk).union (Annular.Linked.list C.v.walk)
    (C.meet C (by simpa using hb))

private theorem info (C : Cross T ω c x b) (hb : T.dMax ≤ b) (z : T.V) (hz : z ∈ C.body) :
    ω z = c ∧ (∃ w, T.G.Adj z w) ∧ ‖T.pos z - x‖ ≤ 5*b := by
  have h : 0 ≤ 4*b/2 := by linarith [T.dMax_pos]
  rcases hz with hz|hz
  · exact ⟨C.h.color _ hz,C.h.near
      (fun _ e => ⟨by rw [e.1,abs_neg,abs_of_nonneg h],e.2⟩)
      (fun _ e => ⟨by rw [e.1,abs_of_nonneg h],e.2⟩) hb (by ring) z hz⟩
  · exact ⟨C.v.color _ hz,C.v.near
      (fun _ e => ⟨e.1,by rw [e.2,abs_neg,abs_of_nonneg h]⟩)
      (fun _ e => ⟨e.1,by rw [e.2,abs_of_nonneg h]⟩) hb (by ring) z hz⟩

end Cross

/-- All crosses along a finite chain. -/
def along (T : PeriodicTriangulation) (c : Bool) (b : ℝ) (f : ℕ → ℂ) (N : ℕ) :
    ArmSeparation.Event T := {ω | ∀ j ≤ N, ω ∈ RadialArm.Chain.plus T c (f j) b}

private theorem chain (hb : T.dMax ≤ b) (hstep : ∀ j < N, ‖f (j+1) - f j‖ ≤ b)
    (h : ω ∈ along T c b f N) :
    ∃ S : Set T.V, Annular.Linked T S ∧
      (∀ z ∈ S, ω z = c ∧ (∃ w, T.G.Adj z w) ∧ ∃ j ≤ N, ‖T.pos z - f j‖ ≤ 5*b) ∧
      ∀ j ≤ N, ∃ C : Cross T ω c (f j) b, C.body ⊆ S := by
  have hb' := T.dMax_nonneg.trans hb
  induction N with
  | zero =>
    obtain ⟨C⟩ := cross_of_plus (h 0 le_rfl)
    refine ⟨C.body,C.linked hb',?_,?_⟩
    · intro z hz
      obtain ⟨hc,he,hd⟩ := C.info hb z hz
      exact ⟨hc,he,0,le_rfl,hd⟩
    · intro j hj
      obtain rfl := Nat.eq_zero_of_le_zero hj
      exact ⟨C,Set.Subset.rfl⟩
  | succ N ih =>
    obtain ⟨S,hS,hs,hc⟩ := ih (fun j hj => hstep j (by omega)) (fun j hj => h j (by omega))
    obtain ⟨C⟩ := cross_of_plus (h (N+1) le_rfl)
    obtain ⟨D,hD⟩ := hc N le_rfl
    obtain ⟨v,hv,hv'⟩ := C.meet D (hstep N (by omega))
    refine ⟨S ∪ C.body,hS.union (C.linked hb') ⟨v,hD (Or.inr hv'),Or.inl hv⟩,?_,?_⟩
    · rintro z (hz|hz)
      · obtain ⟨hr,he,j,hj,hd⟩ := hs z hz
        exact ⟨hr,he,j,by omega,hd⟩
      · obtain ⟨hr,he,hd⟩ := C.info hb z hz
        exact ⟨hr,he,N+1,le_rfl,hd⟩
    · intro j hj
      rcases eq_or_lt_of_le hj with rfl|hj'
      · exact ⟨C,Set.subset_union_right⟩
      obtain ⟨E,hE⟩ := hc j (by omega)
      exact ⟨E,hE.trans Set.subset_union_left⟩

/-- The sets obtained along a sampled curve retain both endpoint disks. -/
structure Trace (T : PeriodicTriangulation) (ω : T.V → Bool) (c : Bool) (b : ℝ)
    (f : ℕ → ℂ) (N : ℕ) (S : Set T.V) : Prop where
  linked : Annular.Linked T S
  info : ∀ z ∈ S, ω z = c ∧ (∃ w, T.G.Adj z w) ∧ ∃ j ≤ N, ‖T.pos z - f j‖ ≤ 5*b
  first : ∃ z ∈ S, ‖T.pos z - f 0‖ ≤ 5*b
  last : ∃ z ∈ S, ‖T.pos z - f N‖ ≤ 5*b

private theorem trace_of_chain {S : Set T.V} (hb : T.dMax ≤ b) (hS : Annular.Linked T S)
    (hs : ∀ z ∈ S, ω z = c ∧ (∃ w, T.G.Adj z w) ∧ ∃ j ≤ N, ‖T.pos z - f j‖ ≤ 5*b)
    (hc : ∀ j ≤ N, ∃ C : Cross T ω c (f j) b, C.body ⊆ S) :
    Trace T ω c b f N S := by
  have at_center (j : ℕ) (hj : j ≤ N) : ∃ z ∈ S, ‖T.pos z - f j‖ ≤ 5*b := by
    obtain ⟨C,hC⟩ := hc j hj
    obtain ⟨v,hv,_⟩ := C.meet C (by simpa using T.dMax_nonneg.trans hb)
    exact ⟨v,hC (Or.inl hv),(C.info hb v (Or.inl hv)).2.2⟩
  exact ⟨hS,hs,at_center 0 (by omega),at_center N le_rfl⟩

/-- The two traces meet even if the endpoint crosses are chosen independently. -/
theorem joined {g : ℕ → ℂ} {M : ℕ} (hb : T.dMax ≤ b)
    (hf : ∀ j < N, ‖f (j+1) - f j‖ ≤ b) (hg : ∀ j < M, ‖g (j+1) - g j‖ ≤ b)
    (he : ‖f N - g 0‖ ≤ b) (h : ω ∈ along T c b f N ∩ along T c b g M) :
    ∃ P Q : Set T.V, Trace T ω c b f N P ∧ Trace T ω c b g M Q ∧ ∃ v ∈ P, v ∈ Q := by
  obtain ⟨P,hP,hp,hc⟩ := chain hb hf h.1
  obtain ⟨Q,hQ,hq,hd⟩ := chain hb hg h.2
  obtain ⟨C,hC⟩ := hc N le_rfl
  obtain ⟨D,hD⟩ := hd 0 (by omega)
  obtain ⟨v,hv,hv'⟩ := C.meet D he
  exact ⟨P,Q,trace_of_chain hb hP hp hc,trace_of_chain hb hQ hq hd,
    v,hC (Or.inl hv),hD (Or.inr hv')⟩

theorem mesh (hR : HasUniformEuclideanRSW T p s L profile) (hs : s ≤ b) : T.dMax ≤ b := by
  have hΛ : 0 ≤ T.dLambda := by unfold PeriodicTriangulation.dLambda; positivity
  linarith [hR.1,T.dMax_pos]

/-- The cost depends only on the number of crosses and the aspect-four price. -/
theorem along_bound (hR : HasUniformEuclideanRSW T p s L profile) (hs : s ≤ b)
    (hL : 4*b ≤ L) (c : Bool) (f : ℕ → ℂ) (N : ℕ) :
    Annular.Bound p c (along T c b f N) ((profile 4 * profile 4) ^ (N+1)) := by
  have hb := T.dMax_nonneg.trans (mesh hR hs)
  apply RadialArm.Chain.all_bound
  intro j _
  have h := fun θ => hR.2.2 4 b θ (f j) (by norm_num) hs (by linarith) (by linarith) hL
  refine RadialArm.Chain.plus_bound hb (hR.2.1 4 (by norm_num)).1.le ?_ ?_
  · cases c
    · exact (h 0).2.2.1
    · exact (h 0).1
  · cases c
    · change profile 4 ≤ (T.percMeasure p).real (vertWhiteCross T 0 (f j) b (4*b))
      rw [← flipConfig_preimage_vertBlackCross,vertBlackCross_eq_horizBlackCross_rot,
        flipConfig_preimage_horizBlackCross]
      exact (h _).2.2.1
    · change profile 4 ≤ (T.percMeasure p).real (vertBlackCross T 0 (f j) b (4*b))
      rw [vertBlackCross_eq_horizBlackCross_rot]
      exact (h _).1

end PercolationRSW.ArmSweep.Flat.Grid.RouteTube
