-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PlanarCrossings
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Piecewise

@[expose] public section

/-!
# A crosscut of the closed unit square

Poincaré–Miranda gives both separation and incidence. Extend the inverse
parameter of the arc by Tietze, prescribing 0 and 1 on the horizontal
edges. Any complementary component missing both vertical edges could be
collapsed onto the arc while preserving each face, contradicting
surjectivity. On each bank component, signed distance and the extended
parameter then detect every arc point on its frontier.
-/

set_option autoImplicit false

noncomputable section

namespace PercolationRSW.ArmSweep.Square.SlabSplit

open Set Metric
open scoped Classical

abbrev Q := unitInterval × unitInterval

/-- The two faces touched by the arc are the bottom and the top. -/
structure Crosscut (γ : unitInterval → Q) : Prop where
  cont : Continuous γ
  inj : Function.Injective γ
  sides : ∀ t, 0 < (γ t).1.val ∧ (γ t).1.val < 1
  bottom : ∀ t, (γ t).2 = 0 ↔ t = 0
  top : ∀ t, (γ t).2 = 1 ↔ t = 1

private theorem miranda {f g : Q → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hl : ∀ y, f (0,y) ≤ 0) (hr : ∀ y, 0 ≤ f (1,y))
    (hb : ∀ x, g (x,0) ≤ 0) (ht : ∀ x, 0 ≤ g (x,1)) :
    ∃ p, f p = 0 ∧ g p = 0 := by
  let c : ℝ → unitInterval := projIcc 0 1 zero_le_one
  let r : ℝ × ℝ → Q := fun p => (c p.1, c p.2)
  have hc : Continuous c := continuous_projIcc
  have h : Continuous r := (hc.comp continuous_fst).prodMk (hc.comp continuous_snd)
  have e₀ : c 0 = 0 := projIcc_left zero_le_one
  have e₁ : c 1 = 1 := projIcc_right zero_le_one
  obtain ⟨p,_,hp,hq⟩ := poincare_miranda_2d (f ∘ r) (g ∘ r)
    (hf.comp h).continuousOn (hg.comp h).continuousOn
    (fun y _ => by simpa only [Function.comp_apply,r,e₀] using hl (c y))
    (fun y _ => by simpa only [Function.comp_apply,r,e₁] using hr (c y))
    (fun x _ => by simpa only [Function.comp_apply,r,e₀] using hb (c x))
    (fun x _ => by simpa only [Function.comp_apply,r,e₁] using ht (c x))
  exact ⟨r p,hp,hq⟩

/-- A continuous map preserving each face of the square covers the square. -/
theorem onto_of_faces {f : Q → Q} (hf : Continuous f)
    (hl : ∀ y, (f (0,y)).1 = 0) (hr : ∀ y, (f (1,y)).1 = 1)
    (hb : ∀ x, (f (x,0)).2 = 0) (ht : ∀ x, (f (x,1)).2 = 1) :
    Function.Surjective f := by
  intro a
  obtain ⟨p,h,k⟩ := miranda
    (f := fun p => (f p).1.val - a.1.val) (g := fun p => (f p).2.val - a.2.val)
    (by fun_prop) (by fun_prop)
    (fun y => sub_nonpos.mpr (by rw [hl]; exact a.1.property.1))
    (fun y => sub_nonneg.mpr (by rw [hr]; exact a.1.property.2))
    (fun x => sub_nonpos.mpr (by rw [hb]; exact a.2.property.1))
    (fun x => sub_nonneg.mpr (by rw [ht]; exact a.2.property.2))
  exact ⟨p, Prod.ext (Subtype.ext (sub_eq_zero.mp h)) (Subtype.ext (sub_eq_zero.mp k))⟩

/-- Upper corners used as reference points for the two sides. -/
def bank (b : Bool) : Q := (if b then 1 else 0, 1)

def side (γ : unitInterval → Q) (b : Bool) : Set Q :=
  pathComponentIn (range γ)ᶜ (bank b)

namespace Crosscut

variable {γ : unitInterval → Q} (h : Crosscut γ)

include h

/-- An inverse parameter on the arc, with compatible horizontal boundary values. -/
theorem parameter :
    ∃ u : Q → unitInterval, Continuous u ∧ (∀ t, u (γ t) = t) ∧
      (∀ x, u (x,0) = 0) ∧ (∀ x, u (x,1) = 1) := by
  have he := h.cont.isClosedEmbedding h.inj
  obtain ⟨v,hv⟩ := ContinuousMap.exists_extension' he
    (⟨Subtype.val,continuous_subtypeVal⟩ : C(unitInterval, ℝ))
  have hv' (t : unitInterval) : v (γ t) = t.val := congrFun hv t
  let H : Set Q := {p | p.2 = 0} ∪ {p | p.2 = 1}
  have hH : IsClosed H := (isClosed_eq continuous_snd continuous_const).union
    (isClosed_eq continuous_snd continuous_const)
  let w : Q → ℝ := (range γ).piecewise v (fun p => p.2.val)
  have wγ (t) : w (γ t) = t.val := by
    rw [show w (γ t) = v (γ t) from piecewise_eq_of_mem _ _ _ (mem_range_self t),hv']
  have wH : EqOn w (fun p => p.2.val) H := by
    intro p hp
    by_cases a : p ∈ range γ
    · obtain ⟨t,rfl⟩ := a
      rw [wγ]
      change t.val = (γ t).2.val
      rcases hp with h₀|h₁
      · rw [show (γ t).2 = 0 from h₀, (h.bottom t).mp h₀]
      · rw [show (γ t).2 = 1 from h₁, (h.top t).mp h₁]
    exact piecewise_eq_of_notMem _ _ _ a
  have hw : ContinuousOn w (range γ ∪ H) := by
    apply (continuousOn_union_iff_of_isClosed he.isClosed_range hH).mpr
    exact ⟨v.continuous.continuousOn.congr (fun _ hp => piecewise_eq_of_mem _ _ _ hp),
      (continuous_subtypeVal.comp continuous_snd).continuousOn.congr wH⟩
  obtain ⟨f,hf⟩ := ContinuousMap.exists_restrict_eq (he.isClosed_range.union hH)
    ⟨_,continuousOn_iff_continuous_domRestrict.mp hw⟩
  have eq (p : Q) (hp : p ∈ range γ ∪ H) : f p = w p :=
    DFunLike.congr_fun hf ⟨p,hp⟩
  refine ⟨projIcc 0 1 zero_le_one ∘ f, continuous_projIcc.comp f.continuous, ?_, ?_, ?_⟩
  · intro t
    rw [Function.comp_apply,eq _ (Or.inl (mem_range_self t)), wγ,projIcc_val]
  · intro x
    have hx : (x,(0 : unitInterval)) ∈ H := Or.inl rfl
    rw [Function.comp_apply,eq _ (Or.inr hx),wH hx,projIcc_val]
  · intro x
    have hx : (x,(1 : unitInterval)) ∈ H := Or.inr rfl
    rw [Function.comp_apply,eq _ (Or.inr hx),wH hx,projIcc_val]

/-- Opposite vertical edges cannot be joined off the arc. -/
theorem separates (a b : unitInterval) :
    ¬ JoinedIn (range γ)ᶜ (0,a) (1,b) := by
  rintro ⟨p,hp⟩
  have hc := h.cont
  obtain ⟨⟨s,t⟩,hx,hy⟩ := miranda
    (f := fun z => (p z.1).1.val - (γ z.2).1.val)
    (g := fun z => (γ z.2).2.val - (p z.1).2.val)
    (by fun_prop) (by fun_prop)
    (fun t => sub_nonpos.mpr (by rw [p.source]; exact (γ t).1.property.1))
    (fun t => sub_nonneg.mpr (by rw [p.target]; exact (γ t).1.property.2))
    (fun s => sub_nonpos.mpr (by rw [(h.bottom 0).mpr rfl]; exact (p s).2.property.1))
    (fun s => sub_nonneg.mpr (by rw [(h.top 1).mpr rfl]; exact (p s).2.property.2))
  exact hp s ⟨t, Prod.ext (Subtype.ext (sub_eq_zero.mp hx).symm) (Subtype.ext (sub_eq_zero.mp hy))⟩

theorem edge (b : Bool) (y : unitInterval) : ((bank b).1,y) ∈ side γ b := by
  let f : unitInterval → Q := fun t => ((bank b).1,t)
  have hc : Continuous f := by unfold f; fun_prop
  have hcI : IsPathConnected unitInterval :=
    (convex_Icc (0 : ℝ) 1).isPathConnected ⟨0,le_rfl,zero_le_one⟩
  have j : JoinedIn univ (1 : unitInterval) y :=
    joinedIn_univ.mpr (hcI.joinedIn _ (1 : unitInterval).property _ y.property).joined_subtype
  refine (j.map hc.continuousOn).mono ?_
  rintro _ ⟨t,_,rfl⟩ ⟨s,he⟩
  have e := congrArg (fun p : Q => p.1.val) he
  cases b
  · exact (h.sides s).1.ne' e
  · exact (h.sides s).2.ne e

theorem starts (b : Bool) : bank b ∈ side γ b := h.edge b 1

theorem disjoint : Disjoint (side γ true) (side γ false) :=
  Set.disjoint_left.mpr fun _ hr hl => h.separates 1 1
    (JoinedIn.trans hl (JoinedIn.symm hr))

theorem opened (p : Q) : IsOpen (pathComponentIn (range γ)ᶜ p) := by
  let _ : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  exact (h.cont.isClosedEmbedding h.inj).isClosed_range.isOpen_compl.pathComponentIn p

theorem frontier_subset (p : Q) : frontier (pathComponentIn (range γ)ᶜ p) ⊆ range γ := by
  rw [(h.opened p).frontier_eq]
  rintro x ⟨hx,hn⟩
  by_contra hmiss
  obtain ⟨y,hy,hpy⟩ := mem_closure_iff.mp hx _ (h.opened x)
    (mem_pathComponentIn_self (show x ∈ (range γ)ᶜ from hmiss))
  exact hn (JoinedIn.trans hpy (JoinedIn.symm hy))

/-- A third component would allow a face-preserving map missing a point. -/
theorem cover : (range γ)ᶜ = side γ true ∪ side γ false := by
  apply Subset.antisymm _ (union_subset pathComponentIn_subset pathComponentIn_subset)
  intro p hp
  by_contra hn
  let A := pathComponentIn (range γ)ᶜ p
  have miss (b : Bool) (y : unitInterval) : ((bank b).1,y) ∉ A := by
    intro ha
    have j : p ∈ side γ b := JoinedIn.trans (h.edge b y) (JoinedIn.symm ha)
    exact hn (by cases b; exact Or.inr j; exact Or.inl j)
  obtain ⟨u,hu,inv,hb,ht⟩ := h.parameter
  let f := A.piecewise (γ ∘ u) id
  have hf : Continuous f := by
    refine continuous_piecewise ?_ (h.cont.comp hu).continuousOn continuous_id.continuousOn
    intro x hx
    obtain ⟨t,rfl⟩ := h.frontier_subset p hx
    rw [Function.comp_apply,inv,id_eq]
  have surj : Function.Surjective f := by
    apply onto_of_faces hf
    · intro y
      have a : ((0 : unitInterval),y) ∉ A := miss false y
      simp [f,a]
    · intro y
      have a : ((1 : unitInterval),y) ∉ A := miss true y
      simp [f,a]
    · intro x
      by_cases a : (x,(0 : unitInterval)) ∈ A
      · simp [f,a,hb,(h.bottom 0).mpr rfl]
      · simp [f,a]
    · intro x
      by_cases a : (x,(1 : unitInterval)) ∈ A
      · simp [f,a,ht,(h.top 1).mpr rfl]
      · simp [f,a]
  obtain ⟨x,hx⟩ := surj p
  by_cases a : x ∈ A
  · rw [show f x = γ (u x) from piecewise_eq_of_mem _ _ _ a] at hx
    exact hp ⟨_,hx⟩
  · rw [show f x = x from piecewise_eq_of_notMem _ _ _ a] at hx
    exact a (hx.symm ▸ mem_pathComponentIn_self hp)

end Crosscut

/-- Every separator of the two vertical edges has a frontier point on
every level of a continuous function joining the horizontal edges. -/
theorem frontier_level {S : Set Q}
    (hs : ((∀ y, (0,y) ∈ S) ∧ (∀ y, (1,y) ∉ S)) ∨
          ((∀ y, (0,y) ∉ S) ∧ (∀ y, (1,y) ∈ S)))
    {u : Q → unitInterval} (hu : Continuous u)
    (hb : ∀ x, u (x,0) = 0) (ht : ∀ x, u (x,1) = 1) (t : unitInterval) :
    ∃ p ∈ frontier S, u p = t := by
  have ne : S.Nonempty ∧ Sᶜ.Nonempty := by
    rcases hs with ⟨l,r⟩|⟨l,r⟩
    · exact ⟨⟨_,l 0⟩,⟨_,r 0⟩⟩
    · exact ⟨⟨_,r 0⟩,⟨_,l 0⟩⟩
  let f := fun p => infDist p S - infDist p Sᶜ
  let g := fun p => (u p).val - t.val
  have hf : Continuous f := (continuous_infDist_pt _).sub (continuous_infDist_pt _)
  have hg : Continuous g := by unfold g; fun_prop
  have neg {p} (hp : p ∈ S) : f p ≤ 0 := by
    exact sub_nonpos.mpr ((infDist_zero_of_mem hp).le.trans infDist_nonneg)
  have pos {p} (hp : p ∉ S) : 0 ≤ f p := by
    exact sub_nonneg.mpr ((infDist_zero_of_mem (show p ∈ Sᶜ from hp)).le.trans infDist_nonneg)
  have bot (x) : g (x,0) ≤ 0 := sub_nonpos.mpr (by rw [hb]; exact t.property.1)
  have top (x) : 0 ≤ g (x,1) := sub_nonneg.mpr (by rw [ht]; exact t.property.2)
  have ex : ∃ p, f p = 0 ∧ g p = 0 := by
    rcases hs with ⟨l,r⟩|⟨l,r⟩
    · exact miranda hf hg (fun y => neg (l y)) (fun y => pos (r y)) bot top
    · obtain ⟨p,hp,hq⟩ := miranda hf.neg hg
        (fun y => neg_nonpos.mpr (pos (l y))) (fun y => neg_nonneg.mpr (neg (r y))) bot top
      exact ⟨p, neg_eq_zero.mp hp, hq⟩
  obtain ⟨p,hp,hq⟩ := ex
  refine ⟨p,?_,Subtype.ext (sub_eq_zero.mp hq)⟩
  rw [frontier_eq_closure_inter_closure,mem_inter_iff,mem_closure_iff_infDist_zero ne.1,
    mem_closure_iff_infDist_zero ne.2]
  have he : infDist p S = infDist p Sᶜ := sub_eq_zero.mp hp
  by_cases h : p ∈ S
  · exact ⟨infDist_zero_of_mem h, he.symm.trans (infDist_zero_of_mem h)⟩
  · have hz := infDist_zero_of_mem (show p ∈ Sᶜ from h)
    exact ⟨he.trans hz,hz⟩

/-- Both sides have the full arc as their frontier, including the endpoints. -/
theorem Crosscut.frontier_side {γ : unitInterval → Q} (h : Crosscut γ) (b : Bool) :
    frontier (side γ b) = range γ := by
  refine Subset.antisymm (h.frontier_subset _) ?_
  rintro _ ⟨t,rfl⟩
  obtain ⟨u,hu,inv,hb,ht⟩ := h.parameter
  obtain ⟨p,hp,hq⟩ := frontier_level (S := side γ b) (by
    cases b
    · exact Or.inl ⟨h.edge false,fun y hy => Set.disjoint_left.mp h.disjoint (h.edge true y) hy⟩
    · exact Or.inr ⟨fun y hy => Set.disjoint_left.mp h.disjoint hy (h.edge false y),h.edge true⟩)
    hu hb ht t
  obtain ⟨s,rfl⟩ := h.frontier_subset _ hp
  rw [inv] at hq
  exact hq ▸ hp

/-- The two relatively open path components of the square minus a proper
arc, indexed by their upper corners, with their common frontier. -/
theorem Crosscut.split {γ : unitInterval → Q} (h : Crosscut γ) :
    (∀ b, IsOpen (side γ b)) ∧ (∀ b, IsPathConnected (side γ b)) ∧
    Disjoint (side γ true) (side γ false) ∧ (∀ b, bank b ∈ side γ b) ∧
    (range γ)ᶜ = side γ true ∪ side γ false ∧
    ∀ b, frontier (side γ b) = range γ :=
  ⟨fun b => h.opened (bank b),fun b =>
    isPathConnected_pathComponentIn (pathComponentIn_subset (h.starts b)),
    h.disjoint,h.starts,h.cover,h.frontier_side⟩

end PercolationRSW.ArmSweep.Square.SlabSplit
