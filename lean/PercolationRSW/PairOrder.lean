-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SlabSplitChart

@[expose] public section

/-!
# Order of two crossings of an upper half-annulus

The inner and outer rims are the horizontal sides of the square chart.
Extend one crossing along those sides to make a left-to-right crossing.
The only possible intersections with the extensions are additional rim
contacts of the other crossing. We allow these contacts and control their
order explicitly. Neither simplicity nor transversality is required.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.PairOrder

open Set GuardAnnuli Square.SlabSplit

variable {r R : ℝ} {A B : Set ℂ} {x y : ℂ}

/-- A right-to-left coordinate, increasing counterclockwise in the upper half-plane. -/
def rank (z : ℂ) : ℝ := -(z.re / width z)

def rim (r : ℝ) (A : Set ℂ) : Set ℂ := {z | z ∈ A ∧ 0 ≤ z.im ∧ box z = r}

def Before (r : ℝ) (A B : Set ℂ) : Prop :=
  ∀ x ∈ rim r A, ∀ y ∈ rim r B, rank x < rank y

def Pass (r R : ℝ) (A : Set ℂ) : Prop :=
  ∃ x y, box x = r ∧ box y = R ∧ JoinedIn (A ∩ band r R) x y

/-- Select a traversal of the closed band, discarding all excursions before
the final inner visit preceding the first outer visit. -/
theorem Pass.of_joined (hr : r < R) (hA : ∀ z ∈ A, 0 ≤ z.im)
    (hx : box x = r) (hy : box y = R) (hj : JoinedIn A x y) : Pass r R A := by
  let p := hj.somePath.extend
  let f := box ∘ p
  have hp : Continuous p := hj.somePath.continuous_extend
  have hf : Continuous f := (show Continuous box by unfold box; fun_prop).comp hp
  have h₀ : f 0 = r := by simp [f,p,hx]
  have h₁ : f 1 = R := by simp [f,p,hy]
  have compact (b a : ℝ) : IsCompact (Icc 0 b ∩ {s | f s = a}) :=
    isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨b,⟨hb,hb'⟩,least⟩ := (compact 1 R).exists_isLeast
    ⟨1,⟨zero_le_one,le_rfl⟩,h₁⟩
  obtain ⟨a,⟨ha,ha'⟩,last⟩ := (compact b r).exists_isGreatest
    ⟨0,⟨le_rfl,hb.1⟩,h₀⟩
  change f a = r at ha'
  change f b = R at hb'
  have sub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha.1 hb.2
  have between (t : ℝ) (ht : t ∈ Icc a b) : r ≤ f t ∧ f t ≤ R := by
    constructor
    · by_contra! h
      obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht.2 hf.continuousOn
        (show r ∈ Icc (f t) (f b) from ⟨h.le,hr.le.trans_eq hb'.symm⟩)
      have hut : u = t := le_antisymm
        ((last ⟨⟨(sub ht).1.trans hu.1,hu.2⟩,he⟩).trans ht.1) hu.1
      exact h.ne (hut ▸ he)
    · by_contra! h
      obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht.1 hf.continuousOn
        (show R ∈ Icc (f a) (f t) from ⟨ha'.le.trans hr.le,h.le⟩)
      have hut : u = t := le_antisymm hu.2
        (ht.2.trans (least ⟨sub ⟨hu.1,hu.2.trans ht.2⟩,he⟩))
      exact h.ne' (hut ▸ he)
  have hc := (convex_Icc a b).isPathConnected ⟨a,le_rfl,ha.2⟩
  refine ⟨p a,p b,ha',hb',((hc.joinedIn a ⟨le_rfl,ha.2⟩ b ⟨ha.2,le_rfl⟩).map
    hp.continuousOn).mono ?_⟩
  rintro _ ⟨t,ht,rfl⟩
  have hmem : p t ∈ A := by
    rw [show p t = hj.somePath ⟨t,sub ht⟩ from Path.extend_apply _ (sub ht)]
    exact hj.somePath_mem _
  exact ⟨hmem,hA _ hmem,between t ht⟩

private theorem square_meet {C D : Set Q} {u v : Q}
    (h : JoinedIn C (0,0) (1,1)) (k : JoinedIn D u v) (hu : u.2 = 0) (hv : v.2 = 1) :
    ∃ p, p ∈ C ∧ p ∈ D := by
  let f := h.somePath.extend
  let g := k.somePath.extend
  have hf : Continuous f := h.somePath.continuous_extend
  have hg : Continuous g := k.somePath.continuous_extend
  obtain ⟨⟨s,t⟩,⟨hs,ht⟩,e₁,e₂⟩ := poincare_miranda_2d
    (fun p => (f p.1).1.val - (g p.2).1.val)
    (fun p => (g p.2).2.val - (f p.1).2.val)
    (by fun_prop) (by fun_prop)
    (fun t _ => sub_nonpos.mpr (by simp only [f,Path.extend_zero]; exact (g t).1.property.1))
    (fun t _ => sub_nonneg.mpr (by simp only [f,Path.extend_one]; exact (g t).1.property.2))
    (fun s _ => sub_nonpos.mpr (by simp only [g,Path.extend_zero,hu]; exact (f s).2.property.1))
    (fun s _ => sub_nonneg.mpr (by simp only [g,Path.extend_one,hv]; exact (f s).2.property.2))
  have e : f s = g t := Prod.ext (Subtype.ext (sub_eq_zero.mp e₁))
    (Subtype.ext (sub_eq_zero.mp e₂).symm)
  refine ⟨f s,?_,?_⟩
  · rw [show f s = h.somePath ⟨s,hs⟩ from Path.extend_apply _ hs]
    exact h.somePath_mem _
  · rw [e,show g t = k.somePath ⟨t,ht⟩ from Path.extend_apply _ ht]
    exact k.somePath_mem _

private theorem horizontal {C : Set Q} {u v : unitInterval} (a : unitInterval)
    (h : u ≤ v) (hc : ∀ t, u ≤ t → t ≤ v → (t,a) ∈ C) : JoinedIn C (u,a) (v,a) := by
  let f : ℝ → Q := fun s => (projIcc 0 1 zero_le_one s,a)
  have hf : Continuous f := continuous_projIcc.prodMk continuous_const
  have H := (convex_Icc u.val v.val).isPathConnected ⟨u.val,le_rfl,h⟩
  have e (t : unitInterval) : f t.val = (t,a) := by simp [f]
  rw [← e u,← e v]
  refine ((H.joinedIn _ ⟨le_rfl,h⟩ _ ⟨h,le_rfl⟩).map hf.continuousOn).mono ?_
  rintro _ ⟨s,hs,rfl⟩
  have hs' : s ∈ unitInterval := ⟨u.property.1.trans hs.1,hs.2.trans v.property.2⟩
  rw [show f s = (⟨s,hs'⟩,a) from e ⟨s,hs'⟩]
  exact hc _ hs.1 hs.2

/-- Reversed strict orders on the two rims force an intersection. -/
theorem Pass.no_flip (hp : 0 < r) (hr : r < R) (ha : Pass r R A) (hb : Pass r R B)
    (hd : Disjoint A B) (hi : Before r B A) (ho : Before R A B) : False := by
  obtain ⟨x,y,hx,hy,hj⟩ := ha
  obtain ⟨u,v,hu,hv,hk⟩ := hb
  have hc := continuous_coord hp hr
  have j := hj.map hc.continuousOn
  have k := hk.map hc.continuousOn
  have ex := (coord_bottom hr hj.source_mem.2).mpr hx
  have ey := (coord_top hr hj.target_mem.2).mpr hy
  let D := coord r R '' (B ∩ band r R)
  have clear : JoinedIn Dᶜ (coord r R x) (coord r R y) := by
    refine j.mono ?_
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
    have he : w = z := by
      rw [← point_coord hp hr hw.2,e,point_coord hp hr hz.2]
    exact Set.disjoint_left.mp hd hz.1 (he ▸ hw.1)
  have bot : JoinedIn Dᶜ (0,0) (coord r R x) := by
    rw [← Prod.eta (coord r R x),ex]
    refine horizontal _ (coord r R x).1.property.1 ?_
    rintro t _ ht ⟨z,hz,he⟩
    have eq := (coord_bottom hr hz.2).mp (by rw [he])
    have h := hi z ⟨hz.1,hz.2.1,eq⟩ x ⟨hj.source_mem.1,hj.source_mem.2.1,hx⟩
    have hle : (coord r R z).1.val ≤ (coord r R x).1.val := by rw [he]; exact ht
    rw [coord_fst hp hz.2,coord_fst hp hj.source_mem.2] at hle
    unfold rank at h
    linarith
  have top : JoinedIn Dᶜ (coord r R y) (1,1) := by
    rw [← Prod.eta (coord r R y),ey]
    refine horizontal _ (coord r R y).1.property.2 ?_
    rintro t ht _ ⟨z,hz,he⟩
    have eq := (coord_top hr hz.2).mp (by rw [he])
    have h := ho y ⟨hj.target_mem.1,hj.target_mem.2.1,hy⟩ z ⟨hz.1,hz.2.1,eq⟩
    have hle : (coord r R y).1.val ≤ (coord r R z).1.val := by rw [he]; exact ht
    rw [coord_fst hp hj.target_mem.2,coord_fst hp hz.2] at hle
    unfold rank at h
    linarith
  obtain ⟨_,hn,hm⟩ := square_meet ((bot.trans clear).trans top) k
    ((coord_bottom hr hk.source_mem.2).mpr hu) ((coord_top hr hk.target_mem.2).mpr hv)
  exact hn hm

end PercolationRSW.ArmSweep.Flat.PairOrder
