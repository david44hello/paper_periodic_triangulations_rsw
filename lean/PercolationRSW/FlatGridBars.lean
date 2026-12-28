-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatGridPatch
public import PercolationRSW.ArmBundles

@[expose] public section

/-!
# Actual transverse bars and the linked arms they produce

The tile crossings are read in their respective moved frames. Contacts,
clearance and disjointness concern vertices of the original graph.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Grid

open GuardAnnuli ScreenGates
open scoped Classical

variable {T : PeriodicTriangulation} {out : Bool} {R t η s L : ℝ} {m l : ℕ}
  {p : unitInterval} {profile : ℝ → ℝ} {u : Index m η} {i k : Fin m}
  {paths : Fin m → List T.V} {z : Fin m → ℂ} {v : T.V}
  {word : Fin m → Bool} {ω : T.V → Bool} {c : Bool} {K : Keep T m}

def crossing (T : PeriodicTriangulation) (out : Bool) (R : ℝ) (u : Index m η)
    (i : Fin m) (c : Bool) : ArmSeparation.Event T :=
  (tile R u i).crossing ((faces u i).moved out R T) c

structure Bar (T : PeriodicTriangulation) (out : Bool) (R : ℝ) (u : Index m η)
    (paths : Fin m → List T.V) (i : Fin m) (c : Bool) (ω : T.V → Bool) where
  path : List T.V
  len : 2 ≤ path.length
  walk : IsVertexWalk T.G path
  color : ∀ v ∈ path, ω v = c
  support : ∀ v ∈ path, v ∈ patch T out R u i
  interior : ∀ k : ℕ, 0 < k → ∀ hk : k+1 < path.length,
    ((faces u i).moved out R T).pos path[k] ∈
      rotatedRect 0 (tile R u i).center (η*(8*R)/2) (3*rad η (8*R) (3/4))
  bottom : ∃ x ∈ closedSeg (((faces u i).moved out R T).pos path[0])
      (((faces u i).moved out R T).pos path[1]),
    x ∈ rectBottomSide 0 (tile R u i).center (η*(8*R)/2) (3*rad η (8*R) (3/4))
  top : ∃ x ∈ closedSeg (((faces u i).moved out R T).pos path[path.length-2])
      (((faces u i).moved out R T).pos path[path.length-1]),
    x ∈ rectTopSide 0 (tile R u i).center (η*(8*R)/2) (3*rad η (8*R) (3/4))
  touch : ∃ v ∈ paths i, v ∈ path
  avoid : ∀ k, i ≠ k → path.Disjoint (paths k)
  clear : ∀ k, i ≠ k → ∀ v ∈ path, v ∉ patch T out R u k

/-- The old arms need no labels for this deterministic intersection. -/
theorem contact (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hR : HasUniformEuclideanRSW T p s L profile)
    (hg : OnGrid T out R t η paths z u) (i : Fin m) (h : ω ∈ crossing T out R u i c) :
    Nonempty (Bar T out R u paths i c ω) := by
  obtain ⟨q,hq,hqw,hqc,hqi,hqL,hqR⟩ := hg.crossing sc i (c := true)
    (ω := fun v => decide (v ∈ paths i)) (fun v hv => by simp [hv])
  obtain ⟨b,hb,hbw,hbc,hbi,hbL,hbR⟩ :=
    (tile R u i).supported (T := (faces u i).moved out R T) (inside sc hR out u i) h
  simp only [tile,length_eq sc.pos,(rect _ _ _).1,(rect _ _ _).2.1,(rect _ _ _).2.2]
    at hbi hbL hbR
  have ha := (mul_pos sc.pos sc.M_pos).le
  have hw : 0 ≤ 3*rad η (8*R) (3/4) := by linarith [sc.rad_pos (3/4)]
  obtain ⟨v,hv,hv'⟩ := overlapping_rect_crossings_share_vertex ((faces u i).moved out R T) 0
    (x₁ := (tile R u i).center) (x₂ := (tile R u i).center)
    (c₁ := true) (c₂ := c) (ω₁ := ω) (ω₂ := ω)
    ha hw (half_pos (mul_pos sc.pos sc.M_pos)).le hw (by linarith) (by linarith) le_rfl le_rfl
    hq hqw hqi hqL hqR hb hbw hbi hbL hbR
  have hm (w : T.V) (hw : w ∈ q) : w ∈ paths i := by simpa using hqc w hw
  refine ⟨⟨b,hb,hbw,fun _ hx => (hbc _ hx).2,fun _ hx => (hbc _ hx).1,hbi,hbL,hbR,
    ⟨v,hm v hv,hv'⟩,?_,?_⟩⟩
  · exact fun _ hik _ hx => hg.avoid sc ht hsmall hik (hbc _ hx).1
  · exact fun _ hik _ hx => Finset.disjoint_left.mp
      (disjoint sc ht hsmall (hg.admissible sc) hik) (hbc _ hx).1

theorem Bar.disjoint {c' : Bool} (b : Bar T out R u paths i c ω)
    (b' : Bar T out R u paths k c' ω) (hik : i ≠ k) : b.path.Disjoint b'.path :=
  fun v hv hw => b.clear k hik v hv (b'.support v hw)

/-- A subsequent longitudinal crossing through the transverse tile
meets its actual bar. Both end contacts may occur inside edges. -/
theorem Bar.meet (b : Bar T out R u paths i c ω) (sc : Scales s L η (8*R) l)
    {x : ℂ} {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hl : x.re - a/2 ≤ 8*R + η*(8*R)/4)
    (hr : 8*R + 3*(η*(8*R))/4 ≤ x.re + a/2)
    (hy : |x.im - (rounded R u i).im| + d/2 ≤ 3*rad η (8*R) (3/4)/2)
    {q : List T.V} (hq : 2 ≤ q.length) (hw : IsVertexWalk T.G q)
    (hi : ∀ j : ℕ, 0 < j → ∀ hj : j+1 < q.length,
      ((faces u i).moved out R T).pos q[j] ∈ rotatedRect 0 x a d)
    (hL : ∃ y ∈ closedSeg (((faces u i).moved out R T).pos q[0])
        (((faces u i).moved out R T).pos q[1]), y ∈ rectLeftSide 0 x a d)
    (hR : ∃ y ∈ closedSeg (((faces u i).moved out R T).pos q[q.length-2])
        (((faces u i).moved out R T).pos q[q.length-1]), y ∈ rectRightSide 0 x a d) :
    ∃ v ∈ q, v ∈ b.path := by
  have hxy := center_coord 0 η (8*R) (rounded R u i)
  simp [normal,tangent] at hxy
  have hδ := abs_le.mp (le_sub_iff_add_le.mpr hy)
  apply overlapping_rect_crossings_share_vertex ((faces u i).moved out R T) 0
    (x₁ := x) (x₂ := (tile R u i).center) (c₁ := c) (c₂ := c) (ω₁ := ω) (ω₂ := ω)
    ha hd (half_pos (mul_pos sc.pos sc.M_pos)).le
    (by linarith [sc.rad_pos (3/4)] : 0 ≤ 3*rad η (8*R) (3/4)) _ _ _ _
    hq hw hi hL hR b.len b.walk b.interior b.bottom b.top
  all_goals
    simp [tile]
    linarith

structure Attachment (T : PeriodicTriangulation) (out : Bool) (R t : ℝ)
    (word : Fin m → Bool) (K : Keep T m) (u : Index m η) (ω : T.V → Bool) where
  paths : Fin m → List T.V
  z : Fin m → ℂ
  onGrid : OnGrid T out R t η paths z u
  paint : Paint T word paths ω
  keep : K paths (faces u) z
  bar : ∀ i, Bar T out R u paths i (word i) ω

def attached (T : PeriodicTriangulation) (out : Bool) (R t : ℝ)
    (word : Fin m → Bool) (K : Keep T m) (u : Index m η) : ArmSeparation.Event T :=
  {ω | Nonempty (Attachment T out R t word K u ω)}

theorem attach (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hR : HasUniformEuclideanRSW T p s L profile)
    (h : ω ∈ grid T out R t word K u) (hx : ∀ i, ω ∈ crossing T out R u i (word i)) :
    ω ∈ attached T out R t word K u := by
  obtain ⟨paths,z,hg,hc,hK⟩ := h
  exact ⟨⟨paths,z,hg,hc,hK,fun i => Classical.choice (contact sc ht hsmall hR hg i (hx i))⟩⟩

namespace Attachment

variable (e : Attachment T out R t word K u ω)

def arm (i : Fin m) : Set T.V :=
  {v | v ∈ e.paths i} ∪ {v | v ∈ (e.bar i).path}

theorem linked (i : Fin m) : Annular.Linked T (e.arm i) :=
  (Annular.Linked.list (e.onGrid.walk i)).union (Annular.Linked.list (e.bar i).walk)
    (e.bar i).touch

theorem color (i : Fin m) (v : T.V) (hv : v ∈ e.arm i) : ω v = word i :=
  hv.elim (e.paint i v) ((e.bar i).color v)

theorem disjoint : Pairwise fun i k => Disjoint (e.arm i) (e.arm k) := by
  intro i k hik
  apply Set.disjoint_left.mpr
  intro v hv hw
  rcases hv with ho | hb <;> rcases hw with ho' | hb'
  · exact e.onGrid.disjoint i k hik ho ho'
  · exact (e.bar k).avoid i hik.symm hb' ho
  · exact (e.bar i).avoid k hik hb ho'
  · exact (e.bar i).disjoint (e.bar k) hik hb hb'

theorem support (hv : v ∈ e.arm i) : v ∈ e.paths i ∨ v ∈ patch T out R u i :=
  hv.imp_right ((e.bar i).support v)

theorem bound (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hv : v ∈ e.arm i) :
    level out R (T.pos v) ≤ η*(8*R) + T.dMax := by
  rcases e.support hv with ho | hb
  · exact (e.onGrid.window i).bound v ho
  · have hs := patch_side sc hsmall (e.onGrid.admissible sc) hb
    linarith [(patch_level ht hs hb).2,T.dMax_pos,mul_pos sc.pos sc.M_pos]

theorem half (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10)
    (hh : ∀ w ∈ e.paths i, 0 < (T.pos w).im) (hv : v ∈ e.arm i) : 0 < (T.pos v).im := by
  rcases e.support hv with ho | hb
  · exact hh v ho
  · obtain ⟨w,hw,hw'⟩ := (e.bar i).touch
    have hs := patch_side sc hsmall (e.onGrid.admissible sc) hb
    have hs' := patch_side sc hsmall (e.onGrid.admissible sc) ((e.bar i).support w hw')
    exact (hs'.half hs ht.tp).mp (hh w hw)

end Attachment
end PercolationRSW.ArmSweep.Flat.Grid
