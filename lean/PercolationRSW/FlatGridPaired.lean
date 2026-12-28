-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatGridExtend
public import PercolationRSW.FlatPair

@[expose] public section

/-!
# Simultaneous attachment at both ends of a paired family

Select the two grid sequences together. Charge the outer bars first,
keeping the inner windows on the reversed walks. The inner patches
are disjoint from the entire family of outer patches, so a second
local Harris step preserves every outer bar on the same walks.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Grid.Both

open MeasureTheory GuardAnnuli
open ArmSeparation (Event)
open SweepPass (width)
open scoped Classical

variable {T : PeriodicTriangulation} {half : Bool} {a b h η s L : ℝ} {m na nb : ℕ}
  {p : unitInterval} {profile : ℝ → ℝ} {u v : Index m η} {i k : Fin m}
  {ω : T.V → Bool} {word : Fin m → Bool}

local notation "𝓟" => Measure.real (PeriodicTriangulation.percMeasure T p)

structure Valid (T : PeriodicTriangulation) (R h η s L : ℝ) (n : ℕ) : Prop where
  size : Size T R (thickness h R)
  sc : Scales s L η (8*R) n
  small : rad η (8*R) (1/16) ≤ thickness h R / 10

def keep (T : PeriodicTriangulation) (half : Bool) (a h : ℝ) (u : Index m η) : Keep T m :=
  fun paths _ _ => (∀ i, (paths i).Nodup) ∧
    (∀ i, ∀ x ∈ paths i, InDomain half (T.pos x)) ∧
    ∃ z, OnGrid T false a (thickness h a) η (rev (T := T) paths) z u

def landed (T : PeriodicTriangulation) (half : Bool) (a b h : ℝ) (word : Fin m → Bool)
    (w : Index m η × Index m η) :=
  grid T true b (thickness h b) word (keep T half a h w.1) w.2

theorem cover (ha : Valid T a h η s L na) (hb : Valid T b h η s L nb) (half : Bool)
    (word : Fin m → Bool) :
    paired T half a b h η word =
      ⋃ w : Index m η × Index m η, landed T half a b h word w := by
  ext ω
  constructor
  · rintro ⟨paths,f,g,z,y,hp⟩
    obtain ⟨u,rfl,hu⟩ := hp.inside.round ha.sc ha.size
    obtain ⟨v,rfl,hv⟩ := hp.outside.round hb.sc hb.size
    exact Set.mem_iUnion.mpr ⟨(u,v),paths,y,hv,hp.color,hp.simple,hp.domain,z,hu⟩
  · intro hx
    obtain ⟨⟨u,v⟩,paths,y,hv,hc,hs,hd,z,hu⟩ := Set.mem_iUnion.mp hx
    exact ⟨paths,faces u,faces v,z,y,hs,hc,hd,hu.toFree,hv.toFree⟩

theorem apart (ha : Valid T a h η s L na) (hb : Valid T b h η s L nb) (hab : a ≤ b)
    (hu : Admissible false a (thickness h a) u) (hv : Admissible true b (thickness h b) v)
    (i k : Fin m) : Disjoint (patch T false a u i) (patch T true b v k) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hi := (patch_level ha.size (patch_side ha.sc ha.small hu hx) hx).1
  have ho := (patch_level hb.size (patch_side hb.sc hb.small hv hy) hy).1
  simp [level,sign] at hi ho
  linarith [mul_pos ha.sc.pos ha.sc.M_pos,mul_pos hb.sc.pos hb.sc.M_pos]

structure Joined (T : PeriodicTriangulation) (half : Bool) (a b h : ℝ)
    (word : Fin m → Bool) (u v : Index m η) (ω : T.V → Bool) where
  outer : Attachment T true b (thickness h b) word (keep T half a h u) v ω
  z : Fin m → ℂ
  inside : OnGrid T false a (thickness h a) η (rev (T := T) outer.paths) z u
  inner : ∀ i, Bar T false a u (rev (T := T) outer.paths) i (word i) ω
  separate : ∀ i k, Disjoint (patch T false a u i) (patch T true b v k)

def joined (T : PeriodicTriangulation) (half : Bool) (a b h : ℝ)
    (word : Fin m → Bool) (u v : Index m η) : Event T :=
  {ω | Nonempty (Joined T half a b h word u v ω)}

namespace Joined

variable (e : Joined T half a b h word u v ω)

theorem pair : Pair T half a b h η ω word e.outer.paths (faces u) (faces v) e.z e.outer.z :=
  ⟨e.outer.keep.1,e.outer.paint,e.outer.keep.2.1,e.inside.toFree,e.outer.onGrid.toFree⟩

def arm (i : Fin m) : Set T.V := e.outer.arm i ∪ {x | x ∈ (e.inner i).path}

theorem linked (i : Fin m) : Annular.Linked T (e.arm i) := by
  obtain ⟨x,hx,hx'⟩ := (e.inner i).touch
  exact (e.outer.linked i).union (Annular.Linked.list (e.inner i).walk)
    ⟨x,Or.inl (List.mem_reverse.mp hx),hx'⟩

theorem color (i : Fin m) (x : T.V) (hx : x ∈ e.arm i) : ω x = word i :=
  hx.elim (e.outer.color i x) ((e.inner i).color x)

theorem avoid (hik : i ≠ k) {x : T.V} (hx : x ∈ (e.inner i).path) : x ∉ e.outer.arm k := by
  intro hy
  rcases e.outer.support hy with ho | hp
  · exact (e.inner i).avoid k hik hx (List.mem_reverse.mpr ho)
  · exact Finset.disjoint_left.mp (e.separate i k) ((e.inner i).support x hx) hp

theorem disjoint : Pairwise fun i k => Disjoint (e.arm i) (e.arm k) := by
  intro i k hik
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases hx with ho | hi <;> rcases hy with ho' | hi'
  · exact Set.disjoint_left.mp (e.outer.disjoint hik) ho ho'
  · exact e.avoid hik.symm hi' ho
  · exact e.avoid hik hi ho'
  · exact (e.inner i).disjoint (e.inner k) hik hi hi'

theorem domain (ha : Valid T a h η s L na) (hb : Valid T b h η s L nb)
    (i : Fin m) (x : T.V) (hx : x ∈ e.arm i) : InDomain half (T.pos x) := by
  intro hh
  rcases hx with ho | hi
  · exact e.outer.half hb.sc hb.size hb.small (fun w hw => e.pair.domain i w hw hh) ho
  · obtain ⟨w,hw,hw'⟩ := (e.inner i).touch
    have hs := patch_side ha.sc ha.small (e.inside.admissible ha.sc) ((e.inner i).support w hw')
    have hs' := patch_side ha.sc ha.small (e.inside.admissible ha.sc) ((e.inner i).support x hi)
    exact (hs.half hs' ha.size.tp).mp (e.pair.domain i w (List.mem_reverse.mp hw) hh)

end Joined

theorem stable (ha : Valid T a h η s L na) (hb : Valid T b h η s L nb) (hab : a ≤ b)
    (half : Bool) (word : Fin m → Bool) (u v : Index m η) :
    RadialArm.Stable (attached T true b (thickness h b) word (keep T half a h u) v)
      (patch T false a u) word := by
  rintro c ω σ hc hd ⟨e⟩
  obtain ⟨z,hg⟩ := e.keep.2.2
  apply e.transfer
  intro k x hx
  have hω := e.color k x hx
  by_cases he : ω x = σ x
  · exact he.symm.trans hω
  obtain ⟨i,hi,hp⟩ := hd x he
  rcases e.support hx with ho | hp'
  · have hik : i = k := by_contra fun hn =>
      hg.avoid ha.sc ha.size ha.small hn hp (List.mem_reverse.mpr ho)
    subst i
    exact (hc x (hω.trans hi)).trans hi.symm
  · exact (Finset.disjoint_left.mp (apart ha hb hab (hg.admissible ha.sc)
      (e.onGrid.admissible hb.sc) i k) hp hp').elim

theorem join (ha : Valid T a h η s L na) (hb : Valid T b h η s L nb) (hab : a ≤ b)
    (hR : HasUniformEuclideanRSW T p s L profile)
    (hw : ω ∈ attached T true b (thickness h b) word (keep T half a h u) v)
    (hx : ∀ i, ω ∈ crossing T false a u i (word i)) : ω ∈ joined T half a b h word u v := by
  obtain ⟨e⟩ := hw
  obtain ⟨z,hg⟩ := e.keep.2.2
  exact ⟨⟨e,z,hg,fun i => Classical.choice (contact ha.sc ha.size ha.small hR hg i (hx i)),
    apart ha hb hab (hg.admissible ha.sc) (e.onGrid.admissible hb.sc)⟩⟩

end PercolationRSW.ArmSweep.Flat.Grid.Both
