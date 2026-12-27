-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatGridCost
public import PercolationRSW.FlatGridStrip

@[expose] public section

/-!
# Extending the linked arms after the bars have been attached

An onward set may meet its own bar. Exclude the other bars and caps in
their respective half-side coordinates. The local Harris bound charges
only the new events, even when old paths have no common size bound.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Grid

open MeasureTheory GuardAnnuli ArmSeparation
open Filter (Tendsto atTop Eventually)
open scoped Classical

variable {T : PeriodicTriangulation} {out : Bool} {R t η s L : ℝ} {m l : ℕ}
  {p : unitInterval} {profile : ℝ → ℝ} {u : Index m η} {i k : Fin m}
  {ω σ : T.V → Bool} {v : T.V} {word : Fin m → Bool} {K : Keep T m}
  {S : Fin m → Finset T.V}

local notation "𝓟" => Measure.real (PeriodicTriangulation.percMeasure T p)

local instance : IsProbabilityMeasure (T.percMeasure p) := by
  unfold PeriodicTriangulation.percMeasure
  infer_instance

namespace Attachment

variable (e : Attachment T out R t word K u ω)

theorem cap (sc : Scales s L η (8*R) l) (hsmall : rad η (8*R) (1/16) ≤ t/10)
    (hv : v ∈ e.arm i) (ho : -T.dMax < level out R (T.pos v)) :
    Side R t (faces u i) (T.pos v) ∧
      ‖(faces u i).view out R (T.pos v) - rounded R u i‖ ≤ 3*rad η (8*R) (3/4) := by
  rcases e.support hv with ha | hb
  · obtain ⟨hs,hn⟩ := e.onGrid.cap ha ho
    exact ⟨hs,by linarith [sc.rad_pos (3/4)]⟩
  · exact ⟨patch_side sc hsmall (e.onGrid.admissible sc) hb,patch_near hb⟩

theorem before (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10)
    (ho : level out R (T.pos v) < η*(8*R)/5) : v ∈ e.arm i ↔ v ∈ e.paths i := by
  refine ⟨fun hv => (e.support hv).resolve_right ?_,Or.inl⟩
  intro hb
  have hs := patch_side sc hsmall (e.onGrid.admissible sc) hb
  exact ho.not_ge (patch_level ht hs hb).1

theorem transfer (he : ∀ i, ∀ v ∈ e.arm i, σ v = word i) :
    σ ∈ attached T out R t word K u := by
  refine ⟨⟨e.paths,e.z,e.onGrid,fun i v hv => he i v (Or.inl hv),e.keep,?_⟩⟩
  intro i
  let b := e.bar i
  exact ⟨b.path,b.len,b.walk,fun v hv => he i v (Or.inr hv),b.support,b.interior,
    b.bottom,b.top,b.touch,b.avoid,b.clear⟩

end Attachment

/-- Clearance tested on the new sites. There is no distance test on
a different half-side, even in the inward direction. -/
def Outside (T : PeriodicTriangulation) (out : Bool) (R t : ℝ) (u : Index m η)
    (S : Fin m → Finset T.V) : Prop :=
  ∀ i, ∀ v ∈ S i, -T.dMax < level out R (T.pos v) ∧ ∀ k, i ≠ k →
    Side R t (faces u k) (T.pos v) →
    3*rad η (8*R) (3/4) < ‖(faces u k).view out R (T.pos v) - rounded R u k‖

theorem Outside.avoid (h : Outside T out R t u S) (sc : Scales s L η (8*R) l)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (e : Attachment T out R t word K u ω)
    (hik : i ≠ k) (hv : v ∈ S i) : v ∉ e.arm k := by
  intro hw
  obtain ⟨hs,hn⟩ := e.cap sc hsmall hw (h i v hv).1
  exact ((h i v hv).2 k hik hs).not_ge hn

theorem Outside.stable (h : Outside T out R t u S) (sc : Scales s L η (8*R) l)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (word : Fin m → Bool) (K : Keep T m) :
    RadialArm.Stable (attached T out R t word K u) S word := by
  rintro c ω σ hc hd ⟨e⟩
  apply e.transfer
  intro k v hv
  have hω := e.color k v hv
  by_cases he : ω v = σ v
  · exact he.symm.trans hω
  obtain ⟨i,hi,hs⟩ := hd v he
  have hik : i = k := by_contra fun hn => h.avoid sc hsmall e hn hs hv
  subst i
  exact (hc v (hω.trans hi)).trans hi.symm

/-- Join simultaneously to any linked sets supported on the proposed
sites. The contacts only have to be with the transverse lists. -/
theorem Outside.join (h : Outside T out R t u S) (sc : Scales s L η (8*R) l)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (e : Attachment T out R t word K u ω)
    (hs : Pairwise fun i k => Disjoint (S i) (S k)) {W : Fin m → Set T.V}
    (hw : ∀ i, Annular.Linked T (W i)) (hc : ∀ i, ∀ v ∈ W i, ω v = word i)
    (hp : ∀ i, ∀ v ∈ W i, v ∈ S i) (hm : ∀ i, ∃ v ∈ (e.bar i).path, v ∈ W i) :
    (∀ i, Annular.Linked T (e.arm i ∪ W i)) ∧
    (∀ i, ∀ v ∈ e.arm i ∪ W i, ω v = word i) ∧
    Pairwise fun i k => Disjoint (e.arm i ∪ W i) (e.arm k ∪ W k) := by
  refine ⟨?_,fun i v hv => hv.elim (e.color i v) (hc i v),?_⟩
  · intro i
    obtain ⟨v,hv,hv'⟩ := hm i
    exact (e.linked i).union (hw i) ⟨v,Or.inr hv,hv'⟩
  · intro i k hik
    apply Set.disjoint_left.mpr
    intro v hv hv'
    rcases hv with ha | hb <;> rcases hv' with ha' | hb'
    · exact Set.disjoint_left.mp (e.disjoint hik) ha ha'
    · exact h.avoid sc hsmall e hik.symm (hp k v hb') ha
    · exact h.avoid sc hsmall e hik (hp i v hb) ha'
    · exact Finset.disjoint_left.mp (hs hik) (hp i v hb) (hp k v hb')

/-- Restrict only the old arms to a ball. The bars keep the same supports. -/
theorem attached_limit (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hR : HasUniformEuclideanRSW T p s L profile)
    {a b : ℝ} (h : ∀ n, 𝓟 (attached T out R t word (cutoff K n) u) * a ≤ b) :
    𝓟 (attached T out R t word K u) * a ≤ b := by
  let E := ⋂ i, crossing T out R u i (word i)
  have hm : Monotone fun n => grid T out R t word (cutoff K n) u ∩ E :=
    fun _ _ hab _ hx => ⟨cutoff_mono word K u hab hx.1,hx.2⟩
  have he : Tendsto (fun n => (T.percMeasure p) (attached T out R t word (cutoff K n) u))
      atTop (nhds ((T.percMeasure p) (attached T out R t word K u))) := by
    simp only [attached_eq sc ht hsmall hR]
    rw [grid_eq_iUnion word K u,Set.iUnion_inter]
    exact tendsto_measure_iUnion_atTop hm
  have hr := (ENNReal.tendsto_toReal (measure_ne_top (T.percMeasure p)
    (attached T out R t word K u))).comp he
  exact le_of_tendsto (hr.mul_const a) (Eventually.of_forall h)

/-- Pay for one further local event per arm, starting at the attached event. -/
theorem Outside.lower {E : Fin m → Event T} {D : Event T} {q : ℝ}
    (h : Outside T out R t u S) (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hR : HasUniformEuclideanRSW T p s L profile)
    (hq : 0 ≤ q) (hb : ∀ i, q ≤ 𝓟 (E i))
    (hd : ∀ i, DependsOnFinset (E i) (S i)) (hs : Pairwise fun i k => Disjoint (S i) (S k))
    (hu : ∀ i, word i = true → IsUpperSet (E i)) (hl : ∀ i, word i = false → IsLowerSet (E i))
    (hg : attached T out R t word K u ∩ (⋂ i, E i) ⊆ D) :
    𝓟 (attached T out R t word K u) * q^m ≤ 𝓟 D := by
  apply attached_limit sc ht hsmall hR
  intro n
  have sub : attached T out R t word (cutoff K n) u ∩ (⋂ i, E i) ⊆ D := by
    rintro ω ⟨⟨e⟩,he⟩
    exact hg ⟨⟨⟨e.paths,e.z,e.onGrid,e.paint,e.keep.1,e.bar⟩⟩,he⟩
  obtain ⟨e,he⟩ := RadialArm.family_harris p E S hs hd hu hl
    ⟨_,attached_dep sc ht hsmall hR (cutoff_dep word K u n)⟩
    (h.stable sc hsmall word (cutoff K n)) sub
  have hb' := gather hq hb hd hs
  rw [← he] at hb'
  exact (mul_le_mul_of_nonneg_left hb' measureReal_nonneg).trans (e.prob p)

namespace Radial

variable {d : ℝ} {c : Bool}

theorem outside (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hi : d ≤ 5*t) (hu : Admissible out R t u) :
    Outside T out R t u (sites T out R d u) := by
  intro i v hv
  refine ⟨by linarith [(levels sc ht hsmall hi hu hv).1,T.dMax_pos,mul_pos sc.pos sc.M_pos],?_⟩
  intro k hik hk
  have hf := (side sc hsmall hi hu hv).unique hk ht.tp
  exact (far sc hu hik hf hv).trans_le
    (Complex.abs_im_le_norm ((faces u k).view out R (T.pos v) - rounded R u k))

/-- Extend one bar and its own walk, without hypotheses on the other
walks or on any configuration from which this arm was obtained. -/
theorem Run.extend (q : Run T out R d u i c ω) (sc : Scales s L η (8*R) l)
    (lo : η*(8*R) ≤ d) {paths : Fin m → List T.V} (b : Bar T out R u paths i c ω)
    (hw : IsVertexWalk T.G (paths i)) (hc : ∀ v ∈ paths i, ω v = c) :
    let A := ({v | v ∈ paths i} ∪ {v | v ∈ b.path} : Set T.V) ∪ {v | v ∈ q.path}
    Annular.Linked T A ∧ (∀ v ∈ A, ω v = c) ∧
      ∃ v ∈ A, 8*R + d < ((faces u i).view out R (T.pos v)).re ∧
        ‖(faces u i).view out R (T.pos v) - tip R d u i‖ ≤ η*(8*R) := by
  intro A
  obtain ⟨v,hv,hv'⟩ := q.contact sc lo b
  have hn := q.len
  refine ⟨((Annular.Linked.list hw).union (Annular.Linked.list b.walk) b.touch).union
    (Annular.Linked.list q.walk) ⟨v,Or.inr hv,hv'⟩,?_,?_⟩
  · intro x hx
    exact hx.elim (fun h => h.elim (hc x) (b.color x)) (q.color x)
  · exact ⟨_,Or.inr (List.getElem_mem (l := q.path) (n := q.path.length-1) (by omega)),
      q.last.2,q.last.1⟩

structure Escape (T : PeriodicTriangulation) (out : Bool) (R t d : ℝ) (word : Fin m → Bool)
    (K : Keep T m) (u : Index m η) (ω : T.V → Bool) where
  old : Attachment T out R t word K u ω
  run : ∀ i, Run T out R d u i (word i) ω
  touch : ∀ i, ∃ v ∈ (old.bar i).path, v ∈ (run i).path

def escaped (T : PeriodicTriangulation) (out : Bool) (R t d : ℝ) (word : Fin m → Bool)
    (K : Keep T m) (u : Index m η) : Event T :=
  {ω | Nonempty (Escape T out R t d word K u ω)}

theorem escape (sc : Scales s L η (8*R) l) (lo : η*(8*R) ≤ d)
    (hR : HasUniformEuclideanRSW T p s L profile)
    (hw : ω ∈ attached T out R t word K u) (hx : ∀ i, ω ∈ crossing T out R d u i (word i)) :
    ω ∈ escaped T out R t d word K u := by
  obtain ⟨e⟩ := hw
  let q := fun i => Classical.choice (run_of_crossing sc lo hR (hx i))
  exact ⟨⟨e,q,fun i => (q i).contact sc lo (e.bar i)⟩⟩

namespace Escape

variable (e : Escape T out R t d word K u ω)

def arm (i : Fin m) : Set T.V := e.old.arm i ∪ {v | v ∈ (e.run i).path}

theorem linked (i : Fin m) : Annular.Linked T (e.arm i) := by
  obtain ⟨x,hx,hx'⟩ := e.touch i
  exact (e.old.linked i).union (Annular.Linked.list (e.run i).walk) ⟨x,Or.inr hx,hx'⟩

theorem color (i : Fin m) (v : T.V) (hv : v ∈ e.arm i) : ω v = word i :=
  hv.elim (e.old.color i v) ((e.run i).color v)

theorem disjoint (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hi : d ≤ 5*t) :
    Pairwise fun i k => Disjoint (e.arm i) (e.arm k) := by
  have hu := e.old.onGrid.admissible sc
  exact ((outside sc ht hsmall hi hu).join sc hsmall e.old
    (fun _ _ hik => Radial.disjoint sc ht hsmall hi hu hik)
    (W := fun i => {v | v ∈ (e.run i).path})
    (fun i => Annular.Linked.list (e.run i).walk)
    (fun i => (e.run i).color) (fun i => (e.run i).support) e.touch).2.2

theorem reaches (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hi : d ≤ 5*t) (i : Fin m) :
    ∃ v ∈ e.arm i, d < level out R (T.pos v) ∧
      ‖(faces u i).view out R (T.pos v) - tip R d u i‖ ≤ η*(8*R) := by
  obtain ⟨v,hv,h⟩ := (e.run i).reaches sc ht hsmall hi (e.old.onGrid.admissible sc)
  exact ⟨v,Or.inr hv,h⟩

theorem half (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hi : d ≤ 5*t)
    (hh : ∀ x ∈ e.old.paths i, 0 < (T.pos x).im) (hv : v ∈ e.arm i) : 0 < (T.pos v).im := by
  rcases hv with ho | hq
  · exact e.old.half sc ht hsmall hh ho
  · obtain ⟨x,hx,hx'⟩ := e.touch i
    have hu := e.old.onGrid.admissible sc
    have hs := side sc hsmall hi hu ((e.run i).support v hq)
    have hs' := side sc hsmall hi hu ((e.run i).support x hx')
    exact (hs'.half hs ht.tp).mp (e.old.half sc ht hsmall hh (Or.inr hx))

end Escape

/-- Charge just the longitudinal strips. The displacement may be chosen
as any fixed fraction of the radius within the panel. -/
theorem escaped_lower (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hR : HasUniformEuclideanRSW T p s L profile)
    (lo : η*(8*R) ≤ d) (hi : d ≤ 5*t) (u : Index m η) :
    𝓟 (attached T out R t word K u) * profile (d/(η*(8*R)))^m ≤
      𝓟 (escaped T out R t d word K u) := by
  by_cases hu : Admissible out R t u
  · have hd : d ≤ L := by linarith [ht.small,ht.tp,sc.cutoff]
    have hw := mul_pos sc.pos sc.M_pos
    refine (outside sc ht hsmall hi hu).lower (E := fun i => crossing T out R d u i (word i))
      sc ht hsmall hR (hR.2.1 _ (div_pos (hw.trans_le lo) hw)).1.le
      (fun i => price sc lo hd hR out u i (word i)) (fun i => depends sc lo hR out u i (word i))
      (fun _ _ hik => disjoint sc ht hsmall hi hu hik) ?_ ?_ ?_
    · intro i he
      rw [he]
      exact (strip R d u i).upper ((faces u i).moved out R T)
    · intro i he
      rw [he]
      exact (strip R d u i).lower ((faces u i).moved out R T)
    · exact fun _ h => escape sc lo hR h.1 (Set.mem_iInter.mp h.2)
  · rw [attached_eq sc ht hsmall hR,grid_empty sc hu,Set.empty_inter,measureReal_empty,zero_mul]
    exact measureReal_nonneg

/-- Concrete choice d = t. When t = h*(8*R) the second aspect ratio
reduces to h/η, independent of R. -/
theorem from_grid (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hR : HasUniformEuclideanRSW T p s L profile)
    (u : Index m η) :
    𝓟 (grid T out R t word K u) * (profile (ratio η) * profile (t/(η*(8*R))))^m ≤
      𝓟 (escaped T out R t t word K u) := by
  have lo : η*(8*R) ≤ t := by linarith [width_le sc hsmall,ht.tp]
  rw [mul_pow,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (attached_lower sc ht hsmall hR u)
    (pow_nonneg (hR.2.1 _ (div_pos ht.tp (mul_pos sc.pos sc.M_pos))).1.le m)).trans
      (escaped_lower sc ht hsmall hR lo (by linarith [ht.tp]) u)

end Radial
end PercolationRSW.ArmSweep.Flat.Grid
