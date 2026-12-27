-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatTrial

@[expose] public section

/-!
# Preserving an earlier landing

Every original prefix lying at least a quarter-radius short of the face
survives unchanged. This is true for either direction and is independent
of any ordering of the incoming paths.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat

open GuardAnnuli Assign

variable {T : PeriodicTriangulation} {out : Bool} {R t h η δ : ℝ}
  {ω : T.V → Bool} {p : unitInterval} {m : ℕ} {word : Fin m → Bool}
  {src q l : Fin m → List T.V} {f : Fin m → Face} {z : Fin m → ℂ}

def Far (T : PeriodicTriangulation) (out : Bool) (R : ℝ) (v : T.V) :=
  level out R (T.pos v) ≤ -R/4

def Preserves (T : PeriodicTriangulation) (out : Bool) (R : ℝ)
    (src l : Fin m → List T.V) : Prop :=
  ∀ i a, a <+: src i → (∀ v ∈ a, Far T out R v) → a <+: l i

theorem Served.enlarge (h : Served T out R t η ω word q l f z)
    (hpre : ∀ a, q a <+: src a) (hhead : ∀ a, (q a).head? = (src a).head?) :
    Served T out R t η ω word src l f z := by
  refine ⟨h.toPaths,fun a => (h.head a).trans (hhead a),h.walk,h.color,?_,h.window,h.spaced⟩
  intro a v hv
  rcases h.support a v hv with hx|⟨hs,u,hu,hs'⟩
  · exact Or.inl ((hpre a).subset hx)
  · exact Or.inr ⟨hs,u,(hpre a).subset hu,hs'⟩

theorem Side.not_far {v : T.V} {i : Face} (hs : Size T R t) (h : Side R t i (T.pos v)) :
    ¬Far T out R v := by
  intro h'
  rw [Far,level,← h.depth hs.tp] at h'
  cases out <;> simp [sign] at h' <;> linarith [h.1,h.2.1,hs.small,hs.tp]

theorem Test.serve (C : Test T p out R h η δ) (ok : ω ∈ C.event)
    (paths : Paths src) (walk : ∀ i, IsVertexWalk T.G (src i))
    (paint : ∀ i, ∀ v ∈ src i, ω v = word i)
    (start : ∀ i, ∃ v ∈ (src i).head?, Far T out R v)
    (reach : ∀ i, ∃ v ∈ src i, 0 ≤ level out R (T.pos v)) :
    ∃ l f z, Served T out R (thickness h R) η ω word src l f z ∧ Preserves T out R src l := by
  obtain ⟨ho,⟨P⟩⟩ := C.ready _ ok
  obtain ⟨q,hq,he,hpaths,arr,hpaint⟩ :=
    C.input.trim_family ho paths walk paint start reach
  obtain ⟨index,paths',hp,via⟩ := P.assign arr hpaths.disjoint hpaint
  refine ⟨_,_,_,(Panels.served arr hpaint hp via).enlarge hq he,?_⟩
  intro i a ha far
  obtain ⟨u,x,r,s,h₁,h₂,_,_,ht⟩ := via i
  have prefix' : u ++ [x] <+: q i := ⟨r,by simp [h₁]⟩
  have keep : a <+: u ++ [x] := by
    rcases List.prefix_or_prefix_of_prefix ha (prefix'.trans (hq i)) with h|h
    · exact h
    · have side := P.side (i := index i) (v := x) (Or.inl (ht x List.mem_cons_self))
      exact (side.not_far P.size (far x (h.subset List.mem_concat_self))).elim
  have hpath : u ++ [x] <+: paths' i := ⟨s,by simp [h₂]⟩
  exact (keep.trans hpath).trans (List.prefix_append _ _)

def InDomain (half : Bool) (z : ℂ) : Prop := half = true → 0 < z.im

theorem Served.domain (hs : Size T R t) (a : Served T out R t η ω word src l f z)
    {half : Bool} (hd : ∀ i, ∀ v ∈ src i, InDomain half (T.pos v)) :
    ∀ i, ∀ v ∈ l i, InDomain half (T.pos v) := by
  intro i v hv
  rcases a.support i v hv with h|⟨h,u,hu,h'⟩
  · exact hd i v h
  · exact fun e => (h.half h' hs.tp).mpr (hd _ _ hu e)

end PercolationRSW.ArmSweep.Flat
