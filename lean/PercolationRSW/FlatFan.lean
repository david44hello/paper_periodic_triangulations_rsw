-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatArrival

@[expose] public section

/-!
# Combining the eight sweeps

The same selected targets work for every family of arriving arms.
Candidates on distinct half-sides live in disjoint parts of the square,
and their outward or inward tails are protected by the signed level.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat

open GuardAnnuli ScreenGates Assign
open scoped Classical

structure Panels (T : PeriodicTriangulation) (out : Bool) (R t η : ℝ)
    (ω : T.V → Bool) where
  size : Size T R t
  pos : 0 < η
  panel : ∀ f : Face, Panel T out R t f
  launch : ∀ f, (panel f).D.Launch η (collar R t) ω

namespace Panels

variable {T : PeriodicTriangulation} {out : Bool} {R t η : ℝ}
  {ω : T.V → Bool} {m : ℕ} {word : Fin m → Bool} {src p : Fin m → List T.V}
  (P : Panels T out R t η ω)

abbrev fronts (f : Face) : Front T.G ω := (P.launch f).front
abbrev Port := Front.Port P.fronts
abbrev node (a : P.Port) := Front.node P.fronts a
abbrev site (a : P.Port) := Front.tip P.fronts a
abbrev rest (a : P.Port) := (P.launch a.1).rest a.2
abbrev point (a : P.Port) := (P.launch a.1).endpoint a.2
abbrev tree (a : P.Port) := (P.launch a.1).expanded a.2

theorem side {i : P.Port} {v : T.V} (hv : v ∈ P.tree i) :
    Side R t i.1 (T.pos v) :=
  (P.panel i.1).zone P.size ((P.launch i.1).expanded_zone i.2 v hv)

theorem disjoint : Pairwise fun i j => Disjoint (P.tree i) (P.tree j) := by
  rintro ⟨f,i⟩ ⟨g,j⟩ h
  by_cases eq : f = g
  · subst g
    exact (P.launch f).disjoint i j fun e => h (by rw [e])
  · exact Set.disjoint_left.mpr fun v hv hw => eq ((P.side (i := ⟨f,i⟩) hv).unique
      (P.side (i := ⟨g,j⟩) hw) P.size.tp)

theorem level_rest (i : P.Port) (v) (hv : v ∈ P.rest i) : 0 < level out R (T.pos v) := by
  have h := (P.launch i.1).rest_above
    (mul_pos P.pos (P.panel i.1).D.pos).le i.2 v hv
  rw [(P.panel i.1).scale,(P.panel i.1).level_eq P.size
    ((P.launch i.1).rest_zone i.2 v hv)] at h
  linarith

theorem bound (i : P.Port) (v) (hv : v ∈ P.tree i) :
    level out R (T.pos v) ≤ η*(8*R)+T.dMax := by
  have h := (P.launch i.1).bound i.2 v hv
  rw [(P.panel i.1).scale,i.1.mesh,(P.panel i.1).level_eq P.size
    ((P.launch i.1).expanded_zone i.2 v hv)] at h
  linarith

theorem cap (i : P.Port) (v) (hv : v ∈ P.tree i) (hh : -T.dMax < level out R (T.pos v)) :
    ‖i.1.view out R (T.pos v) - P.point i‖ < 2*rad η (8*R) (3/4) := by
  have hi : (P.panel i.1).D.b ≤ ((i.1.moved out R T).pos v).re := by
    rw [(P.panel i.1).level_eq P.size ((P.launch i.1).expanded_zone i.2 v hv),
      Strip.b,outer,(P.panel i.1).scale,i.1.mesh]
    linarith [(P.panel i.1).D.shift.1,T.dMax_pos]
  have h := (P.launch i.1).cap i.2 v hv hi
  rw [i.1.position out R T v,(P.panel i.1).scale] at h
  exact h

theorem sep (f g) (h : f ≠ g) (i j) :
    Disjoint ((P.fronts f).tree i) ((P.fronts g).tree j) :=
  (P.disjoint (i := ⟨f,i⟩) (j := ⟨g,j⟩) (fun e => h (congrArg Sigma.fst e))).mono
    Set.subset_union_left Set.subset_union_left

theorem assign (arr : ∀ a, Arrival T out R t (src a))
    (dis : ∀ a b, a ≠ b → (src a).Disjoint (src b))
    (paint : ∀ a, ∀ v ∈ src a, ω v = word a) :
    ∃ (index : Fin m ↪ P.Port) (p : Fin m → List T.V), Paths p ∧
      ∀ a, Via T.G (P.node (index a)) (P.site (index a)) (src a) (p a) := by
  refine Front.assign_all P.fronts P.sep ⟨fun a => (arr a).simple,dis⟩ paint ?_ ?_
  · intro a
    obtain ⟨i,q,hq,h⟩ := (arr a).cover P.size P.panel
    refine ⟨i,q,hq,?_⟩
    change Reroute.Crossing (P.launch i).front.D q
    rwa [(P.launch i).domain]
  · intro a i q h hs
    obtain ⟨r,hr,hc⟩ := (arr a).via P.size (P.panel i.1) (P.launch i.1) i.2 h hs
    refine ⟨i.1,r,hr,?_⟩
    change Reroute.Crossing (P.launch i.1).front.D r
    rwa [(P.launch i.1).domain]

theorem tail_off (i j : P.Port) (v) (hv : v ∈ P.rest i) : v ∉ P.node j := by
  by_cases eq : i = j
  · subst j
    exact (P.launch i.1).unoccupied i.2 v hv
  exact fun h => Set.disjoint_left.mp (P.disjoint (i := i) (j := j) eq) (.inr hv) (.inl h)

theorem spaced {i j : P.Port} (h : i ≠ j) (he : i.1 = j.1) :
    rad η (8*R) (1/2) < |(P.point i).im - (P.point j).im| := by
  rcases i with ⟨f,a⟩
  rcases j with ⟨g,b⟩
  change f = g at he
  subst g
  have hs := (P.launch f).spaced_im a b (fun e => h (by rw [e]))
  rwa [(P.panel f).scale] at hs

end Panels
end PercolationRSW.ArmSweep.Flat
