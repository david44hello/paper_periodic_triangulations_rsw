-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SweepFree
public import PercolationRSW.SlabSplitSweep

@[expose] public section

/-!
# A rectangular sweep near one side of a square

The positive normal points to the right. Both inward and outward
landings will use this same rectangle in rigidly moved coordinates.
The two short edges are free walls. A boundary stub must come from an
edge whose other endpoint also lies between the walls.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat

open GuardAnnuli ScreenGates Reroute

structure Strip (T : PeriodicTriangulation) where
  M : ℝ
  ε : ℝ
  a : ℝ
  c : ℝ
  d : ℝ
  shift : ε ∈ Set.Icc 0 T.dMax
  left : 7*M/8 ≤ a
  deep : a + 20*T.dMax ≤ outer T ε M
  bottom : M/4 ≤ c
  top : d ≤ 3*M/4
  wide : c + 20*T.dMax ≤ d
  generic : ∀ v, (∃ w, T.G.Adj v w) → (T.pos v).re ≠ a ∧ (T.pos v).re ≠ outer T ε M

namespace Strip

variable {T : PeriodicTriangulation} (D : Strip T)

abbrev b := outer T D.ε D.M

def wall (z : ℂ) : Prop := D.c < z.im ∧ z.im < D.d

def belt : Set T.V :=
  {v | D.a < (T.pos v).re ∧ (T.pos v).re < D.b ∧ D.wall (T.pos v)}

def entry : Set T.V := {v | v ∈ D.belt ∧
  ∃ u, T.G.Adj v u ∧ D.wall (T.pos u) ∧ (T.pos u).re < D.a}

def exitSites : Set T.V := {v | v ∈ D.belt ∧
  ∃ u, T.G.Adj v u ∧ D.wall (T.pos u) ∧ D.b < (T.pos u).re}

def graph : SimpleGraph T.V where
  Adj u v := T.G.Adj u v ∧ u ∈ D.belt ∧ v ∈ D.belt
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem step {u v : T.V} (h : T.G.Adj u v) : (T.pos u).re ≤ (T.pos v).re + T.dMax := by
  have a := (Complex.abs_re_le_norm (T.pos u - T.pos v)).trans (T.edge_dist_le_dMax h)
  rw [Complex.sub_re] at a
  linarith [(abs_le.mp a).2]

theorem pos : 0 < D.M := by linarith [D.wide,D.bottom,D.top,T.dMax_pos]

theorem entry_bound {v : T.V} (h : v ∈ D.entry) : (T.pos v).re < D.a + T.dMax := by
  obtain ⟨_,w,e,_,h⟩ := h
  linarith [step e]

theorem exit_bound {v : T.V} (h : v ∈ D.exitSites) : D.b - T.dMax < (T.pos v).re := by
  obtain ⟨_,w,e,_,h⟩ := h
  linarith [step e.symm]

def domain : Domain T.V where
  G := D.graph
  H := D.graph
  region := D.belt
  belt := D.belt
  entry := D.entry
  outer := D.exitSites
  sub := le_refl _
  inside := Set.Subset.refl _
  entry_mem := fun _ h => h.1
  outer_mem := fun _ h => h.1
  separate := Set.disjoint_left.mpr fun _ hx hy => by
    have h : D.a + 20*T.dMax ≤ D.b := D.deep
    linarith [D.entry_bound hx,D.exit_bound hy,T.dMax_pos]
  back := fun hx e _ _ => ⟨e,hx⟩

/-- The only order information used by a local screen concerns other
outer vertices. A displacement of up to two edge lengths is allowed. -/
structure Catalogue where
  n : ℕ
  family : Family T.V n
  drawing : Drawing D.domain family
  shield : family.Shield
  seen : ∀ i v, v ∈ family.seen i ↔ v ∈ drawing.right i ∨ v ∈ family.path i
  nested : ∀ i j, i < j → (family.path i).Disjoint (family.path j) → family.seen i ⊆ family.seen j
  order : ∀ i u, u ∈ D.exitSites → ∀ v, T.G.Adj u v → D.wall (T.pos v) → D.b < (T.pos v).re →
    (u ∈ family.seen i → (T.pos v).im - (T.pos (family.tip i)).im ≤ 2*T.dMax) ∧
    (u ∉ family.seen i → -2*T.dMax ≤ (T.pos v).im - (T.pos (family.tip i)).im)

end Strip
end PercolationRSW.ArmSweep.Flat
