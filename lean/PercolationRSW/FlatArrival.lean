-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatRoom
public import PercolationRSW.FlatAnchor

@[expose] public section

/-!
# Arrivals and free ends at an inner or outer square

The source is stopped between one and three edge lengths short of the
target. The coloured arm can be restricted to either half-plane. Only
the terminal region is allowed to change.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat

open GuardAnnuli ScreenGates Reroute Assign

def level (out : Bool) (R : ℝ) (z : ℂ) := sign out (box z - R)

structure Arrival (T : PeriodicTriangulation) (out : Bool) (R t : ℝ) (l : List T.V) : Prop where
  simple : l.Nodup
  walk : IsVertexWalk T.G l
  start : ∃ v ∈ l.head?, level out R (T.pos v) ≤ -10*t
  below : ∀ v ∈ l, level out R (T.pos v) ≤ -T.dMax
  finish : ∃ v ∈ l, -3*T.dMax ≤ level out R (T.pos v)
  away : ∀ v ∈ l, Away R t (T.pos v)

/-- The point z is in the coordinates of the panel. -/
structure FreeEnd (T : PeriodicTriangulation) (out : Bool) (R t η : ℝ)
    (f : Face) (z : ℂ) (l : List T.V) : Prop where
  face : z.re = 8*R
  margin : f.lo out R + 12*t + rad η (8*R) (1/8) / 2 < z.im ∧
    z.im < f.hi out R - 12*t - rad η (8*R) (1/8) / 2
  suffix : ∃ w, w <:+ l ∧ Across (f.moved out R T) 0 η (8*R) z w ∧
    (∀ v ∈ w, ‖f.view out R (T.pos v) - z‖ < rad η (8*R) (3/4)) ∧
    ∃ hl : 2 ≤ w.length, z ∈ closedSeg (f.view out R (T.pos w[0])) (f.view out R (T.pos w[1]))
  cap : ∀ v ∈ l, -T.dMax < level out R (T.pos v) →
    Side R t f (T.pos v) ∧ ‖f.view out R (T.pos v) - z‖ < 2*rad η (8*R) (3/4)
  bound : ∀ v ∈ l, level out R (T.pos v) ≤ η*(8*R) + T.dMax

structure Served (T : PeriodicTriangulation) (out : Bool) (R t η : ℝ)
    (ω : T.V → Bool) {m : ℕ} (word : Fin m → Bool) (original paths : Fin m → List T.V)
    (f : Fin m → Face) (z : Fin m → ℂ) : Prop extends Paths paths where
  head : ∀ a, (paths a).head? = (original a).head?
  walk : ∀ a, IsVertexWalk T.G (paths a)
  color : ∀ a, ∀ v ∈ paths a, ω v = word a
  support : ∀ a, ∀ v ∈ paths a, v ∈ original a ∨
    (Side R t (f a) (T.pos v) ∧ ∃ u ∈ original a, Side R t (f a) (T.pos u))
  window : ∀ a, FreeEnd T out R t η (f a) (z a) (paths a)
  spaced : ∀ i j, i ≠ j → f i = f j → rad η (8*R) (1/2) < |(z i).im - (z j).im|

variable {T : PeriodicTriangulation} {R t η : ℝ} {out : Bool} {f : Face}
  {ω : T.V → Bool} {u v : T.V} {l : List T.V}

theorem Panel.level_eq (P : Panel T out R t f) (ht : Size T R t)
    (h : P.D.zone (collar R t) v) :
    ((f.moved out R T).pos v).re = 8*R + level out R (T.pos v) := by
  rw [f.position, f.view_eq,level, (P.zone ht h).depth ht.tp]

theorem Arrival.cover (h : Arrival T out R t l) (ht : Size T R t)
    (P : ∀ i, Panel T out R t i) :
    ∃ i, ∃ q ⊆ l, Crossing (P i).D.domain q := by
  obtain ⟨v,hv,hnear⟩ := h.finish
  obtain ⟨f,hx,hy,hy'⟩ := Face.exists_depth (T.pos v)
  obtain ⟨u,hh,hu⟩ := h.start
  exact ⟨f,Strip.leg (D := (P f).D) (H := collar R t) hh ((P f).not_start ht hu) h.walk h.simple
    (fun x hx => (P f).safe ht (h.below x hx) (h.away x hx))
    ⟨v,hv,(P f).reached ht (h.away v hv) hx hy hy' hnear (h.below _ hv)⟩⟩

theorem Arrival.via (h : Arrival T out R t l) (ht : Size T R t)
    (P : Panel T out R t f) (A : P.D.Launch η (collar R t) ω)
    (i : Fin A.front.k) {p : List T.V}
    (hv : Via T.G (A.front.tree i) (A.front.site i) l p) (hp : p.Nodup) :
    ∃ q ⊆ p, Crossing P.D.domain q := by
  obtain ⟨u,hh,hu⟩ := h.start
  exact Strip.leg_via (D := P.D) (H := collar R t) (S := A.front.tree i) hh (P.not_start ht hu) h.walk
    (fun v hv => P.safe ht (h.below v hv) (h.away v hv)) (A.zone i) (A.reached i) hv hp

end PercolationRSW.ArmSweep.Flat
