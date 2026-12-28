-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RigidMotion
public import PercolationRSW.FlatLeg
public import PercolationRSW.SweepUnion

@[expose] public section

/-!
# The eight half-sides of a square

Coordinates are in a frame centred at zero. The extra cuts at the four
midpoints make each open half-side lie entirely in one open half-plane.
Take M = 8R. Each strip is seen in its own direct rigid frame with exit
line at M, whether the original direction is inward or outward.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat

open GuardAnnuli Annular PeriodicTriangulation
open Real (pi)

inductive Axis
  | east | north | west | south
  deriving DecidableEq, Fintype

abbrev Face := Axis × Bool

def sign (b : Bool) (x : ℝ) := if b then x else -x

def Axis.coord : Axis → ℂ → ℂ
  | .east, z => z
  | .north, z => ⟨z.im,-z.re⟩
  | .west, z => -z
  | .south, z => ⟨-z.im,z.re⟩

def Axis.back : Axis → ℂ → ℂ
  | .east, z => z
  | .north, z => ⟨-z.im,z.re⟩
  | .west, z => -z
  | .south, z => ⟨z.im,-z.re⟩

def Axis.angle : Axis → ℝ
  | .east => 0
  | .north => pi/2
  | .west => pi
  | .south => -(pi/2)

def Axis.opposite : Axis → Axis
  | .east => .west
  | .north => .south
  | .west => .east
  | .south => .north

@[simp] theorem Axis.coord_back (e : Axis) (z : ℂ) : e.coord (e.back z) = z := by
  cases e <;> simp [coord,back]

@[simp] theorem Axis.back_coord (e : Axis) (z : ℂ) : e.back (e.coord z) = z := by
  cases e <;> simp [coord,back]

@[simp] theorem Axis.box_coord (e : Axis) (z : ℂ) : box (e.coord z) = box z := by
  cases e <;> simp [coord,box,max_comm]

theorem Axis.coord_sub (e : Axis) (z w : ℂ) : e.coord (z-w) = e.coord z - e.coord w := by
  cases e <;> apply Complex.ext <;> simp [coord] <;> ring

theorem Axis.frame_eq (e : Axis) (z w : ℂ) : frame e.angle w z = e.coord (z-w) := by
  cases e <;> apply Complex.ext <;>
    simp [frame,angle,coord,Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im]

namespace Face

variable (f : Face) (out : Bool) (R t : ℝ) (z : ℂ)

def depth := (f.1.coord z).re
def along := sign f.2 (f.1.coord z).im
def point := f.1.back ⟨R,sign f.2 t⟩
def corner (b : Bool) := f.point R (if b then R else 0)
def direction := if out then f.1 else f.1.opposite
def origin := (f.direction out).back ⟨sign out R - 8*R,-4*R⟩
def view := frame (f.direction out).angle (f.origin out R) z
def lo := if f.2 = out then 4*R else 3*R
def hi := if f.2 = out then 5*R else 4*R

theorem view_eq :
    f.view out R z = ⟨8*R + sign out (f.depth z - R), 4*R + sign (f.2 == out) (f.along z)⟩ := by
  rw [view,Axis.frame_eq,Axis.coord_sub,origin,Axis.coord_back]
  rcases f with ⟨e,b⟩
  cases e <;> cases b <;> cases out <;> apply Complex.ext <;>
    simp [direction,Axis.opposite,depth,along,sign,Axis.coord] <;> ring

theorem wall_iff :
    f.lo out R + t < (f.view out R z).im ∧ (f.view out R z).im < f.hi out R - t ↔
      t < f.along z ∧ f.along z < R - t := by
  rw [view_eq]
  rcases f with ⟨e,b⟩
  cases b <;> cases out <;> simp [lo,hi,sign] <;> grind

def moved (T : PeriodicTriangulation) := T.reframe (f.direction out).angle (f.origin out R)

theorem position (T : PeriodicTriangulation) (v : T.V) :
    (f.moved out R T).pos v = f.view out R (T.pos v) := T.reframe_pos_eq_frame _ _ _

@[simp] theorem mesh (T : PeriodicTriangulation) :
    (f.moved out R T).dMax = T.dMax := T.reframe_dMax _ _

theorem interval (hr : 0 < R) : 2*R ≤ f.lo out R ∧ f.hi out R ≤ 6*R ∧ f.hi out R = f.lo out R + R := by
  unfold lo hi
  split <;> refine ⟨?_,?_,?_⟩ <;> linarith

end Face

/-- The absolute strip thickness is t. The same bounds allow a separate
generic displacement on each face. -/
structure Panel (T : PeriodicTriangulation) (out : Bool) (R t : ℝ) (f : Face) where
  D : Strip (f.moved out R T)
  scale : D.M = 8*R
  inner : 8*R - 6*t ≤ D.a ∧ D.a ≤ 8*R - 5*t
  lower : D.c = f.lo out R + 12*t
  upper : D.d = f.hi out R - 12*t

def collar (R t : ℝ) := 8*R + t

structure Size (T : PeriodicTriangulation) (R t : ℝ) : Prop where
  mesh : 100*T.dMax ≤ t
  small : 1000*t ≤ R

end PercolationRSW.ArmSweep.Flat
