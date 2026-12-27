-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RouteScale
public import PercolationRSW.RouteTube
public import PercolationRSW.RouteAnglesBulk

@[expose] public section

/-!
# From the two families of paid routes to the prescribed rays

Each end meets its own bar, and the old paths keep the two bars connected.
The same permutation is applied to the arms and their colours. The result
of this step is the exact bare event for the permuted word.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Road

open GuardAnnuli Grid PairOrder RadialArm PeriodicTriangulation
open Grid.Both (Valid Joined)
open Annular (Ends Linked CrossingSet)
open Annular.Turn (Chart Bare)
open scoped Classical

variable {T : PeriodicTriangulation} {out half : Bool} {m n k : ℕ}
  {R h s L a b α ε η : ℝ} {i : Fin m} {x : T.V}
  {u v : Grid.Index m η} {θ ψ B D : Fin m → ℝ} {A : Fin m → AngleArc}
  {ω : T.V → Bool} {word : Fin m → Bool}

def paid (T : PeriodicTriangulation) (half out : Bool) (R ε : ℝ)
    (u : Grid.Index m η) (θ B : Fin m → ℝ) (word : Fin m → Bool) (i : Fin m) :=
  RouteTube.event T out R (B i) u i (area half out u θ ε i) (endZone out (θ i) ε) (word i)

def plane (half : Bool) : Set ℂ := if half then rotHalfPlane 0 else Set.univ

def ends (half : Bool) (A : Fin m → AngleArc) : Ends m :=
  if half then Annular.halfEnds 0 0 A else Annular.bulkEnds 0 A

theorem plane_mem {z : ℂ} : z ∈ plane half ↔ InDomain half z := by
  cases half <;> simp [plane,rotHalfPlane,InDomain]

theorem chart (g : Pattern A α ε) (half : Bool) :
    Chart 0 (plane half) 0 α A (ends half A) := by
  cases half
  · exact Annular.Turn.chart_bulk 0 g.bulk le_rfl
  · simpa [plane,ends] using Annular.Turn.chart_half 0 0 g.upper le_rfl

theorem axis (half : Bool) (A : Fin m → AngleArc) (i : Fin m) :
    (ends half A).axis i = RadialArm.mid (A i) := by
  cases half <;> simp [ends,Annular.bulkEnds,Annular.halfEnds]

theorem foot {j : Fin m} (H : ray (θ i) = ray ((ends half A).axis j)) (r : ℝ) :
    rayFoot ((ends half A).axis j) 0 r = (r : ℂ) * ray (θ i) := by
  rw [H,rayFoot,zero_add,mul_comm]
  rfl

theorem in_sector (g : Pattern A α ε) {j : Fin m}
    (hr : 0 < R) (hx : x ∈ sites T half out R ε u θ B i)
    (hw : if out then 32*R/9 ≤ ‖T.pos x‖ else ‖T.pos x‖ ≤ 9*R/32)
    (ht : ray (θ i) = ray ((ends half A).axis j)) :
    T.pos x ∈ (ends half A).area j := by
  have h := confined hr hx hw
  have hpos : 0 < ‖T.pos x‖ := by
    cases out
    · linarith [(inner_bounds hr hx).1]
    · exact hr.trans (outer_bounds hr hx).1
  apply (chart g half).disk hpos g.bulk.1 g.small g.narrow
  rw [foot ht]
  linarith [mul_pos g.pos hpos]

/-- The route with its actual intersection on an arbitrary compatible bar. -/
structure Link (T : PeriodicTriangulation) (half out : Bool) (R ε : ℝ)
    (u : Grid.Index m η) (θ B : Fin m → ℝ) (word : Fin m → Bool) (i : Fin m)
    (ω : T.V → Bool) (bar : List T.V) (W : Set T.V) : Prop where
  chain : Linked T W
  inside : ∀ v ∈ W, v ∈ sites T half out R ε u θ B i
  color : ∀ v ∈ W, ω v = word i
  close : ∃ v ∈ W, T.pos v ∈ RouteTube.scaled R (endZone out (θ i) ε)
  hit : ∃ v ∈ bar, v ∈ W

theorem link {paths : Fin m → List T.V} {c : Bool} {σ : T.V → Bool}
    (bar : Bar T out R u paths i c σ) (h : ω ∈ paid T half out R ε u θ B word i) :
    ∃ W, Link T half out R ε u θ B word i ω bar.path W := by
  obtain ⟨W,hw,hm,hc,hit⟩ := RouteTube.realize_any h
  obtain ⟨x,hx,hx'⟩ := hit bar
  exact ⟨W,hw,fun v hv => (hm v hv).1,fun v hv => (hm v hv).2,hc,x,hx',hx⟩

variable {W : Set T.V} {bar : List T.V} {j : Fin m}

theorem Link.near (e : Link T half false a ε u θ B word i ω bar W)
    (ha : 0 < a) (ht : ray (θ i) = ray ((ends half A).axis j)) :
    ∃ x ∈ W, ‖T.pos x - 0‖ < 6*(a/32) ∧
      ‖T.pos x - rayFoot ((ends half A).axis j) 0 (6*(a/32))‖ < 4*ε*(6*(a/32)) := by
  obtain ⟨x,hx,hv⟩ := e.close
  have h := endpoint (θ := θ) (i := i) ha hv
  simpa only [sub_zero,foot ht,show 6*(a/32) = 3*a/16 by ring] using
    (show ∃ x ∈ W, ‖T.pos x‖ < 3*a/16 ∧
      ‖T.pos x - ((3*a/16 : ℝ) : ℂ)*ray (θ i)‖ < 4*ε*(3*a/16) from ⟨x,hx,h⟩)

theorem Link.far (e : Link T half true b ε v ψ D word i ω bar W)
    (hb : 0 < b) (ht : ray (ψ i) = ray ((ends half A).axis j)) :
    ∃ x ∈ W, 32*b/6 ≤ ‖T.pos x - 0‖ ∧
      ‖T.pos x - rayFoot ((ends half A).axis j) 0 (32*b/6)‖ < 4*ε*(32*b/6) := by
  obtain ⟨x,hx,hv⟩ := e.close
  have h := endpoint (θ := ψ) (i := i) hb hv
  refine ⟨x,hx,?_⟩
  rw [sub_zero,foot ht,show 32*b/6 = 16*b/3 by ring]
  exact ⟨le_of_lt h.1,h.2⟩

theorem old_bounds (e : Joined T half a b h word u v ω) (ha : Valid T a h η s L n)
    (hb : Valid T b h η s L k) (hab : 4*a ≤ b) (hx : x ∈ e.arm i) :
    3*a/4 ≤ ‖T.pos x‖ ∧ ‖T.pos x‖ ≤ 5*b/2 := by
  obtain ⟨hl,hu⟩ := (Finset.mem_filter.mp (e.mem_band ha hb hab hx)).2
  exact ⟨hl.trans (box_low _),(box_high _).trans (by linarith [hb.size.rp])⟩

theorem incident (h : x ∈ sites T half out R ε u θ B i) : ∃ w, T.G.Adj x w :=
  ArmSweep.Square.incident_of_ball (Finset.mem_filter.mp h).1

end PercolationRSW.ArmSweep.Flat.Road
