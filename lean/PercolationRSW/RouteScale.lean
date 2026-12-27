-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RouteData
public import PercolationRSW.PairBars

@[expose] public section

/-!
# Clearance and support of the scaled routes

These bounds are stated on the entire support of each paid event,
including all endpoint edges. This permits local Harris at the bars.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Road

open GuardAnnuli Grid PairOrder
open Grid.Both (Valid)

variable {T : PeriodicTriangulation} {out half : Bool} {m : ℕ}
  {R h s L a b ε η : ℝ} {i j : Fin m} {x : T.V}
  {u v : Grid.Index m η} {θ ψ B D : Fin m → ℝ}

def area (half out : Bool) (u : Grid.Index m η) (θ : Fin m → ℝ) :=
  tube half out (gridPoint out 1 u) θ η

def sites (T : PeriodicTriangulation) (half out : Bool) (R ε : ℝ)
    (u : Grid.Index m η) (θ B : Fin m → ℝ) (i : Fin m) : Finset T.V :=
  RouteTube.sites T R (B i) (area half out u θ ε i)

theorem decompose (hx : x ∈ sites T half out R ε u θ B i) :
    ∃ z ∈ area half out u θ ε i, (R : ℂ)*z = T.pos x :=
  RouteTube.sites_spec hx

theorem disjoint_at (hr : 0 < R) (half out : Bool) (ε : ℝ)
    (u : Grid.Index m η) (θ B : Fin m → ℝ) :
    Pairwise fun i k => Disjoint (sites T half out R ε u θ B i) (sites T half out R ε u θ B k) := by
  intro i k hik
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨z,hz,he⟩ := decompose hx
  obtain ⟨w,hw,hf⟩ := decompose hy
  have eq := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (he.trans hf.symm)
  subst w
  exact Set.disjoint_left.mp (disjoint half out (gridPoint out 1 u) θ η ε hik) hz hw

theorem view_distance (out : Bool) (u : Grid.Index m η) (i : Fin m)
    (hr : 0 < R) (z : ℂ) :
    ‖(faces u i).view out R ((R : ℂ)*z) - rounded R u i‖ =
      R * ‖z - gridPoint out 1 u i‖ := by
  rw [← gridPoint_view out R u i,Face.view,Face.view,Annular.norm_frame_sub_frame,
    gridPoint_eq,← mul_sub,scaled _ hr.le]

theorem outside (hr : 0 < R) (half out : Bool) (ε t : ℝ)
    (u : Grid.Index m η) (θ B : Fin m → ℝ) :
    Outside T out R t u (sites T half out R ε u θ B) := by
  intro i x hx
  obtain ⟨z,hz,hp⟩ := decompose hx
  constructor
  · have he := hz.1.2.1
    rw [← hp,level,box_scaled _ hr.le]
    cases out <;> simp [level,sign] at he ⊢ <;> linarith [mul_lt_mul_of_pos_left he hr,T.dMax_pos]
  · intro j hij _
    have hd := (Set.mem_iInter.mp hz.2 j hij).1
    rw [← hp,view_distance _ _ _ hr,PairOrder.rad_scale]
    linarith [mul_lt_mul_of_pos_left hd hr]

theorem domain (hr : 0 < R) (hx : x ∈ sites T half out R ε u θ B i) :
    InDomain half (T.pos x) := by
  intro hh
  obtain ⟨z,hz,hp⟩ := decompose hx
  rw [← hp,Complex.im_ofReal_mul]
  exact mul_pos hr (hz.1.1 hh)

theorem inner_bounds (hr : 0 < R) (hx : x ∈ sites T half false R ε u θ B i) :
    R/8 < ‖T.pos x‖ ∧ ‖T.pos x‖ < 3*R/2 := by
  obtain ⟨z,hz,hp⟩ := decompose hx
  have h : 1/8 < ‖z‖ ∧ ‖z‖ < 3/2 := hz.1.2.2.1
  rw [← hp,scaled _ hr.le]
  constructor <;> linarith [mul_lt_mul_of_pos_left h.1 hr,mul_lt_mul_of_pos_left h.2 hr]

theorem outer_bounds (hr : 0 < R) (hx : x ∈ sites T half true R ε u θ B i) :
    R < ‖T.pos x‖ ∧ ‖T.pos x‖ < 20*R/3 := by
  obtain ⟨z,hz,hp⟩ := decompose hx
  have h : 1 < ‖z‖ ∧ ‖z‖ < 20/3 := hz.1.2.2.1
  rw [← hp,scaled _ hr.le]
  constructor <;> linarith [mul_lt_mul_of_pos_left h.1 hr,mul_lt_mul_of_pos_left h.2 hr]

theorem separate (ha : 0 < a) (hab : 4*a ≤ b) (half : Bool) (ε : ℝ)
    (u v : Grid.Index m η) (θ ψ B D : Fin m → ℝ) :
    Pairwise fun i k => Disjoint
      (sites T half false a ε u θ B i ∪ sites T half true b ε v ψ D i)
      (sites T half false a ε u θ B k ∪ sites T half true b ε v ψ D k) := by
  have hb : 0 < b := by linarith
  have sep (i k) : Disjoint (sites T half false a ε u θ B i)
      (sites T half true b ε v ψ D k) :=
    Finset.disjoint_left.mpr fun _ hx hy => by linarith [(inner_bounds ha hx).2,(outer_bounds hb hy).1]
  intro i k hik
  rw [Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.disjoint_union_right]
  exact ⟨⟨disjoint_at ha half false ε u θ B hik,sep i k⟩,
    (sep k i).symm,disjoint_at hb half true ε v ψ D hik⟩

theorem confined (hr : 0 < R) (hx : x ∈ sites T half out R ε u θ B i)
    (hw : if out then 32*R/9 ≤ ‖T.pos x‖ else ‖T.pos x‖ ≤ 9*R/32) :
    ‖T.pos x - (‖T.pos x‖ : ℂ) * ray (θ i)‖ < ε * ‖T.pos x‖ := by
  obtain ⟨z,hz,hp⟩ := decompose hx
  rw [← hp,scaled _ hr.le] at hw ⊢
  have h' : ‖z - (‖z‖ : ℂ)*ray (θ i)‖ < ε*‖z‖ := by
    apply Or.resolve_left hz.1.2.2.2
    intro h
    cases out <;> simp at hw h <;> linarith [mul_lt_mul_of_pos_left h hr]
  rw [Complex.ofReal_mul,mul_assoc,← mul_sub,scaled _ hr.le]
  linarith [mul_lt_mul_of_pos_left h' hr]

theorem endpoint (hr : 0 < R) (hz : T.pos x ∈ RouteTube.scaled R (endZone out (θ i) ε)) :
    let t := if out then 16*R/3 else 3*R/16
    (if out then t < ‖T.pos x‖ else ‖T.pos x‖ < t) ∧
      ‖T.pos x - (t : ℂ)*ray (θ i)‖ < 4*ε*t := by
  obtain ⟨z,hz,hp⟩ := hz
  rw [← hp,scaled _ hr.le]
  cases out
  · change ‖z‖ < 3/16 ∧ ‖z - (3/16 : ℂ)*ray (θ i)‖ < 4*ε*(3/16) at hz
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [show ((3*R/16 : ℝ) : ℂ) = (R : ℂ)*(3/16) by push_cast; ring,
      mul_assoc,← mul_sub,scaled _ hr.le]
    constructor <;> linarith [mul_lt_mul_of_pos_left hz.1 hr,mul_lt_mul_of_pos_left hz.2 hr]
  · change 16/3 < ‖z‖ ∧ ‖z - (16/3 : ℂ)*ray (θ i)‖ < 4*ε*(16/3) at hz
    simp only [↓reduceIte]
    rw [show ((16*R/3 : ℝ) : ℂ) = (R : ℂ)*(16/3) by push_cast; ring,
      mul_assoc,← mul_sub,scaled _ hr.le]
    constructor <;> linarith [mul_lt_mul_of_pos_left hz.1 hr,mul_lt_mul_of_pos_left hz.2 hr]

end PercolationRSW.ArmSweep.Flat.Road
