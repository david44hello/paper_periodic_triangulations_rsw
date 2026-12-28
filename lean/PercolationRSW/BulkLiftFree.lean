-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.BulkLiftWindows

@[expose] public section

/-!
# The bulk matching from free ends

No half-plane condition is needed. The original window bounds keep the
argument continuous separately on each physical half-side.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.BulkLift

open Set GuardAnnuli
open PairOrder (drawing drawing_reverse drawing_joined drawing_disjoint foot window marks
  window_connected window_geometry hit contact foot_view foot_mem marks_mem sort)

variable {T : PeriodicTriangulation} {m n k : ℕ} {a b R t u s L s' L' η δ : ℝ}
  {out : Bool} {f : Face} {x z : ℂ} {l : List T.V}

/-- All eight half-sides avoid the real axis. -/
theorem im_ne_zero (h : Side R t f x) (ht : 0 < t) : x.im ≠ 0 := by
  rcases f with ⟨d,c⟩
  cases d <;> cases c <;> simp [Side,Face.depth,Face.along,Axis.coord,sign] at h <;>
    intro <;> linarith

theorem window_continuous (sc : Scales s L η (8*R) n) (sz : Size T R t)
    (h : FreeEnd T out R t η f z l) : ContinuousOn posAngle (window out R η f z) := by
  have side (x) (hx : x ∈ window out R η f z) := (window_geometry sc sz h hx).1
  have hc : ContinuousOn Complex.arg (window out R η f z) :=
    Complex.continuousOn_arg.mono (fun x hx => Or.inr (im_ne_zero (side x hx) sz.tp))
  by_cases hp : ∃ y ∈ window out R η f z, 0 < y.im
  · obtain ⟨y,hy,hy'⟩ := hp
    exact hc.congr (fun x hx => ite_eq_left
      (Complex.arg_nonneg_iff.mpr (((side y hy).half (side x hx) sz.tp).mp hy').le))
  refine (hc.add (continuousOn_const (c := 2 * Real.pi))).congr ?_
  intro x hx
  have hn : x.im < 0 := lt_of_le_of_ne (not_lt.mp fun h' => hp ⟨x,hx,h'⟩)
    (im_ne_zero (side x hx) sz.tp)
  exact ite_eq_right (Complex.arg_neg_iff.mpr hn).not_ge

variable {paths : Fin m → List T.V} {F G : Fin m → Face} {p q : Fin m → ℂ}

/-- The cap contains every rim contact of the drawing in its window.
The half-side and spacing estimates apply in both half-planes. -/
theorem free_family (sc : Scales s L η (8*R) n) (sz : Size T R t)
    (h : Grid.Free T out R t η paths F p) :
    Family R (fun i => drawing T (paths i)) (fun i => window out R η (F i) (p i)) := by
  refine ⟨sz.rp,fun i => window_connected _ _ _ _ _,fun i => window_continuous sc sz (h.window i),
    fun i x hx => (window_geometry sc sz (h.window i) hx).2.1,?_,?_,?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨hx',_,hi⟩ := window_geometry sc sz (h.window i) hx
    obtain ⟨hy',_,hj⟩ := window_geometry sc sz (h.window j) hy
    have e := hx'.unique hy' sz.tp
    rw [e,abs_le] at hi
    rw [abs_le] at hj
    refine (h.spaced i j hij e).not_ge ?_
    rw [abs_le]
    constructor <;> linarith [Grid.gap sc]
  · rintro i x ⟨hx,he⟩
    obtain ⟨hr,hd⟩ := contact (h.window i) sz hx he
    rw [← foot_view hr]
    exact foot_mem (by linarith [sc.rad_pos (3/4)])
  · intro i
    exact ⟨_,hit (h.window i) (h.walk i),
      (window_geometry sc sz (h.window i) (marks_mem sc out F p i)).2.1⟩

/-- Drawings on reversed inner lists and forward outer lists use the
same physical coordinates and path labels. -/
theorem free_matching (hab : a < b)
    (si : Scales s L η (8*a) n) (so : Scales s' L' δ (8*b) k)
    (ti : Size T a t) (to' : Size T b u)
    (hi : Grid.Free T false a t η (fun i => (paths i).reverse) F p)
    (ho : Grid.Free T true b u δ paths G q) :
    Matching a b (fun i => drawing T (paths i))
      (fun i => window false a η (F i) (p i)) (fun i => window true b δ (G i) (q i)) := by
  have h₁ := free_family si ti hi
  simp only [drawing_reverse] at h₁
  exact ⟨hab,h₁,free_family so to' ho,fun i _ hx _ hy => drawing_joined (ho.walk i) hx.1 hy.1,
    fun i j hij => drawing_disjoint (ho.disjoint i j hij)⟩

theorem free_sorted [NeZero m] (hab : a < b)
    (si : Scales s L η (8*a) n) (so : Scales s' L' δ (8*b) k)
    (ti : Size T a t) (to' : Size T b u)
    (hi : Grid.Free T false a t η (fun i => (paths i).reverse) F p)
    (ho : Grid.Free T true b u δ paths G q) :
    let σ := sort (marks true b G q)
    ∃ j : Fin m, (StrictMono fun i => posAngle (marks false a F p (σ (i + j)))) ∧
      StrictMono fun i => posAngle (marks true b G q (σ i)) :=
  (free_matching hab si so ti to' hi ho).strict (marks_mem si false F p) (marks_mem so true G q)

end PercolationRSW.ArmSweep.Flat.BulkLift
