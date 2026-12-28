-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairOrderWindows
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Sorting the outer windows orders both rims

Only the outer representatives are used to define the permutation. The
order on all the inner representatives follows from the planar crossing
test. The same permutation works for the full windows, including contacts
that were discarded by trimming.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.PairOrder

open Set GuardAnnuli

variable {m : ℕ} {r R : ℝ} {A U V : Fin m → Set ℂ} {i j : Fin m}
  {σ : Equiv.Perm (Fin m)} {p q : Fin m → ℂ} {x y : ℂ}

/-- The angles of *every* pair of points in distinct windows occur in order. -/
def Ordered (W : Fin m → Set ℂ) (σ : Equiv.Perm (Fin m)) : Prop :=
  ∀ ⦃i j⦄, i < j → ∀ x ∈ W (σ i), ∀ y ∈ W (σ j), posAngle x < posAngle y

theorem Ordered.strict (h : Ordered U σ) (hp : ∀ i, p i ∈ U i) :
    StrictMono (fun i => posAngle (p (σ i))) :=
  fun _ _ hij => h hij _ (hp _) _ (hp _)

/-- The permutation sends a sorted index to the original path label. -/
def sort (p : Fin m → ℂ) : Equiv.Perm (Fin m) := Tuple.sort (posAngle ∘ p)

structure Matching (r R : ℝ) (A U V : Fin m → Set ℂ) : Prop where
  lt : r < R
  inner : Family r A U
  outer : Family R A V
  passes : ∀ i, Pass r R (A i)
  disjoint : ∀ i j, i ≠ j → Disjoint (A i) (A j)

namespace Matching

variable (H : Matching r R A U V)

include H

/-- For any two arms, the two windows compare the same way on both rims. -/
theorem inner_lt (hij : i ≠ j) (hx : x ∈ V i) (hy : y ∈ V j)
    (h : posAngle x ≤ posAngle y) :
    ∀ a ∈ U i, ∀ b ∈ U j, posAngle a < posAngle b := by
  have hout : rank x < rank y :=
    (H.outer.ne hij hx hy).lt_or_gt.resolve_right fun he =>
      h.not_gt (angle_lt (H.outer.upper j y hy) (H.outer.upper i x hx) he)
  intro a ha b hb
  apply angle_lt (H.inner.upper i a ha) (H.inner.upper j b hb)
  exact (H.inner.ne hij ha hb).lt_or_gt.resolve_right fun he =>
    Pass.no_flip H.inner.pos H.lt (H.passes i) (H.passes j) (H.disjoint i j hij)
      (H.inner.before hij.symm hb ha he) (H.outer.before hij hx hy hout)

/-- Any sorting of any choice of outer representatives orders both full windows. -/
theorem of_sorted (hp : ∀ i, p i ∈ V i) (hs : Monotone (fun i => posAngle (p (σ i)))) :
    Ordered U σ ∧ Ordered V σ := by
  constructor
  · exact fun _ _ hij => H.inner_lt (σ.injective.ne hij.ne) (hp _) (hp _) (hs hij.le)
  · intro i j hij x hx y hy
    have hne := σ.injective.ne hij.ne
    have hr : rank (p (σ i)) < rank (p (σ j)) :=
      (H.outer.ne hne (hp _) (hp _)).lt_or_gt.resolve_right fun he =>
        (hs hij.le).not_gt (angle_lt (H.outer.upper _ _ (hp _)) (H.outer.upper _ _ (hp _)) he)
    exact angle_lt (H.outer.upper _ _ hx) (H.outer.upper _ _ hy)
      (H.outer.order hne (hp _) (hp _) hr x hx y hy)

theorem sorted (hp : ∀ i, p i ∈ V i) : Ordered U (sort p) ∧ Ordered V (sort p) :=
  H.of_sorted hp (Tuple.monotone_sort (posAngle ∘ p))

/-- In particular, every contact with either square is in strict order. -/
theorem contacts (hp : ∀ i, p i ∈ V i) :
    Ordered (fun i => rim r (A i)) (sort p) ∧ Ordered (fun i => rim R (A i)) (sort p) := by
  obtain ⟨hi,ho⟩ := H.sorted hp
  exact ⟨fun _ _ hij x hx y hy => hi hij x (H.inner.covers _ hx) y (H.inner.covers _ hy),
    fun _ _ hij x hx y hy => ho hij x (H.outer.covers _ hx) y (H.outer.covers _ hy)⟩

theorem strict (hq : ∀ i, q i ∈ U i) (hp : ∀ i, p i ∈ V i) :
    StrictMono (fun i => posAngle (q (sort p i))) ∧
      StrictMono (fun i => posAngle (p (sort p i))) :=
  ⟨(H.sorted hp).1.strict hq,(H.sorted hp).2.strict hp⟩

end Matching

variable {T : PeriodicTriangulation} {t u η δ s L s' L' : ℝ} {n k : ℕ}
  {paths : Fin m → List T.V} {f g : Fin m → Face} {z w : Fin m → ℂ}

/-- The free ends may use different precisions, thicknesses and scale
windows. The inner certificate is on the reversed list of each arm. -/
theorem free_matching (hr : r < R)
    (si : Scales s L η (8*r) n) (so : Scales s' L' δ (8*R) k)
    (ti : Size T r t) (to' : Size T R u)
    (hi : Grid.Free T false r t η (fun i => (paths i).reverse) f z)
    (ho : Grid.Free T true R u δ paths g w)
    (hh : ∀ i, ∀ v ∈ paths i, 0 < (T.pos v).im) :
    Matching r R (fun i => drawing T (paths i))
      (fun i => window false r η (f i) (z i)) (fun i => window true R δ (g i) (w i)) := by
  have h₁ := free_family si ti hi (fun i v hv => hh i v (List.mem_reverse.mp hv))
  simp only [drawing_reverse] at h₁
  have h₂ := free_family so to' ho hh
  refine ⟨hr,h₁,h₂,?_,fun i j hij => drawing_disjoint (ho.disjoint i j hij)⟩
  intro i
  obtain ⟨x,hx,_,hrx⟩ := h₁.meets i
  obtain ⟨y,hy,_,hry⟩ := h₂.meets i
  exact Pass.of_joined hr (fun z hz => (drawing_upper (hh i) z hz).le)
    hrx hry (drawing_joined (ho.walk i) hx hy)

def marks (out : Bool) (R : ℝ) (f : Fin m → Face) (z : Fin m → ℂ) (i : Fin m) : ℂ :=
  foot out R (f i) (z i).im

theorem marks_mem (sc : Scales s L η (8*R) n) (out : Bool) (f : Fin m → Face)
    (z : Fin m → ℂ) (i : Fin m) :
    marks out R f z i ∈ window out R η (f i) (z i) :=
  foot_mem (by rw [sub_self,abs_zero]; linarith [sc.rad_pos (3/4)])

/-- No order assumption on the original path labels, vertices or colors. -/
theorem free_sorted (hr : r < R)
    (si : Scales s L η (8*r) n) (so : Scales s' L' δ (8*R) k)
    (ti : Size T r t) (to' : Size T R u)
    (hi : Grid.Free T false r t η (fun i => (paths i).reverse) f z)
    (ho : Grid.Free T true R u δ paths g w)
    (hh : ∀ i, ∀ v ∈ paths i, 0 < (T.pos v).im) :
    let σ := sort (marks true R g w)
    StrictMono (fun i => posAngle (marks false r f z (σ i))) ∧
      StrictMono (fun i => posAngle (marks true R g w (σ i))) :=
  (free_matching hr si so ti to' hi ho hh).strict
    (marks_mem si false f z) (marks_mem so true g w)

end PercolationRSW.ArmSweep.Flat.PairOrder
