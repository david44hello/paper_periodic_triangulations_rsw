-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Crossings and arms in critical site percolation

The site colours are independent, with black and white equally likely.
Assume the large rectangle bounds for continuous crossings of the black
set, its representation by site and fixed faces, and Reimer's inequality
for events depending on finitely many sites. The conclusions give bounds
for vertex crossings, circuits and arms in the plane and arm estimates
in half-planes.
-/

namespace PercolationRSW

open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory ProbabilityTheory

/-! ## Periodic triangulations and site colours -/

noncomputable def triSignedArea (v : Fin 3 → ℂ) : ℝ :=
  ((v 1 - v 0).re * (v 2 - v 0).im - (v 1 - v 0).im * (v 2 - v 0).re) / 2

noncomputable def triDiam (v : Fin 3 → ℂ) : ℝ :=
  max (‖v 1 - v 2‖) (max (‖v 2 - v 0‖) (‖v 0 - v 1‖))

/-- Closed Euclidean triangle (convex hull of `v 0, v 1, v 2`). -/
def closedTriangle (v : Fin 3 → ℂ) : Set ℂ :=
  {z | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
    z = (a : ℂ) * v 0 + (b : ℂ) * v 1 + (c : ℂ) * v 2}

/-- Strictly positive barycentric combinations of `v 0, v 1, v 2`. For noncollinear vertices, as ensured for faces by `tri_pos_area`, this is the open Euclidean triangle. -/
def openTriangle (v : Fin 3 → ℂ) : Set ℂ :=
  {z | ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
    z = (a : ℂ) * v 0 + (b : ℂ) * v 1 + (c : ℂ) * v 2}

/-- Closed Euclidean segment `[z, w]` in `ℂ`. -/
def closedSeg (z w : ℂ) : Set ℂ :=
  {p | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * w}

/-- Open Euclidean segment `(z, w)` in `ℂ`. -/
def openSeg (z w : ℂ) : Set ℂ :=
  {p | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * w}

/-- A straight-line triangulation with two independent periods and finitely many faces up to
translation. The vertex set may include isolated vertices, which cannot occur on walks with edges. -/
structure PeriodicTriangulation where
  /-- Primal vertex set `V`. -/
  V : Type
  [countableV : Countable V]
  [decEqV : DecidableEq V]
  /-- Primal simple graph `G = (V, E)`. -/
  G : SimpleGraph V
  /-- Straight-line vertex positions in `ℂ`. -/
  pos : V → ℂ
  pos_injective : Function.Injective pos
  /-- Triangle (face) set `F`. -/
  F : Type
  [countableF : Countable F]
  [decEqF : DecidableEq F]
  /-- Three vertices of each triangle in positive (counterclockwise) cyclic order. -/
  triVerts : F → Fin 3 → V
  /-- Every triangle has pairwise adjacent vertices in `G`. -/
  tri_adj : ∀ (t : F) (i j : Fin 3), i ≠ j → G.Adj (triVerts t i) (triVerts t j)
  /-- Every triangle is nondegenerate and positively oriented (`signedArea > 0`). -/
  tri_pos_area : ∀ t : F, 0 < triSignedArea (fun j => pos (triVerts t j))
  /-- Open triangles are pairwise disjoint. -/
  openTri_disjoint : ∀ t u : F, t ≠ u →
    Disjoint (openTriangle (fun j => pos (triVerts t j)))
             (openTriangle (fun j => pos (triVerts u j)))
  /-- Closed triangles tile `ℂ`. -/
  closedTri_cover : ∀ z : ℂ, ∃ t : F, z ∈ closedTriangle (fun j => pos (triVerts t j))
  /-- Distinct primal open edges are disjoint. -/
  edges_planar : ∀ {u₁ v₁ u₂ v₂ : V}, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
    s(u₁, v₁) ≠ s(u₂, v₂) → Disjoint (openSeg (pos u₁) (pos v₁)) (openSeg (pos u₂) (pos v₂))
  /-- Every oriented primal edge appears on a unique triangle side (so every undirected edge is
  shared by exactly two triangles with opposite orientations). -/
  edge_two_faces : ∀ {u v : V}, G.Adj u v →
    ∃! p : F × Fin 3, triVerts p.1 (p.2 + 1) = u ∧ triVerts p.1 (p.2 + 2) = v
  /-- First lattice period vector `v₁ ∈ ℂ`. -/
  v₁ : ℂ
  /-- Second lattice period vector `v₂ ∈ ℂ`. -/
  v₂ : ℂ
  /-- `v₁, v₂` are `ℝ`-linearly independent (rank-two lattice). -/
  lattice_indep : v₁.re * v₂.im - v₁.im * v₂.re ≠ 0
  /-- Lattice translation action on vertices. -/
  shiftV : ℤ × ℤ → V → V
  shiftV_zero : ∀ v : V, shiftV (0, 0) v = v
  shiftV_add : ∀ a b : ℤ × ℤ, ∀ v : V, shiftV (a + b) v = shiftV a (shiftV b v)
  shiftV_pos : ∀ a : ℤ × ℤ, ∀ v : V, pos (shiftV a v) = pos v + (a.1 : ℂ) * v₁ + (a.2 : ℂ) * v₂
  shiftV_adj : ∀ a : ℤ × ℤ, ∀ u v : V, G.Adj (shiftV a u) (shiftV a v) ↔ G.Adj u v
  /-- Lattice translation action on triangles. -/
  shiftF : ℤ × ℤ → F → F
  shiftF_zero : ∀ t : F, shiftF (0, 0) t = t
  shiftF_add : ∀ a b : ℤ × ℤ, ∀ t : F, shiftF (a + b) t = shiftF a (shiftF b t)
  shiftF_verts : ∀ a : ℤ × ℤ, ∀ t : F, ∀ j : Fin 3,
    triVerts (shiftF a t) j = shiftV a (triVerts t j)
  /-- Finite nonempty fundamental domain `ℱ ⊂ F` of triangles modulo `Λ`. -/
  fundFaces : Finset F
  fundFaces_nonempty : fundFaces.Nonempty
  fundFaces_tile : ∀ t : F, ∃! p : (ℤ × ℤ) × F, p.2 ∈ fundFaces ∧ shiftF p.1 p.2 = t

attribute [instance] PeriodicTriangulation.countableV PeriodicTriangulation.decEqV
  PeriodicTriangulation.countableF PeriodicTriangulation.decEqF

namespace PeriodicTriangulation

/-- Complex vertex coordinates of triangle `t` in `T`. -/
def triPos (T : PeriodicTriangulation) (t : F T) : Fin 3 → ℂ :=
  fun j => T.pos (T.triVerts t j)

/-- Maximum triangle diameter `d_max = max_{t ∈ ℱ} diam(t)`. -/
noncomputable def dMax (T : PeriodicTriangulation) : ℝ :=
  T.fundFaces.sup' T.fundFaces_nonempty (fun t => triDiam (T.triPos t))

/-- Lattice diameter constant `d_Λ = |v₁| + |v₂|`. -/
noncomputable def dLambda (T : PeriodicTriangulation) : ℝ :=
  ‖T.v₁‖ + ‖T.v₂‖

/-- The critical probability parameter `p = 1/2 ∈ [0, 1]`. -/
noncomputable def halfParam : unitInterval :=
  ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩

/-- Independent site percolation measure `ℙ_p` on `{B, W}^V` (`true` = black, `false` = white). -/
noncomputable def percMeasure (T : PeriodicTriangulation) (p : unitInterval) :
    Measure (T.V → Bool) :=
  Measure.infinitePi (fun (_ : T.V) => bernoulliMeasure true false p)

/-- Critical site percolation measure `ℙ = ℙ_{1/2}`. -/
noncomputable def critMeasure (T : PeriodicTriangulation) : Measure (T.V → Bool) :=
  T.percMeasure halfParam

end PeriodicTriangulation

/-! ## Rectangles and circuits -/

/-- A rectangle of width `a` and height `b`, centred at `x` and rotated by `θ`. -/
noncomputable def rotatedRect (θ : ℝ) (x : ℂ) (a b : ℝ) : Set ℂ :=
  {z | let w := Complex.exp (-(θ * Complex.I)) * (z - x)
       |w.re| ≤ a / 2 ∧ |w.im| ≤ b / 2}

/-- Left side (`re = -a/2, |im| ≤ b/2`) of `rotatedRect θ x a b`. -/
noncomputable def rectLeftSide (θ : ℝ) (x : ℂ) (a b : ℝ) : Set ℂ :=
  {z | let w := Complex.exp (-(θ * Complex.I)) * (z - x)
       w.re = -(a / 2) ∧ |w.im| ≤ b / 2}

/-- Right side (`re = +a/2, |im| ≤ b/2`) of `rotatedRect θ x a b`. -/
noncomputable def rectRightSide (θ : ℝ) (x : ℂ) (a b : ℝ) : Set ℂ :=
  {z | let w := Complex.exp (-(θ * Complex.I)) * (z - x)
       w.re = a / 2 ∧ |w.im| ≤ b / 2}

/-- Bottom side (`im = -b/2, |re| ≤ a/2`) of `rotatedRect θ x a b`. -/
noncomputable def rectBottomSide (θ : ℝ) (x : ℂ) (a b : ℝ) : Set ℂ :=
  {z | let w := Complex.exp (-(θ * Complex.I)) * (z - x)
       |w.re| ≤ a / 2 ∧ w.im = -(b / 2)}

/-- Top side (`im = +b/2, |re| ≤ a/2`) of `rotatedRect θ x a b`. -/
noncomputable def rectTopSide (θ : ℝ) (x : ℂ) (a b : ℝ) : Set ℂ :=
  {z | let w := Complex.exp (-(θ * Complex.I)) * (z - x)
       |w.re| ≤ a / 2 ∧ w.im = b / 2}

/-- Consecutive elements of `l` are adjacent in `G`. -/
def IsVertexWalk {V : Type*} (G : SimpleGraph V) (l : List V) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < l.length), G.Adj (l[i]'(Nat.lt_of_succ_lt hi)) (l[i + 1]'hi)

/-- All vertices have colour `c`. Interior vertices lie in `R`, and the
first and last edges meet the respective sides. -/
def HasColorCrossing (T : PeriodicTriangulation) (c : Bool) (R S₁ S₂ : Set ℂ)
    (ω : T.V → Bool) : Prop :=
  ∃ (l : List T.V) (hlen : 2 ≤ l.length),
    IsVertexWalk T.G l ∧
    (∀ v ∈ l, ω v = c) ∧
    (∀ (i : ℕ) (_h0 : 0 < i) (hi : i + 1 < l.length), T.pos (l[i]'(Nat.lt_of_succ_lt hi)) ∈ R) ∧
    (∃ z ∈ closedSeg (T.pos (l[0]'(Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hlen))) (T.pos (l[1]'hlen)), z ∈ S₁) ∧
    (∃ z ∈ closedSeg (T.pos (l[l.length - 2]'(Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hlen) (Nat.zero_lt_succ 1)))) (T.pos (l[l.length - 1]'(Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hlen) (Nat.zero_lt_succ 0)))),
      z ∈ S₂)

/-- Horizontal black crossing event `H_B(x + R_θ(a, b))`. -/
noncomputable def horizBlackCross (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ) (a b : ℝ) :
    Set (T.V → Bool) :=
  {ω | HasColorCrossing T true (rotatedRect θ x a b)
        (rectLeftSide θ x a b) (rectRightSide θ x a b) ω}

/-- Horizontal white crossing event `H_W(x + R_θ(a, b))`. -/
noncomputable def horizWhiteCross (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ) (a b : ℝ) :
    Set (T.V → Bool) :=
  {ω | HasColorCrossing T false (rotatedRect θ x a b)
        (rectLeftSide θ x a b) (rectRightSide θ x a b) ω}

/-- Vertical black crossing event `V_B(x + R_θ(a, b))`. -/
noncomputable def vertBlackCross (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ) (a b : ℝ) :
    Set (T.V → Bool) :=
  {ω | HasColorCrossing T true (rotatedRect θ x a b)
        (rectBottomSide θ x a b) (rectTopSide θ x a b) ω}

/-- Vertical white crossing event `V_W(x + R_θ(a, b))`. -/
noncomputable def vertWhiteCross (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ) (a b : ℝ) :
    Set (T.V → Bool) :=
  {ω | HasColorCrossing T false (rotatedRect θ x a b)
        (rectBottomSide θ x a b) (rectTopSide θ x a b) ω}

/-- Open Euclidean disk `B(x, r) = {z ∈ ℂ | ‖z - x‖ < r}`. -/
def openDisk (x : ℂ) (r : ℝ) : Set ℂ :=
  {z | ‖z - x‖ < r}

/-- A simple monochromatic circuit with vertices in the annulus. Every
continuous path from the inner disk to the exterior of the outer disk
meets one of its edges. -/
def AnnulusCircuitEvent (T : PeriodicTriangulation) (c : Bool) (x : ℂ) (r R : ℝ) :
    Set (T.V → Bool) :=
  {ω | ∃ (cyc : List T.V) (_hlen : 3 ≤ cyc.length), cyc.Nodup ∧
    (∀ i : Fin cyc.length,
      T.G.Adj (cyc[i.val]'i.isLt) (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))) ∧
    (∀ v ∈ cyc, ω v = c ∧ r ≤ ‖T.pos v - x‖ ∧ ‖T.pos v - x‖ < R) ∧
    (∀ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) → γ 0 ∈ openDisk x r → γ 1 ∉ openDisk x R →
      ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ i : Fin cyc.length,
        γ t ∈ closedSeg (T.pos (cyc[i.val]'i.isLt))
          (T.pos (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))))}

/-- Rotated upper half-plane `H_φ = e^{iφ} {z : Im z > 0}`. -/
noncomputable def rotHalfPlane (φ : ℝ) : Set ℂ :=
  {z | 0 < (Complex.exp (-(φ * Complex.I)) * z).im}

/-! ## Arms and their endpoint angles -/

/-- An arm is a simple monochromatic walk in `U` whose interior vertices
lie in the annulus. The first vertex lies in or is adjacent to the inner disk.
The last vertex lies in or is adjacent to the complement of the outer disk. -/
def IsArmIn (T : PeriodicTriangulation) (U : Set ℂ) (c : Bool) (x : ℂ) (r R : ℝ)
    (ω : T.V → Bool) (l : List T.V) : Prop :=
  ∃ hlen : 2 ≤ l.length, l.Nodup ∧ IsVertexWalk T.G l ∧
    (∀ v ∈ l, ω v = c ∧ T.pos v ∈ U) ∧
    (∀ (i : ℕ) (_h0 : 0 < i) (hi : i + 1 < l.length),
      r ≤ ‖T.pos (l[i]'(Nat.lt_of_succ_lt hi)) - x‖ ∧ ‖T.pos (l[i]'(Nat.lt_of_succ_lt hi)) - x‖ < R) ∧
    (∃ u : T.V, (u = l[0]'(Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hlen) ∨ T.G.Adj u (l[0]'(Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hlen))) ∧ ‖T.pos u - x‖ < r) ∧
    (∃ w : T.V, (w = l[l.length - 1]'(Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hlen) (Nat.zero_lt_succ 0)) ∨ T.G.Adj w (l[l.length - 1]'(Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hlen) (Nat.zero_lt_succ 0)))) ∧
      R ≤ ‖T.pos w - x‖)

/-- Cyclic angle of a nonzero complex number in `[0, 2π)` via `Complex.arg`. -/
noncomputable def posAngle (z : ℂ) : ℝ :=
  if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi

/-- The outer endpoint angles increase strictly. The colours are read
up to a cyclic shift. -/
noncomputable def armEvent (T : PeriodicTriangulation) {j : ℕ} (word : Fin j → Bool)
    (x : ℂ) (r R : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ (arms : Fin j → List T.V) (shift : Fin j),
    (∀ i, IsArmIn T Set.univ (word (i + shift)) x r R ω (arms i)) ∧
    (∀ i₁ i₂, i₁ ≠ i₂ → ∀ v ∈ arms i₁, v ∉ arms i₂) ∧
    (∀ i₁ i₂ : Fin j, i₁.val < i₂.val →
      ∀ v₁ ∈ (arms i₁).getLast?, ∀ v₂ ∈ (arms i₂).getLast?,
        posAngle (T.pos v₁ - x) < posAngle (T.pos v₂ - x))}

/-- In the rotated half-plane the outer endpoint angles determine a
linear order. -/
noncomputable def halfPlaneArmEvent (T : PeriodicTriangulation) (φ : ℝ) {j : ℕ}
    (word : Fin j → Bool) (x : ℂ) (r R : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ (arms : Fin j → List T.V),
    (∀ i, IsArmIn T (rotHalfPlane φ) (word i) x r R ω (arms i)) ∧
    (∀ i₁ i₂, i₁ ≠ i₂ → ∀ v ∈ arms i₁, v ∉ arms i₂) ∧
    (∀ i₁ i₂ : Fin j, i₁.val < i₂.val →
      ∀ v₁ ∈ (arms i₁).getLast?, ∀ v₂ ∈ (arms i₂).getLast?,
        posAngle (Complex.exp (-(φ * Complex.I)) * (T.pos v₁ - x)) <
        posAngle (Complex.exp (-(φ * Complex.I)) * (T.pos v₂ - x)))}

/-- An arm may have the opposite colour at sites in `defects`. -/
def IsArmInWithDefects (T : PeriodicTriangulation) (U : Set ℂ) (c : Bool) (x : ℂ) (r R : ℝ)
    (ω : T.V → Bool) (defects : Finset T.V) (l : List T.V) : Prop :=
  ∃ hlen : 2 ≤ l.length, l.Nodup ∧ IsVertexWalk T.G l ∧
    (∀ v ∈ l, (ω v = c ∨ v ∈ defects) ∧ T.pos v ∈ U) ∧
    (∀ (i : ℕ) (_h0 : 0 < i) (hi : i + 1 < l.length),
      r ≤ ‖T.pos (l[i]'(Nat.lt_of_succ_lt hi)) - x‖ ∧ ‖T.pos (l[i]'(Nat.lt_of_succ_lt hi)) - x‖ < R) ∧
    (∃ u : T.V, (u = l[0]'(Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hlen) ∨ T.G.Adj u (l[0]'(Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hlen))) ∧ ‖T.pos u - x‖ < r) ∧
    (∃ w : T.V, (w = l[l.length - 1]'(Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hlen) (Nat.zero_lt_succ 0)) ∨ T.G.Adj w (l[l.length - 1]'(Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hlen) (Nat.zero_lt_succ 0)))) ∧
      R ≤ ‖T.pos w - x‖)

/-- The arms share a set of at most `d` defect sites. -/
noncomputable def armEventWithDefects (T : PeriodicTriangulation) {j : ℕ} (word : Fin j → Bool)
    (d : ℕ) (x : ℂ) (r R : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ (defects : Finset T.V) (arms : Fin j → List T.V) (shift : Fin j),
    defects.card ≤ d ∧
    (∀ i, IsArmInWithDefects T Set.univ (word (i + shift)) x r R ω defects (arms i)) ∧
    (∀ i₁ i₂, i₁ ≠ i₂ → ∀ v ∈ arms i₁, v ∉ arms i₂) ∧
    (∀ i₁ i₂ : Fin j, i₁.val < i₂.val →
      ∀ v₁ ∈ (arms i₁).getLast?, ∀ v₂ ∈ (arms i₂).getLast?,
        posAngle (T.pos v₁ - x) < posAngle (T.pos v₂ - x))}

noncomputable def halfPlaneArmEventWithDefects (T : PeriodicTriangulation) (φ : ℝ) {j : ℕ}
    (word : Fin j → Bool) (d : ℕ) (x : ℂ) (r R : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ (defects : Finset T.V) (arms : Fin j → List T.V),
    defects.card ≤ d ∧
    (∀ i, IsArmInWithDefects T (rotHalfPlane φ) (word i) x r R ω defects (arms i)) ∧
    (∀ i₁ i₂, i₁ ≠ i₂ → ∀ v ∈ arms i₁, v ∉ arms i₂) ∧
    (∀ i₁ i₂ : Fin j, i₁.val < i₂.val →
      ∀ v₁ ∈ (arms i₁).getLast?, ∀ v₂ ∈ (arms i₂).getLast?,
        posAngle (Complex.exp (-(φ * Complex.I)) * (T.pos v₁ - x)) <
        posAngle (Complex.exp (-(φ * Complex.I)) * (T.pos v₂ - x)))}

/-- Supremum over centres, with value one when `R ≤ r`. -/
noncomputable def alphaArm (T : PeriodicTriangulation) (p : unitInterval) {j : ℕ}
    (word : Fin j → Bool) (r R : ℝ) : ℝ :=
  if R ≤ r then 1 else ⨆ x : ℂ, (T.percMeasure p).real (armEvent T word x r R)

/-- Supremum over centres on the boundary line, with value one when `R ≤ r`. -/
noncomputable def alphaHalfPlane (T : PeriodicTriangulation) (p : unitInterval) (φ : ℝ) {j : ℕ}
    (word : Fin j → Bool) (r R : ℝ) : ℝ :=
  if R ≤ r then 1
  else ⨆ t : ℝ, (T.percMeasure p).real
        (halfPlaneArmEvent T φ word (Complex.exp (φ * Complex.I) * (t : ℂ)) r R)

def word4Alt : Fin 4 → Bool := ![true, false, true, false]
def word5Poly : Fin 5 → Bool := ![true, true, false, true, false]
def word5PolyDual : Fin 5 → Bool := ![false, false, true, false, true]
def word2BW : Fin 2 → Bool := ![true, false]
def word2WB : Fin 2 → Bool := ![false, true]
def word3BWB : Fin 3 → Bool := ![true, false, true]
def word3WBW : Fin 3 → Bool := ![false, true, false]

/-- An angular interval in radians. -/
structure AngleArc where
  lo : ℝ
  hi : ℝ
  lo_nonneg : 0 ≤ lo
  hi_le : hi ≤ 2 * Real.pi
  lo_lt_hi : lo < hi

/-- A sequence of `j` counterclockwise-ordered disjoint boundary arcs with angular widths and
cyclic gaps at least `η > 0`. -/
def IsSeparatedArcs {j : ℕ} (η : ℝ) (arcs : Fin j → AngleArc) : Prop :=
  0 < η ∧
    (∀ i : Fin j, η ≤ (arcs i).hi - (arcs i).lo) ∧
    (∀ i₁ i₂ : Fin j, i₁.val + 1 = i₂.val → (arcs i₁).hi + η ≤ (arcs i₂).lo) ∧
    (∀ h : 0 < j, (arcs ⟨j - 1, Nat.sub_lt h (Nat.zero_lt_succ 0)⟩).hi + η ≤ (arcs ⟨0, h⟩).lo + 2 * Real.pi)

/-- Separated half-plane arcs inside `(0, π)` maintaining angular distance `≥ η` from `0` and `π`. -/
def IsSeparatedHalfPlaneArcs {j : ℕ} (η : ℝ) (arcs : Fin j → AngleArc) : Prop :=
  0 < η ∧
    (∀ i : Fin j, η ≤ (arcs i).lo ∧ (arcs i).hi ≤ Real.pi - η ∧ η ≤ (arcs i).hi - (arcs i).lo) ∧
    (∀ i₁ i₂ : Fin j, i₁.val + 1 = i₂.val → (arcs i₁).hi + η ≤ (arcs i₂).lo)

/-- Bulk `j`-arm event with prescribed inner and outer landing arcs `arcsIn, arcsOut`. -/
noncomputable def armEventSeparated (T : PeriodicTriangulation) {j : ℕ} (word : Fin j → Bool)
    (arcsIn arcsOut : Fin j → AngleArc) (x : ℂ) (r R : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ arms : Fin j → List T.V,
    (∀ i, IsArmIn T Set.univ (word i) x r R ω (arms i)) ∧
    (∀ i₁ i₂, i₁ ≠ i₂ → ∀ v ∈ arms i₁, v ∉ arms i₂) ∧
    (∀ i, ∀ v ∈ (arms i).head?,
      (arcsIn i).lo ≤ posAngle (T.pos v - x) ∧ posAngle (T.pos v - x) ≤ (arcsIn i).hi) ∧
    (∀ i, ∀ v ∈ (arms i).getLast?,
      (arcsOut i).lo ≤ posAngle (T.pos v - x) ∧ posAngle (T.pos v - x) ≤ (arcsOut i).hi)}

/-- Half-plane `j`-arm event with prescribed inner and outer landing arcs in `H_φ`. -/
noncomputable def halfPlaneArmEventSeparated (T : PeriodicTriangulation) (φ : ℝ) {j : ℕ}
    (word : Fin j → Bool) (arcsIn arcsOut : Fin j → AngleArc) (x : ℂ) (r R : ℝ) :
    Set (T.V → Bool) :=
  {ω | ∃ arms : Fin j → List T.V,
    (∀ i, IsArmIn T (rotHalfPlane φ) (word i) x r R ω (arms i)) ∧
    (∀ i₁ i₂, i₁ ≠ i₂ → ∀ v ∈ arms i₁, v ∉ arms i₂) ∧
    (∀ i, ∀ v ∈ (arms i).head?,
      let a := posAngle (Complex.exp (-(φ * Complex.I)) * (T.pos v - x))
      (arcsIn i).lo ≤ a ∧ a ≤ (arcsIn i).hi) ∧
    (∀ i, ∀ v ∈ (arms i).getLast?,
      let a := posAngle (Complex.exp (-(φ * Complex.I)) * (T.pos v - x))
      (arcsOut i).lo ≤ a ∧ a ≤ (arcsOut i).hi)}

/-! ## Disjoint occurrence and Reimer's inequality -/

/-- Two disjoint finite sets of sites witness the events. -/
def disjointOccur {V : Type*} (A B : Set (V → Bool)) : Set (V → Bool) :=
  {ω | ∃ K L : Finset V, Disjoint K L ∧
    (∀ ω' : V → Bool, (∀ v ∈ K, ω' v = ω v) → ω' ∈ A) ∧
    (∀ ω' : V → Bool, (∀ v ∈ L, ω' v = ω v) → ω' ∈ B)}

/-- Event `A` depends only on the finite vertex set `S : Finset V`. -/
def DependsOnFinset {V : Type*} (A : Set (V → Bool)) (S : Finset V) : Prop :=
  ∀ ω ω' : V → Bool, (∀ v ∈ S, ω v = ω' v) → (ω ∈ A ↔ ω' ∈ A)

/-- For events supported on finitely many sites, the probability of disjoint
occurrence is at most the product of the probabilities. -/
def ReimerInequality (T : PeriodicTriangulation) (p : unitInterval) : Prop :=
  ∀ A B : Set (T.V → Bool), ∀ S : Finset T.V,
    DependsOnFinset A S → DependsOnFinset B S →
    (T.percMeasure p).real (disjointOccur A B) ≤
      (T.percMeasure p).real A * (T.percMeasure p).real B

end PercolationRSW

/-! ## Black paths in an auxiliary colouring of the plane -/

namespace PercolationRSW

open MeasureTheory

/-- Local data of the auxiliary map. A point on the boundary of a black
face belongs to that face. Distinct site faces are disjoint, as are distinct
fixed black faces. Two distinct sites incident with the same fixed black
face are adjacent. The common geometric bound may depend on the map. -/
structure ColouringCells (T : PeriodicTriangulation) (C : (T.V → Bool) → Set ℂ) where
  site : T.V → Set ℂ
  fixed : ℕ → Set ℂ
  site_closed : ∀ v, IsClosed (site v)
  fixed_closed : ∀ i, IsClosed (fixed i)
  site_finite : ∀ S : Set ℂ, IsCompact S → {v | (S ∩ site v).Nonempty}.Finite
  fixed_finite : ∀ S : Set ℂ, IsCompact S → {i | (S ∩ fixed i).Nonempty}.Finite
  site_unique : ∀ u v, (site u ∩ site v).Nonempty → u = v
  fixed_unique : ∀ i j, (fixed i ∩ fixed j).Nonempty → i = j
  incident : ∀ i u v, (site u ∩ fixed i).Nonempty → (site v ∩ fixed i).Nonempty →
    u = v ∨ T.G.Adj u v
  d : ℝ
  pos : 0 < d
  site_bound : ∀ v z, z ∈ site v → ‖T.pos v - z‖ ≤ d
  fixed_bound : ∀ i z w, z ∈ fixed i → w ∈ fixed i → ‖z - w‖ ≤ d
  black : ∀ ω z, z ∈ C ω ↔ (∃ v, ω v = true ∧ z ∈ site v) ∨ ∃ i, z ∈ fixed i

/-- The black set is represented by the site and fixed faces of an
auxiliary colouring with the stated local incidence and size bounds. -/
def ColouringCorrespondence (T : PeriodicTriangulation) (C : (T.V → Bool) → Set ℂ) : Prop :=
  Nonempty (ColouringCells T C)

/-- A left-to-right continuous black path in the centred rectangle.
A quarter turn with the side lengths exchanged gives the vertical event. -/
def colourCross (T : PeriodicTriangulation) (C : (T.V → Bool) → Set ℂ) (θ a b : ℝ) :
    Set (T.V → Bool) :=
  {ω | ∃ γ : unitInterval → ℂ, Continuous γ ∧
    (∀ t, γ t ∈ C ω ∧ γ t ∈ rotatedRect θ 0 a b) ∧
    γ 0 ∈ rectLeftSide θ 0 a b ∧ γ 1 ∈ rectRightSide θ 0 a b}

/-- For each stretch factor greater than one, both crossing probabilities
have a common positive lower bound. The two rectangles share `m`, `n` and
`θ`. The base ratio `m/n` may vary with the area. -/
def ColouringLR (T : PeriodicTriangulation) (C : (T.V → Bool) → Set ℂ) : Prop :=
  ∀ ρ : ℝ, 1 < ρ → ∃ c : ℝ, 0 < c ∧
    ∀ L : ℝ, 0 < L →
      ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
        ∃ m n θ : ℝ, L ≤ m ∧ L ≤ n ∧ m * n = A ∧ 0 ≤ θ ∧ θ < Real.pi ∧
          c ≤ T.critMeasure.real (colourCross T C θ (ρ * m) n) ∧
          c ≤ T.critMeasure.real (colourCross T C (θ + Real.pi / 2) (ρ * n) m)

end PercolationRSW

/-! ## Bounds at probability one half -/

namespace PercolationRSW

open scoped BigOperators ComplexConjugate Classical
open MeasureTheory ProbabilityTheory

/-- Crossing estimates for both colours and directions, together with
a lower bound for monochromatic circuits. -/
def AllScalesRSWStatement (T : PeriodicTriangulation) : Prop :=
  ∃ (cRSW r₀ : ℝ → ℝ) (c_circ : ℝ),
    (∀ ρ : ℝ, 0 < ρ → 0 < cRSW ρ ∧ cRSW ρ ≤ 1 / 2) ∧
    (∀ ρ : ℝ, 0 < ρ → 10 * (T.dMax + T.dLambda) ≤ r₀ ρ) ∧
    (∀ (ρ θ r : ℝ) (x : ℂ), 0 < ρ → r₀ ρ ≤ r →
      cRSW ρ ≤ (T.critMeasure).real (horizBlackCross T θ x (ρ * r) r) ∧
      (T.critMeasure).real (horizBlackCross T θ x (ρ * r) r) ≤ 1 - cRSW (1 / ρ) ∧
      cRSW ρ ≤ (T.critMeasure).real (horizWhiteCross T θ x (ρ * r) r) ∧
      (T.critMeasure).real (horizWhiteCross T θ x (ρ * r) r) ≤ 1 - cRSW (1 / ρ) ∧
      cRSW ρ ≤ (T.critMeasure).real (vertBlackCross T θ x r (ρ * r)) ∧
      (T.critMeasure).real (vertBlackCross T θ x r (ρ * r)) ≤ 1 - cRSW (1 / ρ) ∧
      cRSW ρ ≤ (T.critMeasure).real (vertWhiteCross T θ x r (ρ * r)) ∧
      (T.critMeasure).real (vertWhiteCross T θ x r (ρ * r)) ≤ 1 - cRSW (1 / ρ)) ∧
    0 < c_circ ∧ c_circ < 1 ∧
    ∀ (b : Bool) (x : ℂ) (r : ℝ), 3 * r₀ 7 ≤ r →
      c_circ ≤ (T.critMeasure).real (AnnulusCircuitEvent T b x r (2 * r))

/-- Polynomial decay of the one-arm probability for either colour. -/
def OneArmDecayStatement (T : PeriodicTriangulation) : Prop :=
  ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧
    ∀ (c : Bool) {r R : ℝ}, 1 ≤ r → r ≤ R →
      alphaArm T PeriodicTriangulation.halfParam (fun _ : Fin 1 => c) r R ≤
        C * (r / R) ^ c₁

/-- Separation, extension, quasi-multiplicativity and bounds with defects
in the plane and in rotated half-planes. -/
def CriticalArmSepQMStatement (T : PeriodicTriangulation) : Prop :=
  ∀ {j : ℕ}, 0 < j → ∀ (word : Fin j → Bool) (η₀ η'₀ : ℝ),
    0 < η₀ → η₀ < 1 / (4 * (j : ℝ)) →
    0 < η'₀ → η'₀ < 1 / (4 * (j : ℝ)) →
    ∃ (c₁ C₁ r₀ : ℝ) (C_def : ℕ → ℝ),
      0 < c₁ ∧ c₁ ≤ C₁ ∧ max 1 (10 * (T.dMax + T.dLambda)) ≤ r₀ ∧ (∀ d : ℕ, 0 < C_def d) ∧
      (∀ (x : ℂ) (r R : ℝ) (arcsIn arcsOut : Fin j → AngleArc),
        r₀ ≤ r → 2 * r ≤ R →
        IsSeparatedArcs η₀ arcsIn → IsSeparatedArcs η'₀ arcsOut →
        c₁ * (T.critMeasure).real (armEvent T word x r R) ≤
          (T.critMeasure).real (armEventSeparated T word arcsIn arcsOut x r R)) ∧
      (∀ (x : ℂ) (r R : ℝ),
        2 * r₀ ≤ r → 2 * r ≤ R →
        c₁ * (T.critMeasure).real (armEvent T word x r R) ≤
          (T.critMeasure).real (armEvent T word x (r / 2) (2 * R)) ∧
        (T.critMeasure).real (armEvent T word x (r / 2) (2 * R)) ≤
          C₁ * (T.critMeasure).real (armEvent T word x r R)) ∧
      (∀ (x : ℂ) (r₁ r₂ r₃ : ℝ),
        r₀ ≤ r₁ → 2 * r₁ ≤ r₂ → 2 * r₂ ≤ r₃ →
        c₁ * (T.critMeasure).real (armEvent T word x r₁ r₂) *
             (T.critMeasure).real (armEvent T word x r₂ r₃) ≤
          (T.critMeasure).real (armEvent T word x r₁ r₃) ∧
        (T.critMeasure).real (armEvent T word x r₁ r₃) ≤
          C₁ * (T.critMeasure).real (armEvent T word x r₁ r₂) *
               (T.critMeasure).real (armEvent T word x r₂ r₃)) ∧
      (∀ (d : ℕ) (x : ℂ) (r R : ℝ),
        r₀ ≤ r → 2 * r ≤ R →
        (T.critMeasure).real (armEventWithDefects T word d x r R) ≤
          C_def d * (1 + Real.log (R / r)) ^ d *
            (T.critMeasure).real (armEvent T word x r R)) ∧
      (∀ (φ t : ℝ),
        let x : ℂ := Complex.exp (φ * Complex.I) * (t : ℂ)
        (∀ (r R : ℝ) (arcsIn arcsOut : Fin j → AngleArc),
          r₀ ≤ r → 2 * r ≤ R →
          IsSeparatedHalfPlaneArcs η₀ arcsIn → IsSeparatedHalfPlaneArcs η'₀ arcsOut →
          c₁ * (T.critMeasure).real (halfPlaneArmEvent T φ word x r R) ≤
            (T.critMeasure).real (halfPlaneArmEventSeparated T φ word arcsIn arcsOut x r R)) ∧
        (∀ (r R : ℝ),
          2 * r₀ ≤ r → 2 * r ≤ R →
          c₁ * (T.critMeasure).real (halfPlaneArmEvent T φ word x r R) ≤
            (T.critMeasure).real (halfPlaneArmEvent T φ word x (r / 2) (2 * R)) ∧
          (T.critMeasure).real (halfPlaneArmEvent T φ word x (r / 2) (2 * R)) ≤
            C₁ * (T.critMeasure).real (halfPlaneArmEvent T φ word x r R)) ∧
        (∀ (r₁ r₂ r₃ : ℝ),
          r₀ ≤ r₁ → 2 * r₁ ≤ r₂ → 2 * r₂ ≤ r₃ →
          c₁ * (T.critMeasure).real (halfPlaneArmEvent T φ word x r₁ r₂) *
               (T.critMeasure).real (halfPlaneArmEvent T φ word x r₂ r₃) ≤
            (T.critMeasure).real (halfPlaneArmEvent T φ word x r₁ r₃) ∧
          (T.critMeasure).real (halfPlaneArmEvent T φ word x r₁ r₃) ≤
            C₁ * (T.critMeasure).real (halfPlaneArmEvent T φ word x r₁ r₂) *
                 (T.critMeasure).real (halfPlaneArmEvent T φ word x r₂ r₃)) ∧
        (∀ (d : ℕ) (r R : ℝ),
          r₀ ≤ r → 2 * r ≤ R →
          (T.critMeasure).real (halfPlaneArmEventWithDefects T φ word d x r R) ≤
            C_def d * (1 + Real.log (R / r)) ^ d *
              (T.critMeasure).real (halfPlaneArmEvent T φ word x r R)))

/-- Two-sided five-arm bounds and upper bounds for two and three arms
in a half-plane. -/
def CriticalFiveArmStatement (T : PeriodicTriangulation) : Prop :=
  ∃ c₅ C₅ r₅ : ℝ, 0 < c₅ ∧ c₅ ≤ C₅ ∧ 1 ≤ r₅ ∧
    ∀ {r R : ℝ}, r₅ ≤ r → r ≤ R →
      c₅ * (r / R) ^ 2 ≤ alphaArm T PeriodicTriangulation.halfParam word5Poly r R ∧
      alphaArm T PeriodicTriangulation.halfParam word5Poly r R ≤ C₅ * (r / R) ^ 2 ∧
      c₅ * (r / R) ^ 2 ≤ alphaArm T PeriodicTriangulation.halfParam word5PolyDual r R ∧
      alphaArm T PeriodicTriangulation.halfParam word5PolyDual r R ≤ C₅ * (r / R) ^ 2 ∧
      ∀ φ : ℝ,
        alphaHalfPlane T PeriodicTriangulation.halfParam φ word2BW r R ≤ C₅ * (r / R) ∧
        alphaHalfPlane T PeriodicTriangulation.halfParam φ word2WB r R ≤ C₅ * (r / R) ∧
        alphaHalfPlane T PeriodicTriangulation.halfParam φ word3BWB r R ≤ C₅ * (r / R) ^ 2 ∧
        alphaHalfPlane T PeriodicTriangulation.halfParam φ word3WBW r R ≤ C₅ * (r / R) ^ 2

/-- The alternating four-arm probability has an upper bound with
exponent strictly greater than one. -/
def FourArmStrictStatement (T : PeriodicTriangulation) : Prop :=
  ∃ c₄ C₄ : ℝ, 0 < c₄ ∧ 0 < C₄ ∧
    ∀ {r R : ℝ}, 1 ≤ r → r ≤ R →
      alphaArm T PeriodicTriangulation.halfParam word4Alt r R ≤ C₄ * (r / R) ^ (1 + c₄)

/-- The five conclusions for critical site percolation. -/
def Theorem_1_1_Statement (T : PeriodicTriangulation) : Prop :=
  AllScalesRSWStatement T ∧
  OneArmDecayStatement T ∧
  CriticalFiveArmStatement T ∧
  FourArmStrictStatement T ∧
  CriticalArmSepQMStatement T

/-- In each terminal band of relative depth `δ`, every arm vertex lies in its prescribed angular
window. Each arm starts strictly inside radius `r` and ends at or beyond radius `R`. For positive
radii and `δ ≥ 0`, as in `BufferedSeparation`, the endpoints lie in their respective bands. -/
def bufferedEvent (T : PeriodicTriangulation) (H : Set ℂ) (angle : ℂ → ℝ)
    {j : ℕ} (word : Fin j → Bool) (I J : Fin j → AngleArc) (x : ℂ) (δ r R : ℝ) :
    Set (T.V → Bool) :=
  {ω | ∃ l : Fin j → List T.V,
    (∀ i, IsArmIn T H (word i) x r R ω (l i)) ∧
    (∀ i k, i ≠ k → ∀ v ∈ l i, v ∉ l k) ∧
    (∀ i, ∀ v ∈ (l i).head?, ‖T.pos v - x‖ < r) ∧
    (∀ i, ∀ v ∈ (l i).getLast?, R ≤ ‖T.pos v - x‖) ∧
    ∀ i, ∀ v ∈ l i,
      (‖T.pos v - x‖ ≤ (1+δ)*r → (I i).lo ≤ angle (T.pos v) ∧ angle (T.pos v) ≤ (I i).hi) ∧
      ((1-δ)*R ≤ ‖T.pos v - x‖ → (J i).lo ≤ angle (T.pos v) ∧ angle (T.pos v) ≤ (J i).hi)}

/-- Landing-corridor inequalities in both domains at depth `δ` and factor `c`. `BufferedSeparation` requires both parameters to be positive and uniform. -/
def BufferedAt (T : PeriodicTriangulation) {j : ℕ} (word : Fin j → Bool)
    (η η' δ c r R : ℝ) : Prop :=
  (∀ (x : ℂ) (I J : Fin j → AngleArc), IsSeparatedArcs η I → IsSeparatedArcs η' J →
    c * T.critMeasure.real (armEvent T word x r R) ≤
      T.critMeasure.real (bufferedEvent T Set.univ (fun z => posAngle (z - x)) word I J x δ r R)) ∧
  ∀ (φ t : ℝ) (I J : Fin j → AngleArc),
    IsSeparatedHalfPlaneArcs η I → IsSeparatedHalfPlaneArcs η' J →
    let x := Complex.exp (φ * Complex.I) * (t : ℂ)
    c * T.critMeasure.real (halfPlaneArmEvent T φ word x r R) ≤
      T.critMeasure.real (bufferedEvent T (rotHalfPlane φ)
        (fun z => posAngle (Complex.exp (-(φ * Complex.I)) * (z - x))) word I J x δ r R)

def BufferedSeparation (T : PeriodicTriangulation) : Prop :=
  ∀ {j : ℕ}, 0 < j → ∀ (η η' : ℝ),
    0 < η → η < 1/(4*(j : ℝ)) → 0 < η' → η' < 1/(4*(j : ℝ)) →
    ∃ δ c s : ℝ, 0 < δ ∧ 0 < c ∧ 1 ≤ s ∧
      ∀ (word : Fin j → Bool) (r R : ℝ), s ≤ r → 2*r ≤ R →
        BufferedAt T word η η' δ c r R

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The outer and inner extensions, each compared to the unextended event. -/
def OneEndBounds (μ : Measure Ω) (A : ℝ → ℝ → Set Ω) (c C r R : ℝ) : Prop :=
  (c * μ.real (A r R) ≤ μ.real (A r (2 * R)) ∧
    μ.real (A r (2 * R)) ≤ C * μ.real (A r R)) ∧
  (c * μ.real (A r R) ≤ μ.real (A (r / 2) R) ∧
    μ.real (A (r / 2) R) ≤ C * μ.real (A r R))

/-- Critical Proposition 2.16(2) in the plane and every rotated half-plane.
The constants and lower threshold are chosen before the word and the center. -/
def SeparateExtensions (T : PeriodicTriangulation) : Prop :=
  ∀ {j : ℕ}, 0 < j → ∃ c C r₀ : ℝ,
    0 < c ∧ c ≤ C ∧ max 1 (10 * (T.dMax + T.dLambda)) ≤ r₀ ∧
    ∀ (word : Fin j → Bool) (r R : ℝ), 2 * r₀ ≤ r → 2 * r ≤ R →
      (∀ x : ℂ, OneEndBounds T.critMeasure (armEvent T word x) c C r R) ∧
      ∀ φ t : ℝ, let x := Complex.exp (φ * Complex.I) * (t : ℂ)
        OneEndBounds T.critMeasure (halfPlaneArmEvent T φ word x) c C r R

/-- Theorem 1.1 for a periodic planar triangulation at probability one half.
Assume the large-rectangles property for continuous black crossings of an
auxiliary colouring, its local face data and Reimer's inequality for events
depending on finitely many sites. The conclusion includes positive-depth
landing corridors and the separate extensions at each end. -/
theorem theorem_1_1_with_corridors (T : PeriodicTriangulation) (C : (T.V → Bool) → Set ℂ)
    (lr : ColouringLR T C) (corr : ColouringCorrespondence T C)
    (re : ReimerInequality T PeriodicTriangulation.halfParam) :
    Theorem_1_1_Statement T ∧ BufferedSeparation T ∧ SeparateExtensions T := by sorry

end PercolationRSW
