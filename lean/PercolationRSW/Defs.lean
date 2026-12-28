-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Statements
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

@[expose] public section

/-!
# Core Definitions for All-Scales Euclidean RSW and Universal Arm Bounds

This file collects all shared definitions for the Lean 4 formalization of
*All-Scales Euclidean RSW and Universal Arm Bounds for Site Percolation on Periodic Planar
Triangulations*:

- Complex triangle geometry (`omega3`, `triSignedArea`, `triArea`, `triDiam`, clockwise side
  vectors `clockwiseSide`, Fourier coefficients `pCoeff`, `qCoeff`, closed/open triangles).
- Periodic planar triangulations (`PeriodicTriangulation`, Definition 2.1), fundamental-domain
  constants (`fundArea`, `dMax`, `aMin`, `dLambda`), microscopic energy densities (`Ap`, `Aq`,
  `Apq`), and critical site percolation measure (`percMeasure`, `critMeasure`).
- Finite simple spherical triangulations (`FiniteSphericalTriangulation`, Section 2.1),
  trivalent dual rotation systems, occupied dual edge sets, even subgraphs, two-defect subgraphs,
  circuit-component labels, indicator vectors `H`, two-point function `K`, orthogonal fields `Z_t`,
  displacement fields `U_λ`, `Q_λ`, `V_λ`.
- Euclidean rectangles, horizontal/vertical crossings (`H_B`, `V_B`, `H_W`, `V_W`), annulus
  circuits, bulk and rotated half-plane arm events (`armEvent`, `halfPlaneArmEvent`), separated
  landing-arc arm events, disjoint witness occurrence (`disjointOccur`), and local near-return
  witness events (`nearReturnWitness`).
- Rectangle and disjoint-occurrence estimates (`BollobasRiordanLR`, `ReimerInequality`).
-/

namespace PercolationRSW

open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. Complex Triangle Geometry and Third Root of Unity -/

/-- Primitive third root of unity `ω = (-1 + i √3) / 2 = exp(2πi / 3)`. -/
noncomputable def omega3 : ℂ :=
  ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

/-- Unsigned Euclidean area of a triangle `v : Fin 3 → ℂ`. -/
noncomputable def triArea (v : Fin 3 → ℂ) : ℝ :=
  |triSignedArea v|

/-- Barycenter of a triangle `v : Fin 3 → ℂ`. -/
noncomputable def triBarycenter (v : Fin 3 → ℂ) : ℂ :=
  (v 0 + v 1 + v 2) / 3

/-- Clockwise side vector `d_{t,j}` of a positively oriented triangle `v : Fin 3 → ℂ`
crossed by spoke `j` (opposite vertex `v j`):
`d_0 = v 1 - v 2`, `d_1 = v 2 - v 0`, `d_2 = v 0 - v 1`. -/
def clockwiseSide (v : Fin 3 → ℂ) (j : Fin 3) : ℂ :=
  v (j + 1) - v (j + 2)

/-- Discrete Fourier coefficient `p_t = (1/3) ∑_{j=0}^2 d_{t,j} ω^{-j}` (eq. (2.2)). -/
noncomputable def pCoeff (v : Fin 3 → ℂ) : ℂ :=
  (1 / 3 : ℂ) * (clockwiseSide v 0 + clockwiseSide v 1 * starRingEnd ℂ omega3 +
    clockwiseSide v 2 * omega3)

/-- Discrete Fourier coefficient `q_t = (1/3) ∑_{j=0}^2 d_{t,j} ω^j` (eq. (2.2)). -/
noncomputable def qCoeff (v : Fin 3 → ℂ) : ℂ :=
  (1 / 3 : ℂ) * (clockwiseSide v 0 + clockwiseSide v 1 * omega3 +
    clockwiseSide v 2 * starRingEnd ℂ omega3)

namespace PeriodicTriangulation

/-- Barycenter `z_t` of triangle `t` in `T`. -/
noncomputable def barycenter (T : PeriodicTriangulation) (t : F T) : ℂ :=
  triBarycenter (T.triPos t)

/-- Fundamental domain area `|ℂ / Λ| = ∑_{t ∈ ℱ} Area(t)`. -/
noncomputable def fundArea (T : PeriodicTriangulation) : ℝ :=
  ∑ t ∈ T.fundFaces, triArea (T.triPos t)

/-- Minimum triangle area `a_min = min_{t ∈ ℱ} Area(t)`. -/
noncomputable def aMin (T : PeriodicTriangulation) : ℝ :=
  T.fundFaces.inf' T.fundFaces_nonempty (fun t => triArea (T.triPos t))

/-- Microscopic density `A_p = (3 / (4 |ℂ/Λ|)) ∑_{t ∈ ℱ} |p_t|^2` (eq. (2.11)). -/
noncomputable def Ap (T : PeriodicTriangulation) : ℝ :=
  (3 / (4 * T.fundArea)) * ∑ t ∈ T.fundFaces, ‖pCoeff (T.triPos t)‖ ^ 2

/-- Microscopic density `A_q = (3 / (4 |ℂ/Λ|)) ∑_{t ∈ ℱ} |q_t|^2` (eq. (2.11)). -/
noncomputable def Aq (T : PeriodicTriangulation) : ℝ :=
  (3 / (4 * T.fundArea)) * ∑ t ∈ T.fundFaces, ‖qCoeff (T.triPos t)‖ ^ 2

/-- Microscopic cross-density `A_{pq} = (3 / (4 |ℂ/Λ|)) ∑_{t ∈ ℱ} p_t q_t` (eq. (2.11)). -/
noncomputable def Apq (T : PeriodicTriangulation) : ℂ :=
  ((3 / (4 * T.fundArea) : ℝ) : ℂ) * ∑ t ∈ T.fundFaces, pCoeff (T.triPos t) * qCoeff (T.triPos t)

end PeriodicTriangulation

/-! ### 3. Finite Simple Spherical Triangulations and Dual Rotation Systems (§2.1) -/

/-- A **finite simple triangulation of the oriented sphere `S²`** (Section 2.1),
given by a finite connected simple graph `G` on `V`, a finite nonempty face set `F`,
three positively oriented vertices per face, a connected trivalent simple dual graph encoded
by the spoke involution `oppSpoke : F × Fin 3 → F × Fin 3`, and Euler characteristic
`|V| + |F| = |E| + 2` (genus 0). -/
structure FiniteSphericalTriangulation where
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  [nonemptyV : Nonempty V]
  G : SimpleGraph V
  [decAdj : DecidableRel G.Adj]
  connectedG : G.Connected
  F : Type
  [fintypeF : Fintype F]
  [decEqF : DecidableEq F]
  [nonemptyF : Nonempty F]
  /-- Vertices of triangle `t` in positive (counterclockwise) cyclic order. -/
  verts : F → Fin 3 → V
  verts_injective : ∀ t : F, Function.Injective (verts t)
  verts_adj : ∀ (t : F) (i j : Fin 3), i ≠ j → G.Adj (verts t i) (verts t j)
  /-- Across spoke `j` of triangle `t` (the side opposite `verts t j`, joining `verts t (j+1)`
  and `verts t (j+2)`), lies the neighboring triangle `(oppSpoke (t, j)).1` across its spoke
  `(oppSpoke (t, j)).2` with opposite cyclic edge orientation. -/
  oppSpoke : F × Fin 3 → F × Fin 3
  oppSpoke_invol : ∀ d : F × Fin 3, oppSpoke (oppSpoke d) = d
  oppSpoke_ne_face : ∀ d : F × Fin 3, (oppSpoke d).1 ≠ d.1
  oppSpoke_verts_1 : ∀ (t : F) (j : Fin 3),
    verts (oppSpoke (t, j)).1 ((oppSpoke (t, j)).2 + 1) = verts t (j + 2)
  oppSpoke_verts_2 : ∀ (t : F) (j : Fin 3),
    verts (oppSpoke (t, j)).1 ((oppSpoke (t, j)).2 + 2) = verts t (j + 1)
  /-- Distinct spokes of the same triangle lead to distinct neighbor triangles (simple dual). -/
  spoke_injective : ∀ t : F, Function.Injective (fun j : Fin 3 => (oppSpoke (t, j)).1)
  /-- Every primal edge belongs to at least one face side (so every primal edge is shared by
  exactly two faces via `oppSpoke`). -/
  edge_covered : ∀ {u v : V}, G.Adj u v →
    ∃ (t : F) (j : Fin 3), verts t (j + 1) = u ∧ verts t (j + 2) = v
  /-- Each oriented primal edge appears on a unique triangle side. -/
  oriented_edge_unique : ∀ {t₁ t₂ : F} {j₁ j₂ : Fin 3},
    verts t₁ (j₁ + 1) = verts t₂ (j₂ + 1) → verts t₁ (j₁ + 2) = verts t₂ (j₂ + 2) →
    t₁ = t₂ ∧ j₁ = j₂
  /-- The trivalent dual graph on `F` is connected. -/
  dual_connected :
    (SimpleGraph.fromRel (fun t u : F => ∃ j : Fin 3, (oppSpoke (t, j)).1 = u)).Connected
  /-- Euler's formula for the sphere `S²`: `|V| + |F| = |E| + 2`. -/
  euler_sphere : Fintype.card V + Fintype.card F = G.edgeFinset.card + 2

attribute [instance] FiniteSphericalTriangulation.fintypeV
  FiniteSphericalTriangulation.decEqV FiniteSphericalTriangulation.nonemptyV
  FiniteSphericalTriangulation.decAdj FiniteSphericalTriangulation.fintypeF
  FiniteSphericalTriangulation.decEqF FiniteSphericalTriangulation.nonemptyF

namespace FiniteSphericalTriangulation

/-- Trivalent simple dual graph `Γ_sph` on `F`. -/
def dualGraph (T : FiniteSphericalTriangulation) : SimpleGraph T.F where
  Adj t u := ∃ j : Fin 3, (T.oppSpoke (t, j)).1 = u
  symm := ⟨fun t u h => by
    rcases h with ⟨j, rfl⟩
    refine ⟨(T.oppSpoke (t, j)).2, ?_⟩
    exact congrArg Prod.fst (T.oppSpoke_invol (t, j))⟩
  loopless := ⟨fun t h => by
    rcases h with ⟨j, hj⟩
    exact T.oppSpoke_ne_face (t, j) hj⟩

instance instDecidableRelDualGraph (T : FiniteSphericalTriangulation) :
    DecidableRel T.dualGraph.Adj :=
  fun t u => decidable_of_iff (∃ j : Fin 3, (T.oppSpoke (t, j)).1 = u) Iff.rfl

/-- Primal edge crossed by spoke `(t, j)`. -/
def primalEdgeOfSpoke (T : FiniteSphericalTriangulation) (d : T.F × Fin 3) : Sym2 T.V :=
  s(T.verts d.1 (d.2 + 1), T.verts d.1 (d.2 + 2))

/-- Dual edge corresponding to spoke `(t, j)`. -/
def dualEdgeOfSpoke (T : FiniteSphericalTriangulation) (d : T.F × Fin 3) : Sym2 T.F :=
  s(d.1, (T.oppSpoke d).1)

/-- Occupied dual edge set `E_occ(ω)` of a 2-coloring `ω : T.V → Bool`:
dual edges whose crossed primal edge has endpoints of opposite colors. -/
def occupiedDualEdges (T : FiniteSphericalTriangulation) (ω : T.V → Bool) :
    Finset (Sym2 T.F) :=
  T.dualGraph.edgeFinset.filter (fun e =>
    ∃ d : T.F × Fin 3, T.dualEdgeOfSpoke d = e ∧
      ω (T.verts d.1 (d.2 + 1)) ≠ ω (T.verts d.1 (d.2 + 2)))

/-- Even-degree dual subgraphs of `Γ_sph`: subsets `S ⊆ E(Γ_sph)` such that every dual vertex
`t ∈ F` is incident to an even number (`0` or `2`) of edges in `S`. -/
def IsEvenDualSubgraph (T : FiniteSphericalTriangulation) (S : Finset (Sym2 T.F)) : Prop :=
  S ⊆ T.dualGraph.edgeFinset ∧
    ∀ t : T.F, Even (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (t, j) ∈ S)).card

instance instDecidableIsEvenDualSubgraph (T : FiniteSphericalTriangulation)
    (S : Finset (Sym2 T.F)) : Decidable (T.IsEvenDualSubgraph S) := by
  unfold IsEvenDualSubgraph
  infer_instance

/-- The finite set of all even-degree dual subgraphs of `Γ_sph`. -/
def evenDualSubgraphs (T : FiniteSphericalTriangulation) : Finset (Finset (Sym2 T.F)) :=
  T.dualGraph.edgeFinset.powerset.filter T.IsEvenDualSubgraph

/-- A dual edge subset `L ⊆ E(Γ_sph)` is a **simple dual circuit** if it is nonempty,
2-regular on its incident vertex set, and connected as a subgraph of `Γ_sph`. -/
def IsSimpleDualCircuit (T : FiniteSphericalTriangulation) (L : Finset (Sym2 T.F)) : Prop :=
  L ⊆ T.dualGraph.edgeFinset ∧ L.Nonempty ∧
    (∀ t : T.F,
      let deg := (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (t, j) ∈ L)).card
      deg = 0 ∨ deg = 2) ∧
    ∀ t u : T.F,
      (∃ j : Fin 3, T.dualEdgeOfSpoke (t, j) ∈ L) →
      (∃ k : Fin 3, T.dualEdgeOfSpoke (u, k) ∈ L) →
      (SimpleGraph.fromEdgeSet (L : Set (Sym2 T.F))).Reachable t u

/-- A dual vertex `t ∈ F` lies on a dual edge subset `L`. -/
def vertexOnDualSet (T : FiniteSphericalTriangulation) (L : Finset (Sym2 T.F)) (t : T.F) : Prop :=
  ∃ j : Fin 3, T.dualEdgeOfSpoke (t, j) ∈ L

/-- Two spokes `d₁, d₂ : T.F × Fin 3` lie in the same connected component of the topological
1-complex `Γ_sph \ L`: neither lies on an edge of `L`, and either they lie on the same unoccupied
dual edge or they each have an endpoint outside `V(L)` connected in `Γ_sph \ V(L)`. -/
def spokeInSameComp (T : FiniteSphericalTriangulation) (L : Finset (Sym2 T.F))
    (d₁ d₂ : T.F × Fin 3) : Prop :=
  T.dualEdgeOfSpoke d₁ ∉ L ∧ T.dualEdgeOfSpoke d₂ ∉ L ∧
    (T.dualEdgeOfSpoke d₁ = T.dualEdgeOfSpoke d₂ ∨
      ∃ (u₁ u₂ : T.F) (hu₁ : ¬ T.vertexOnDualSet L u₁) (hu₂ : ¬ T.vertexOnDualSet L u₂),
        (u₁ = d₁.1 ∨ u₁ = (T.oppSpoke d₁).1) ∧
        (u₂ = d₂.1 ∨ u₂ = (T.oppSpoke d₂).1) ∧
        (T.dualGraph.induce {v : T.F | ¬ T.vertexOnDualSet L v}).Reachable ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩)

/-- A simple dual circuit `L` is occupied in `S` if `L ⊆ S`. -/
def circuitOccupiedIn {T : FiniteSphericalTriangulation} (L S : Finset (Sym2 T.F)) : Prop :=
  L ⊆ S

/-- Two-point circuit-component correlation `K(d₁, d₂) = ⟨H(m(d₁)), H(m(d₂))⟩` on `T_sph`
under the uniform 2-coloring law `ℙ_sph`. -/
noncomputable def Kcorr (T : FiniteSphericalTriangulation) (d₁ d₂ : T.F × Fin 3) : ℝ := by
  classical
  exact (1 / (2 ^ Fintype.card T.V : ℝ)) *
    ∑ ω : T.V → Bool,
      ((Finset.univ.filter (fun L : Finset (Sym2 T.F) =>
        T.IsSimpleDualCircuit L ∧ L ⊆ T.occupiedDualEdges ω ∧
          T.spokeInSameComp L d₁ d₂)).card : ℝ)

/-- Inner product `⟨Z_t, Z_u⟩ = ∑_{j,k : Fin 3} ω^{j - k} K((t, j), (u, k))` of the orthogonal
field vectors `Z_t = ∑_{j=0}^2 ω^j H(m_j(t))` (Proposition 2.4). -/
noncomputable def innerZ (T : FiniteSphericalTriangulation) (t u : T.F) : ℂ :=
  ∑ j : Fin 3, ∑ k : Fin 3,
    (omega3 ^ (j.val : ℕ)) * (starRingEnd ℂ (omega3 ^ (k.val : ℕ))) *
      ((T.Kcorr (t, j) (u, k) : ℝ) : ℂ)

/-- Planar vertex positions with positive signed area on each face in the chosen subset `Fpl` of a finite spherical triangulation. -/
structure PlanarPatch (T : FiniteSphericalTriangulation) where
  Fpl : Finset T.F
  embed : T.V → ℂ
  pos_area : ∀ t ∈ Fpl, 0 < triSignedArea (fun j => embed (T.verts t j))

/-- Triangle `t` is tagged at spoke `j` by `L` in configuration `ω`. -/
def isTaggedAt (T : FiniteSphericalTriangulation) (ω : T.V → Bool)
    (L : Finset (Sym2 T.F)) (t : T.F) (j : Fin 3) : Prop :=
  T.IsSimpleDualCircuit L ∧ L ⊆ T.occupiedDualEdges ω ∧
    T.vertexOnDualSet L t ∧ T.dualEdgeOfSpoke (t, j) ∉ L

/-- Component indicator `(Z_t)_λ` evaluated at a label `λ = (L, C)`. -/
noncomputable def Zval (T : FiniteSphericalTriangulation) (ω : T.V → Bool)
    (L : Finset (Sym2 T.F)) (C : Set (T.F × Fin 3)) (t : T.F) : ℂ := by
  classical
  exact ∑ j : Fin 3, omega3 ^ (j.val : ℕ) *
    (if T.dualEdgeOfSpoke (t, j) ∉ L ∧ (t, j) ∈ C ∧
        T.IsSimpleDualCircuit L ∧ L ⊆ T.occupiedDualEdges ω then (1 : ℂ) else 0)

/-- Finite set of all distinct `(L, C)` labels in configuration `ω`, represented via canonical
`Finset` component subsets of `T.F × Fin 3`. -/
noncomputable def labelsOf (T : FiniteSphericalTriangulation) (ω : T.V → Bool) :
    Finset (Finset (Sym2 T.F) × Finset (T.F × Fin 3)) := by
  classical
  let circuits := Finset.univ.filter (fun L : Finset (Sym2 T.F) =>
    T.IsSimpleDualCircuit L ∧ L ⊆ T.occupiedDualEdges ω)
  exact circuits.biUnion fun L =>
    (Finset.univ.filter (fun d : T.F × Fin 3 => T.dualEdgeOfSpoke d ∉ L)).image fun d =>
      (L, Finset.univ.filter (fun d' => T.spokeInSameComp L d d'))

/-- Displacement field `U_λ(g) = ∑_{t ∈ F_pl} g(t) p_t (Z_t)_λ` (eq. (2.4)). -/
noncomputable def Ufield (T : FiniteSphericalTriangulation) (P : T.PlanarPatch)
    (g : T.F → ℂ) (ω : T.V → Bool) (lam : Finset (Sym2 T.F) × Finset (T.F × Fin 3)) : ℂ :=
  ∑ t ∈ P.Fpl, g t * pCoeff (fun j => P.embed (T.verts t j)) *
    T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t

/-- Displacement field `Q_λ(g) = ∑_{t ∈ F_pl} g(t) q_t conj((Z_t)_λ)` (eq. (2.4)). -/
noncomputable def Qfield (T : FiniteSphericalTriangulation) (P : T.PlanarPatch)
    (g : T.F → ℂ) (ω : T.V → Bool) (lam : Finset (Sym2 T.F) × Finset (T.F × Fin 3)) : ℂ :=
  ∑ t ∈ P.Fpl, g t * qCoeff (fun j => P.embed (T.verts t j)) *
    starRingEnd ℂ (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t)

/-- Displacement field `V_λ(g) = U_λ(g) + Q_λ(g)` (eq. (2.4)). -/
noncomputable def Vfield (T : FiniteSphericalTriangulation) (P : T.PlanarPatch)
    (g : T.F → ℂ) (ω : T.V → Bool) (lam : Finset (Sym2 T.F) × Finset (T.F × Fin 3)) : ℂ :=
  T.Ufield P g ω lam + T.Qfield P g ω lam

end FiniteSphericalTriangulation

/-! ### 4. Rectangles, Crossings, Annulus Circuits, and Arm Events (§2.2–2.3) -/

/-- Horizontal black crossing probability `h_θ(a, b) = ℙ_p(H_B(R_θ(a, b)))`. -/
noncomputable def hProb (T : PeriodicTriangulation) (p : unitInterval) (θ a b : ℝ) : ℝ :=
  (T.percMeasure p).real (horizBlackCross T θ 0 a b)

/-- Vertical black crossing probability `v_θ(a, b) = ℙ_p(V_B(R_θ(a, b)))`. -/
noncomputable def vProb (T : PeriodicTriangulation) (p : unitInterval) (θ a b : ℝ) : ℝ :=
  (T.percMeasure p).real (vertBlackCross T θ 0 a b)

/-- Standard color words: `σ₁ = (B)`, `σ₄ = (B, W, B, W)`, `σ₅ = (B, B, W, B, W)`,
`σ₂_{BW} = (B, W)`, `σ₃_{BWB} = (B, W, B)`, `σ₃_{WBW} = (W, B, W)`. -/
def word1B : Fin 1 → Bool := ![true]
def word1W : Fin 1 → Bool := ![false]
/-- Local near-return witness event `E_ret(x; s, S)` (Lemma 2.23). -/
noncomputable def nearReturnWitness (T : PeriodicTriangulation) (x : ℂ) (s S : ℝ) :
    Set (T.V → Bool) :=
  if S < 40 * s then Set.univ
  else
    disjointOccur (armEvent T word5Poly x (6 * s) (S / 6))
                  (armEvent T word1B x (6 * s) (S / 6)) ∪
    disjointOccur (armEvent T word5PolyDual x (6 * s) (S / 6))
                  (armEvent T word1W x (6 * s) (S / 6))

/-! ### 5. Infinite-Volume Dual Circuits, Rims, and Displacement Fields (§2.1, §2.3) -/

namespace PeriodicTriangulation

lemma fin3_add2_ne_add1 (k : Fin 3) : k + 2 ≠ k + 1 := by
  fin_cases k <;> decide

lemma fin3_opp_impossible (a b : Fin 3) :
    a + 1 = b + 2 → a + 2 = b + 1 → False := by
  fin_cases a <;> fin_cases b <;> decide

/-- Across spoke `(t, j)` of triangle `t` in a periodic triangulation `T` (joining `triVerts t (j+1)`
to `triVerts t (j+2)`), `oppSpoke (t, j)` is the unique neighboring triangle and spoke sharing that
undirected edge with opposite orientation. -/
noncomputable def oppSpoke (T : PeriodicTriangulation) (d : T.F × Fin 3) : T.F × Fin 3 :=
  Classical.choose (T.edge_two_faces (T.tri_adj d.1 (d.2 + 2) (d.2 + 1) (fin3_add2_ne_add1 d.2)))

/-- Dual edge corresponding to spoke `d = (t, j)` in `T`. -/
noncomputable def dualEdgeOfSpoke (T : PeriodicTriangulation) (d : T.F × Fin 3) : Sym2 T.F :=
  s(d.1, (T.oppSpoke d).1)

/-- Trivalent planar dual graph `Γ` on `T.F`. -/
def dualGraph (T : PeriodicTriangulation) : SimpleGraph T.F where
  Adj t u := ∃ j : Fin 3, (T.oppSpoke (t, j)).1 = u
  symm := ⟨fun t u ⟨j, hj⟩ => by
    have hspec := Classical.choose_spec
      (T.edge_two_faces (T.tri_adj t (j + 2) (j + 1) (fin3_add2_ne_add1 j)))
    set d' : T.F × Fin 3 := T.oppSpoke (t, j)
    have h1 : T.triVerts d'.1 (d'.2 + 1) = T.triVerts t (j + 2) := hspec.1.1
    have h2 : T.triVerts d'.1 (d'.2 + 2) = T.triVerts t (j + 1) := hspec.1.2
    refine ⟨d'.2, ?_⟩
    have hspec2 := Classical.choose_spec
      (T.edge_two_faces (T.tri_adj d'.1 (d'.2 + 2) (d'.2 + 1) (fin3_add2_ne_add1 d'.2)))
    have heq : T.oppSpoke (d'.1, d'.2) = (t, j) := (hspec2.2 (t, j) ⟨h2.symm, h1.symm⟩).symm
    have hfst : (T.oppSpoke (d'.1, d'.2)).1 = t := congrArg Prod.fst heq
    rw [← hj]
    exact hfst⟩
  loopless := ⟨fun t ⟨j, hj⟩ => by
    have hspec := (Classical.choose_spec
      (T.edge_two_faces (T.tri_adj t (j + 2) (j + 1) (fin3_add2_ne_add1 j)))).1
    set d' : T.F × Fin 3 := T.oppSpoke (t, j)
    have h1 : T.triVerts d'.1 (d'.2 + 1) = T.triVerts t (j + 2) := hspec.1
    have h2 : T.triVerts d'.1 (d'.2 + 2) = T.triVerts t (j + 1) := hspec.2
    have h1' : T.triVerts t (d'.2 + 1) = T.triVerts t (j + 2) := by
      simpa [d', hj] using h1
    have h2' : T.triVerts t (d'.2 + 2) = T.triVerts t (j + 1) := by
      simpa [d', hj] using h2
    have hinj : Function.Injective (T.triVerts t) := fun a b hab => by
      by_contra hne'
      exact (T.tri_adj t a b hne').ne hab
    exact fin3_opp_impossible d'.2 j (hinj h1') (hinj h2')⟩

/-- Occupied dual edges `E_occ(ω)` in `T` for a site coloring `ω : T.V → Bool`. -/
noncomputable def occupiedDualEdges (T : PeriodicTriangulation) (ω : T.V → Bool) :
    Set (Sym2 T.F) :=
  {e | ∃ d : T.F × Fin 3, T.dualEdgeOfSpoke d = e ∧
    ω (T.triVerts d.1 (d.2 + 1)) ≠ ω (T.triVerts d.1 (d.2 + 2))}

/-- A finite dual edge set `L : Finset (Sym2 T.F)` is a finite simple dual circuit in `Γ`. -/
def IsSimpleFiniteDualCircuit (T : PeriodicTriangulation) (L : Finset (Sym2 T.F)) : Prop :=
  L.Nonempty ∧
    (∀ e ∈ L, ∃ d : T.F × Fin 3, T.dualEdgeOfSpoke d = e) ∧
    (∀ t : T.F,
      let deg := (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (t, j) ∈ L)).card
      deg = 0 ∨ deg = 2) ∧
    ∀ t u : T.F,
      (∃ j : Fin 3, T.dualEdgeOfSpoke (t, j) ∈ L) →
      (∃ k : Fin 3, T.dualEdgeOfSpoke (u, k) ∈ L) →
      (SimpleGraph.fromEdgeSet (L : Set (Sym2 T.F))).Reachable t u

/-- A dual vertex `t ∈ F` lies on a finite dual edge set `L`. -/
def vertexOnDualSet (T : PeriodicTriangulation) (L : Finset (Sym2 T.F)) (t : T.F) : Prop :=
  ∃ j : Fin 3, T.dualEdgeOfSpoke (t, j) ∈ L

/-- Two spokes `d₁, d₂` lie in the same connected component of `Γ \ L` for a finite dual circuit `L`. -/
def spokeInSameComp (T : PeriodicTriangulation) (L : Finset (Sym2 T.F))
    (d₁ d₂ : T.F × Fin 3) : Prop :=
  T.dualEdgeOfSpoke d₁ ∉ L ∧ T.dualEdgeOfSpoke d₂ ∉ L ∧
    (T.dualEdgeOfSpoke d₁ = T.dualEdgeOfSpoke d₂ ∨
      ∃ (u₁ u₂ : T.F) (hu₁ : ¬ T.vertexOnDualSet L u₁) (hu₂ : ¬ T.vertexOnDualSet L u₂),
        (u₁ = d₁.1 ∨ u₁ = (T.oppSpoke d₁).1) ∧
        (u₂ = d₂.1 ∨ u₂ = (T.oppSpoke d₂).1) ∧
        (T.dualGraph.induce {v : T.F | ¬ T.vertexOnDualSet L v}).Reachable ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩)

/-- Carrier type for an infinite-volume label `λ = (L, C)`. The predicate `IsActiveLabel`
requires an occupied finite simple dual circuit `L` and a component `C` of `Γ \ L`. -/
abbrev Label (T : PeriodicTriangulation) := Finset (Sym2 T.F) × Set (T.F × Fin 3)

/-- Predicate that `lam = (L, C)` is an active finite-wall label in configuration `ω : T.V → Bool`. -/
def IsActiveLabel (T : PeriodicTriangulation) (ω : T.V → Bool) (lam : T.Label) : Prop :=
  T.IsSimpleFiniteDualCircuit lam.1 ∧
    (∀ e ∈ lam.1, e ∈ T.occupiedDualEdges ω) ∧
    ∃ d : T.F × Fin 3, T.dualEdgeOfSpoke d ∉ lam.1 ∧
      lam.2 = {d' | T.spokeInSameComp lam.1 d d'}

/-- Infinite-volume component indicator `(Z_t)_λ` evaluated at a label `lam = (L, C)`. -/
noncomputable def Zval (T : PeriodicTriangulation) (ω : T.V → Bool) (lam : T.Label) (t : T.F) : ℂ := by
  classical
  exact ∑ j : Fin 3, omega3 ^ (j.val : ℕ) *
    (if T.IsActiveLabel ω lam ∧ T.dualEdgeOfSpoke (t, j) ∉ lam.1 ∧ (t, j) ∈ lam.2
     then (1 : ℂ) else 0)

/-- Finite set of tagged triangles of an active finite-wall label `lam = (L, C)`: triangles `t` on
`L` whose missing spoke lies in `C`. -/
def taggedFaces (T : PeriodicTriangulation) (lam : T.Label) : Set T.F :=
  {t | T.vertexOnDualSet lam.1 t ∧ ∃ j : Fin 3, T.dualEdgeOfSpoke (t, j) ∉ lam.1 ∧ (t, j) ∈ lam.2}

/-- Infinite-volume displacement fields `U_λ(g), Q_λ(g), V_λ(g)` for `g : T.F → ℂ` at unit spacing.
On `T_ε = ε T`, multiply `pCoeff` and `qCoeff` by `ε`. -/
noncomputable def UfieldInf (T : PeriodicTriangulation) (g : T.F → ℂ) (ω : T.V → Bool)
    (lam : T.Label) : ℂ :=
  ∑' t : T.F, g t * pCoeff (T.triPos t) * T.Zval ω lam t

noncomputable def QfieldInf (T : PeriodicTriangulation) (g : T.F → ℂ) (ω : T.V → Bool)
    (lam : T.Label) : ℂ :=
  ∑' t : T.F, g t * qCoeff (T.triPos t) * starRingEnd ℂ (T.Zval ω lam t)

noncomputable def VfieldInf (T : PeriodicTriangulation) (g : T.F → ℂ) (ω : T.V → Bool)
    (lam : T.Label) : ℂ :=
  T.UfieldInf g ω lam + T.QfieldInf g ω lam

/-- Average barycenter `b(λ)` of a finite nonempty tagged triangle set `S : Finset T.F`. -/
noncomputable def avgBarycenter (T : PeriodicTriangulation) (S : Finset T.F) : ℂ :=
  ((S.card : ℝ) : ℂ)⁻¹ * ∑ t ∈ S, T.barycenter t

/-- Diameter `diam(λ)` of a finite nonempty tagged triangle set `S : Finset T.F`. -/
noncomputable def finsetBaryDiam (T : PeriodicTriangulation) (S : Finset T.F)
    (hS : S.Nonempty) : ℝ :=
  (S ×ˢ S).sup' (hS.product hS) (fun p => ‖T.barycenter p.1 - T.barycenter p.2‖)

/-- A simple primal cycle `cyc` of length `≥ 3` in `T.G`. -/
def IsSimplePrimalCycle (T : PeriodicTriangulation) (cyc : List T.V) : Prop :=
  3 ≤ cyc.length ∧ cyc.Nodup ∧
    ∀ i : Fin cyc.length,
      T.G.Adj cyc[i.val] (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))

/-- The closed polygonal curve in `ℂ` traced by a primal vertex list `P`. -/
def polyCycle (T : PeriodicTriangulation) (P : List T.V) : Set ℂ :=
  ⋃ i : Fin P.length,
    closedSeg (T.pos P[i.val])
      (T.pos (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))))

/-- `U_R ⊆ ℂ \ polyCycle T P` is the canonical open right-hand topological domain of an oriented
simple primal cycle `P`: for every directed edge `P[i] → P[i+1]` and its right-hand triangle `t`
(`triVerts t (j+2) = P[i]`, `triVerts t (j+1) = P[i+1]`), every point of
`openTriangle (T.triPos t)` satisfies `U_R = connectedComponentIn (T.polyCycle P)ᶜ z`. -/
def IsOpenRightDomain (T : PeriodicTriangulation) (P : List T.V) (U_R : Set ℂ) : Prop :=
  ∀ (i : Fin P.length) (t : T.F) (j : Fin 3),
    T.triVerts t (j + 2) = P[i.val] →
    T.triVerts t (j + 1) = P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)) →
    ∀ z ∈ openTriangle (T.triPos t), U_R = connectedComponentIn (T.polyCycle P)ᶜ z

/-- A simple monochromatic primal cycle `P` in `T` is a **rim** of an active finite-wall label
`lam = (L, C)` if its directed edges are precisely the missing sides of the tagged triangles of
`lam`, oriented with `C` on the left and the tagged right-hand triangles on the right
(`P[i+1] - P[i] = v_{j+1} - v_{j+2} = clockwiseSide (T.triPos t) j`). -/
def IsRimOfLabel (T : PeriodicTriangulation) (ω : T.V → Bool) (c : Bool)
    (lam : T.Label) (P : List T.V) : Prop :=
  T.IsActiveLabel ω lam ∧ T.IsSimplePrimalCycle P ∧ (∀ v ∈ P, ω v = c) ∧
    (∀ i : Fin P.length,
      ∃ (t : T.F) (j : Fin 3),
        T.triVerts t (j + 2) = P[i.val] ∧
        T.triVerts t (j + 1) = P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)) ∧
        T.vertexOnDualSet lam.1 t ∧ T.dualEdgeOfSpoke (t, j) ∉ lam.1 ∧ (t, j) ∈ lam.2) ∧
    (∀ t ∈ T.taggedFaces lam,
      ∃ (i : Fin P.length) (j : Fin 3),
        T.triVerts t (j + 2) = P[i.val] ∧
        T.triVerts t (j + 1) = P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))

end PeriodicTriangulation

/-! ### 6. Rectangle and disjoint-occurrence estimates -/

/-- The large-rectangles estimate for site crossings. The theorem
`vertexLR_of_colouring` derives this from the auxiliary colouring data and
the continuous crossing estimate `ColouringLR` in `Statements.lean`. -/
def BollobasRiordanLR (T : PeriodicTriangulation) : Prop :=
  ∀ ρ : ℝ, 1 < ρ → ∃ c : ℝ, 0 < c ∧
    ∀ L : ℝ, 100 * (T.dMax + T.dLambda) ≤ L →
      ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
        ∃ m n θ : ℝ, L ≤ m ∧ L ≤ n ∧ m * n = A ∧ 0 ≤ θ ∧ θ < Real.pi ∧
          c ≤ hProb T PeriodicTriangulation.halfParam θ (ρ * m) n ∧
          c ≤ vProb T PeriodicTriangulation.halfParam θ m (ρ * n)

/-- Uniform Euclidean RSW for `p : unitInterval` (Propositions 2.16 and 2.17). The crossing bounds
apply when both side lengths lie in `[rStar, L₀]` and are vacuous if `L₀ < rStar`. -/
def HasUniformEuclideanRSW (T : PeriodicTriangulation) (p : unitInterval) (rStar L₀ : ℝ)
    (cRSW : ℝ → ℝ) : Prop :=
  10 * (T.dMax + T.dLambda) ≤ rStar ∧
    (∀ ρ : ℝ, 0 < ρ → 0 < cRSW ρ ∧ cRSW ρ ≤ 1 / 2) ∧
    ∀ (ρ r θ : ℝ) (x : ℂ), 0 < ρ → rStar ≤ r → r ≤ L₀ → rStar ≤ ρ * r → ρ * r ≤ L₀ →
      let c := cRSW ρ
      let c' := cRSW (1 / ρ)
      c ≤ (T.percMeasure p).real (horizBlackCross T θ x (ρ * r) r) ∧
      (T.percMeasure p).real (horizBlackCross T θ x (ρ * r) r) ≤ 1 - c' ∧
      c ≤ (T.percMeasure p).real (horizWhiteCross T θ x (ρ * r) r) ∧
      (T.percMeasure p).real (horizWhiteCross T θ x (ρ * r) r) ≤ 1 - c'

end PercolationRSW
