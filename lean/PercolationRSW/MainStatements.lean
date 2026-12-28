-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import PercolationRSW.TriangleArea
public import PercolationRSW.HarrisFKG
public import PercolationRSW.EvenSubgraph
public import PercolationRSW.FiniteOrthogonality
public import PercolationRSW.FiniteBessel
public import PercolationRSW.RimsAndSandwich
public import PercolationRSW.HexAndOrdered
public import PercolationRSW.InfiniteVolume
public import PercolationRSW.AllScalesRSW
public import PercolationRSW.ArmsAndPlugs
public import PercolationRSW.TwoSiteGates
public import PercolationRSW.PlanarGeometry
public import PercolationRSW.SphericalCompletion
public import PercolationRSW.BoundedAspectRatio

@[expose] public section

/-!
# Main statements and supporting results

`Theorem_1_1_Statement` combines the five conclusions of Theorem 1.1.
The supporting results below state their hypotheses separately.
-/

namespace PercolationRSW

open scoped BigOperators ComplexConjugate Classical
open MeasureTheory ProbabilityTheory

/-! ### 1. Statements for Theorem 1.1 and Sections 2.1–2.3 -/

/-- **Lemma 2.7 (`lem:component-rims`)**:
In infinite volume on `T` when all occupied dual walls are finite (`ℙ`-a.s. by Prop 2.14(1)):
(1) Every active finite-wall label `lam = (L, C)` whose component `C` contains a dual vertex is
bounded by a simple monochromatic primal rim `P` (`T.IsRimOfLabel ω c lam P`), unique up to cyclic
rotation (`List.IsRotated`), whose tagged right-hand triangles' facing third vertices belong to a
single `!c`-cluster and satisfy `T.VfieldInf (fun _ => 1) ω lam = 0`. The rim `P` uniquely
determines `lam`.
(2) If `C` contains no dual vertex, `C` is an isolated open dual edge with
`T.VfieldInf (fun _ => 1) ω lam = 0`. -/
def ComponentRimsStatement (T : PeriodicTriangulation) : Prop :=
  (∀ (ω : T.V → Bool) (lam : T.Label), T.IsActiveLabel ω lam →
    ((∃ t : T.F, ¬ T.vertexOnDualSet lam.1 t ∧ ∃ j : Fin 3, (t, j) ∈ lam.2) →
      ∃ (c : Bool) (P : List T.V), T.IsRimOfLabel ω c lam P ∧
        ∀ (c' : Bool) (P' : List T.V), T.IsRimOfLabel ω c' lam P' → c' = c ∧ P.IsRotated P') ∧
    (∀ (c : Bool) (P : List T.V), T.IsRimOfLabel ω c lam P →
      (∀ (i₁ i₂ : Fin P.length) (t₁ t₂ : T.F) (j₁ j₂ : Fin 3),
        T.triVerts t₁ (j₁ + 2) = P[i₁.val] →
        T.triVerts t₁ (j₁ + 1) = P[(i₁.val + 1) % P.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i₁.isLt)) →
        T.triVerts t₂ (j₂ + 2) = P[i₂.val] →
        T.triVerts t₂ (j₂ + 1) = P[(i₂.val + 1) % P.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i₂.isLt)) →
        ∃ w : T.G.Walk (T.triVerts t₁ j₁) (T.triVerts t₂ j₂), ∀ z ∈ w.support, ω z = !c) ∧
      T.VfieldInf (fun _ => 1) ω lam = 0) ∧
    T.VfieldInf (fun _ => 1) ω lam = 0) ∧
  (∀ (ω : T.V → Bool) (c₁ c₂ : Bool) (P : List T.V) (lam₁ lam₂ : T.Label),
    T.IsRimOfLabel ω c₁ lam₁ P → T.IsRimOfLabel ω c₂ lam₂ P → lam₁ = lam₂)

/-- **Lemma 2.8 (`lem:no-right-bypass`)**:
A simple monochromatic primal cycle `P` of color `c` in `T` (in a configuration with all occupied
dual walls finite) is a rim of some active finite-wall label `lam` if and only if its canonical
open right-hand topological domain `U_R` (`T.IsOpenRightDomain P U_R`) contains a vertex of color
`!c` and there is no simple `c`-colored primal path joining two distinct vertices of `P` through
`U_R` (no right bypass, including no length-1 right chord). -/
def NoRightBypassStatement (T : PeriodicTriangulation) : Prop :=
  ∀ (ω : T.V → Bool) (c : Bool) (P : List T.V) (U_R : Set ℂ),
    T.IsSimplePrimalCycle P → (∀ v ∈ P, ω v = c) →
    T.IsOpenRightDomain P U_R →
    (∀ e ∈ T.occupiedDualEdges ω, ∃ L : Finset (Sym2 T.F),
      T.IsSimpleFiniteDualCircuit L ∧ (∀ e' ∈ L, e' ∈ T.occupiedDualEdges ω) ∧ e ∈ L) →
    ((∃ lam : T.Label, T.IsRimOfLabel ω c lam P) ↔
      ((∃ w : T.V, T.pos w ∈ U_R ∧ ω w = !c) ∧
       ∀ (u v : T.V) (w : T.G.Walk u v),
         u ∈ P → v ∈ P → u ≠ v → w.IsPath → 1 ≤ w.length →
         (∀ z ∈ w.support, ω z = c) →
         (∀ z ∈ w.support, z ≠ u → z ≠ v → T.pos z ∈ U_R) →
         (w.length = 1 → openSeg (T.pos u) (T.pos v) ⊆ U_R) →
         False))

/-- **Lemma 2.9 (`lem:sandwich`)**:
In `T` with all occupied dual walls finite, given a simple black cycle `γ_B` and a simple white
cycle `γ_W` lying in the canonical open right-hand topological domain `U_RB` of `γ_B`, there exists
a black rim `P` with canonical open right-hand domain `U_RP` such that `γ_B` lies in the closed
left-hand disk (`U_RPᶜ`) and `γ_W` lies in `U_RP`. -/
def SandwichLemmaStatement (T : PeriodicTriangulation) : Prop :=
  ∀ (ω : T.V → Bool) (γ_B γ_W : List T.V) (U_RB : Set ℂ),
    T.IsSimplePrimalCycle γ_B → T.IsSimplePrimalCycle γ_W →
    (∀ v ∈ γ_B, ω v = true) → (∀ v ∈ γ_W, ω v = false) →
    T.IsOpenRightDomain γ_B U_RB →
    (∀ v ∈ γ_W, T.pos v ∈ U_RB) →
    (∀ e ∈ T.occupiedDualEdges ω, ∃ L : Finset (Sym2 T.F),
      T.IsSimpleFiniteDualCircuit L ∧ (∀ e' ∈ L, e' ∈ T.occupiedDualEdges ω) ∧ e ∈ L) →
    ∃ (lam : T.Label) (P : List T.V) (U_RP : Set ℂ),
      T.IsRimOfLabel ω true lam P ∧
      T.IsOpenRightDomain P U_RP ∧
      (∀ v ∈ γ_B, T.pos v ∉ U_RP) ∧
      (∀ v ∈ γ_W, T.pos v ∈ U_RP)

/-- **Lemma 2.10 (`lem:spherical-completion`)**. For any `x` and `R > 4 * T.dMax`, a simple primal cycle has
vertices in `B(x, R + 2 dMax) \ B(x, R - 2 dMax)` and separates the inner disk from the complement
of the outer disk. There exist a finite simple spherical triangulation `T_sph`, a planar patch `P`
and a partial map `ιV : T_sph.V → Option T.V`, injective on its defined domain. Whenever
`ιV v = some u`, `P.embed v = T.pos u`. Every face of `T` with all three vertices in
`B(x, R - 2 dMax)` has a face in `P.Fpl` mapping to it in the given vertex order. -/
def SphericalCompletionStatement (T : PeriodicTriangulation) : Prop :=
  ∀ (x : ℂ) (R : ℝ), 4 * T.dMax < R →
    ∃ (cyc : List T.V) (T_sph : FiniteSphericalTriangulation) (P : T_sph.PlanarPatch)
      (ιV : T_sph.V → Option T.V),
      T.IsSimplePrimalCycle cyc ∧
      (∀ v ∈ cyc, R - 2 * T.dMax ≤ ‖T.pos v - x‖ ∧ ‖T.pos v - x‖ < R + 2 * T.dMax) ∧
      (∀ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) →
        γ 0 ∈ openDisk x (R - 2 * T.dMax) → γ 1 ∉ openDisk x (R + 2 * T.dMax) →
        ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ i : Fin cyc.length,
          γ t ∈ closedSeg (T.pos cyc[i.val])
            (T.pos (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))))) ∧
      (∀ (v₁ v₂ : T_sph.V) (u : T.V), ιV v₁ = some u → ιV v₂ = some u → v₁ = v₂) ∧
      (∀ (v : T_sph.V) (u : T.V), ιV v = some u → P.embed v = T.pos u) ∧
      (∀ (t : T.F), (∀ j : Fin 3, ‖T.pos (T.triVerts t j) - x‖ < R - 2 * T.dMax) →
        ∃ t' ∈ P.Fpl, ∀ j : Fin 3, ιV (T_sph.verts t' j) = some (T.triVerts t j))

/-- **Proposition 2.14(2)–(3) (`prop:inf-vol-bessel`, infinite-volume orthogonality & Bessel)**:
At `p = 1/2` on `T`:
(2) `⟨Z_t, Z_u⟩ = (3/4) δ_{t, u}`, and for every finitely supported (and `ℓ^2(F)`) deterministic
weight `g, h : T.F → ℂ`,
`E ∑_λ |U_λ(g)|^2 = (3/4) ∑_t |g(t) p_t|^2`,
`E ∑_λ |Q_λ(g)|^2 = (3/4) ∑_t |g(t) q_t|^2`,
`E ∑_λ U_λ(g) Q_λ(h) = (3/4) ∑_t g(t) h(t) p_t q_t`,
`E ∑_λ |V_λ(g)|^2 ≤ (3/2) ∑_t |g(t)|^2 (|p_t|^2 + |q_t|^2)`.
(3) `ℙ`-a.s., `V_λ(1) = 0` for every active finite-wall label `λ`. -/
def InfiniteVolumeBesselStatement (T : PeriodicTriangulation) : Prop :=
  (∀ t u : T.F,
    ∫ ω, (∑' lam : T.Label, T.Zval ω lam t * starRingEnd ℂ (T.Zval ω lam u)) ∂T.critMeasure =
      if t = u then (3 / 4 : ℂ) else 0) ∧
  (∀ g h : T.F → ℂ, Summable (fun t => ‖g t‖ ^ 2) → Summable (fun t => ‖h t‖ ^ 2) →
    (∫ ω, (∑' lam : T.Label, ‖T.UfieldInf g ω lam‖ ^ 2) ∂T.critMeasure =
      (3 / 4 : ℝ) * ∑' t : T.F, ‖g t * pCoeff (T.triPos t)‖ ^ 2) ∧
    (∫ ω, (∑' lam : T.Label, ‖T.QfieldInf g ω lam‖ ^ 2) ∂T.critMeasure =
      (3 / 4 : ℝ) * ∑' t : T.F, ‖g t * qCoeff (T.triPos t)‖ ^ 2) ∧
    (∫ ω, (∑' lam : T.Label, T.UfieldInf g ω lam * T.QfieldInf h ω lam) ∂T.critMeasure =
      (3 / 4 : ℂ) * ∑' t : T.F, g t * h t * pCoeff (T.triPos t) * qCoeff (T.triPos t)) ∧
    (∫ ω, (∑' lam : T.Label, ‖T.VfieldInf g ω lam‖ ^ 2) ∂T.critMeasure ≤
      (3 / 2 : ℝ) * ∑' t : T.F, ‖g t‖ ^ 2 *
        (‖pCoeff (T.triPos t)‖ ^ 2 + ‖qCoeff (T.triPos t)‖ ^ 2))) ∧
  (∀ᵐ ω ∂T.critMeasure, ∀ lam : T.Label, T.IsActiveLabel ω lam →
    T.VfieldInf (fun _ => 1) ω lam = 0)

/-- **Proposition 2.15 (`prop:closed-sum-tail`)**:
Stationary closed-sum intensities `Θ(κ) ≤ A'_q(κ) = A_q + |κ|^2 A_p + 2 Re(conj(κ) A_{pq})` and
`Θ₂(κ)` with `|Θ₂(κ)| ≤ Θ(κ)`, together with the vanishing closed-sum tail `θ(M) → 0` as `M → ∞`
(equivalently, at rescaled spacing `ε ↓ 0`, for every bounded box `B ⊂ ℂ` and `a > 0`,
`lim_{ε ↓ 0} E ∑_{b(λ) ∈ B, diam(λ) ≥ a} |ε (Q_λ(1) + κ conj(U_λ(1)))|^2 = 0`). -/
def ClosedSumTailStatement (T : PeriodicTriangulation) : Prop :=
  ∀ (D : Set ℂ), MeasurableSet D →
    (∀ z : ℂ, ∃! a : ℤ × ℤ, z - (a.1 : ℂ) * T.v₁ - (a.2 : ℂ) * T.v₂ ∈ D) →
    ∀ κ : ℂ,
      let Qshift (ω : T.V → Bool) (lam : T.Label) : ℂ :=
        T.QfieldInf (fun _ => 1) ω lam + κ * starRingEnd ℂ (T.UfieldInf (fun _ => 1) ω lam)
      let labelIn (M : ℝ) (ω : T.V → Bool) (lam : T.Label) : Prop :=
        T.IsActiveLabel ω lam ∧
        ∃ (S : Finset T.F) (hS : S.Nonempty),
          (S : Set T.F) = T.taggedFaces lam ∧
          T.avgBarycenter S ∈ D ∧ M ≤ T.finsetBaryDiam S hS
      let Θ : ℝ := T.fundArea⁻¹ *
        ∫ ω, (∑' lam : T.Label, if labelIn 0 ω lam then ‖Qshift ω lam‖ ^ 2 else 0) ∂T.critMeasure
      let Θ₂ : ℂ := ((T.fundArea⁻¹ : ℝ) : ℂ) *
        ∫ ω, (∑' lam : T.Label, if labelIn 0 ω lam then (Qshift ω lam) ^ 2 else 0) ∂T.critMeasure
      let θ (M : ℝ) : ℝ := T.fundArea⁻¹ *
        ∫ ω, (∑' lam : T.Label, if labelIn M ω lam then ‖Qshift ω lam‖ ^ 2 else 0) ∂T.critMeasure
      Θ ≤ T.Aq + ‖κ‖ ^ 2 * T.Ap + 2 * (starRingEnd ℂ κ * T.Apq).re ∧
      ‖Θ₂‖ ≤ Θ ∧
      Filter.Tendsto θ Filter.atTop (nhds 0)

/-- **Proposition 2.16 (`prop:arm-sep-qm`)**
For every `rStar ≥ 10 (dMax + dLambda)`, every RSW function `cRSW`, every `j ≥ 1`, every color
sequence `word : Fin j → Bool`, and every `η₀, η'₀ ∈ (0, 1 / (4 j))`, there exist constants
`c₁, C₁, r₀` and defect constants `C_def : ℕ → ℝ` (all independent of `p` and `L₀`) such that
whenever `HasUniformEuclideanRSW T p rStar L₀ cRSW` holds, in both the bulk and the rotated half-plane,
(1) arm separation, (2) extendability, (3) quasi-multiplicativity, and (4) arms with up to `d`
defects hold across all scales up to `L₀`. -/
def ArmSepQMStatement (T : PeriodicTriangulation) : Prop :=
  ∀ (rStar : ℝ) (cRSW : ℝ → ℝ),
    10 * (T.dMax + T.dLambda) ≤ rStar →
    (∀ ρ : ℝ, 0 < ρ → 0 < cRSW ρ ∧ cRSW ρ ≤ 1 / 2) →
    ∀ {j : ℕ}, 0 < j → ∀ (word : Fin j → Bool) (η₀ η'₀ : ℝ),
      0 < η₀ → η₀ < 1 / (4 * (j : ℝ)) →
      0 < η'₀ → η'₀ < 1 / (4 * (j : ℝ)) →
      ∃ (c₁ C₁ r₀ : ℝ) (C_def : ℕ → ℝ),
        0 < c₁ ∧ c₁ ≤ C₁ ∧ max 1 rStar ≤ r₀ ∧ (∀ d : ℕ, 0 < C_def d) ∧
        ∀ (p : unitInterval) (L₀ : ℝ),
          HasUniformEuclideanRSW T p rStar L₀ cRSW →
          -- (1) Bulk arm separation
          (∀ (x : ℂ) (r R : ℝ) (arcsIn arcsOut : Fin j → AngleArc),
            r₀ ≤ r → 2 * r ≤ R → R ≤ L₀ →
            IsSeparatedArcs η₀ arcsIn → IsSeparatedArcs η'₀ arcsOut →
            c₁ * (T.percMeasure p).real (armEvent T word x r R) ≤
              (T.percMeasure p).real (armEventSeparated T word arcsIn arcsOut x r R)) ∧
          -- (2) Bulk extendability
          (∀ (x : ℂ) (r R : ℝ),
            2 * r₀ ≤ r → 2 * r ≤ R → 2 * R ≤ L₀ →
            c₁ * (T.percMeasure p).real (armEvent T word x r R) ≤
              (T.percMeasure p).real (armEvent T word x (r / 2) (2 * R)) ∧
            (T.percMeasure p).real (armEvent T word x (r / 2) (2 * R)) ≤
              C₁ * (T.percMeasure p).real (armEvent T word x r R)) ∧
          -- (3) Bulk quasi-multiplicativity
          (∀ (x : ℂ) (r₁ r₂ r₃ : ℝ),
            r₀ ≤ r₁ → 2 * r₁ ≤ r₂ → 2 * r₂ ≤ r₃ → r₃ ≤ L₀ →
            c₁ * (T.percMeasure p).real (armEvent T word x r₁ r₂) *
                 (T.percMeasure p).real (armEvent T word x r₂ r₃) ≤
              (T.percMeasure p).real (armEvent T word x r₁ r₃) ∧
            (T.percMeasure p).real (armEvent T word x r₁ r₃) ≤
              C₁ * (T.percMeasure p).real (armEvent T word x r₁ r₂) *
                   (T.percMeasure p).real (armEvent T word x r₂ r₃)) ∧
          -- (4) Bulk arms with up to `d` defects
          (∀ (d : ℕ) (x : ℂ) (r R : ℝ),
            r₀ ≤ r → 2 * r ≤ R → R ≤ L₀ →
            (T.percMeasure p).real (armEventWithDefects T word d x r R) ≤
              C_def d * (1 + Real.log (R / r)) ^ d *
                (T.percMeasure p).real (armEvent T word x r R)) ∧
          -- (5) Rotated half-plane versions of (1)–(4) uniformly in `φ` and `x ∈ ∂H_φ`
          (∀ (φ t : ℝ),
            let x : ℂ := Complex.exp (φ * Complex.I) * (t : ℂ)
            (∀ (r R : ℝ) (arcsIn arcsOut : Fin j → AngleArc),
              r₀ ≤ r → 2 * r ≤ R → R ≤ L₀ →
              IsSeparatedHalfPlaneArcs η₀ arcsIn → IsSeparatedHalfPlaneArcs η'₀ arcsOut →
              c₁ * (T.percMeasure p).real (halfPlaneArmEvent T φ word x r R) ≤
                (T.percMeasure p).real (halfPlaneArmEventSeparated T φ word arcsIn arcsOut x r R)) ∧
            (∀ (r R : ℝ),
              2 * r₀ ≤ r → 2 * r ≤ R → 2 * R ≤ L₀ →
              c₁ * (T.percMeasure p).real (halfPlaneArmEvent T φ word x r R) ≤
                (T.percMeasure p).real (halfPlaneArmEvent T φ word x (r / 2) (2 * R)) ∧
              (T.percMeasure p).real (halfPlaneArmEvent T φ word x (r / 2) (2 * R)) ≤
                C₁ * (T.percMeasure p).real (halfPlaneArmEvent T φ word x r R)) ∧
            (∀ (r₁ r₂ r₃ : ℝ),
              r₀ ≤ r₁ → 2 * r₁ ≤ r₂ → 2 * r₂ ≤ r₃ → r₃ ≤ L₀ →
              c₁ * (T.percMeasure p).real (halfPlaneArmEvent T φ word x r₁ r₂) *
                   (T.percMeasure p).real (halfPlaneArmEvent T φ word x r₂ r₃) ≤
                (T.percMeasure p).real (halfPlaneArmEvent T φ word x r₁ r₃) ∧
              (T.percMeasure p).real (halfPlaneArmEvent T φ word x r₁ r₃) ≤
                C₁ * (T.percMeasure p).real (halfPlaneArmEvent T φ word x r₁ r₂) *
                     (T.percMeasure p).real (halfPlaneArmEvent T φ word x r₂ r₃)) ∧
            (∀ (d : ℕ) (r R : ℝ),
              r₀ ≤ r → 2 * r ≤ R → R ≤ L₀ →
              (T.percMeasure p).real (halfPlaneArmEventWithDefects T φ word d x r R) ≤
                C_def d * (1 + Real.log (R / r)) ^ d *
                  (T.percMeasure p).real (halfPlaneArmEvent T φ word x r R)))

/-- **Proposition 2.17 (`prop:five-arm`)**
`c₅, C₅` depend only on `(T, cRSW)` (independent of `rStar, p, L₀`). The radius `r₅` depends only on
`(T, cRSW, rStar)` (independent of `p, L₀`). The statement covers `word2BW` and `word2WB` as well as
`word3BWB`, `word3WBW`, `word5Poly`, and `word5PolyDual`. -/
def FiveArmAndHalfPlaneStatement (T : PeriodicTriangulation) : Prop :=
  ∀ (cRSW : ℝ → ℝ), (∀ ρ : ℝ, 0 < ρ → 0 < cRSW ρ ∧ cRSW ρ ≤ 1 / 2) →
    ∃ c₅ C₅ : ℝ, 0 < c₅ ∧ c₅ ≤ C₅ ∧
      ∀ (rStar : ℝ), 10 * (T.dMax + T.dLambda) ≤ rStar →
        ∃ r₅ : ℝ, max 1 rStar ≤ r₅ ∧
          ∀ (p : unitInterval) (L₀ : ℝ),
            HasUniformEuclideanRSW T p rStar L₀ cRSW →
            ∀ {r R : ℝ}, r₅ ≤ r → r ≤ R → R ≤ L₀ →
              c₅ * (r / R) ^ 2 ≤ alphaArm T p word5Poly r R ∧
              alphaArm T p word5Poly r R ≤ C₅ * (r / R) ^ 2 ∧
              c₅ * (r / R) ^ 2 ≤ alphaArm T p word5PolyDual r R ∧
              alphaArm T p word5PolyDual r R ≤ C₅ * (r / R) ^ 2 ∧
              ∀ φ : ℝ,
                alphaHalfPlane T p φ word2BW r R ≤ C₅ * (r / R) ∧
                alphaHalfPlane T p φ word2WB r R ≤ C₅ * (r / R) ∧
                alphaHalfPlane T p φ word3BWB r R ≤ C₅ * (r / R) ^ 2 ∧
                alphaHalfPlane T p φ word3WBW r R ≤ C₅ * (r / R) ^ 2

/-- **Lemma 2.22 (`lem:mixed-four-arm`)**:
Mixed-color four-arm bound `ℙ(A_{4, word}(x; s, S)) ≤ C (s / S)^{1 + c_mix}` for every
non-monochromatic 4-arm color sequence `word : Fin 4 → Bool`. -/
def MixedFourArmStatement (T : PeriodicTriangulation) : Prop :=
  ∃ r₀ c_mix C : ℝ, 1 ≤ r₀ ∧ 0 < c_mix ∧ 0 < C ∧
    ∀ (word : Fin 4 → Bool), (∃ i, word i = true) → (∃ i, word i = false) →
      ∀ (x : ℂ) {s S : ℝ}, r₀ ≤ s → s < S →
        (T.critMeasure).real (armEvent T word x s S) ≤ C * (s / S) ^ (1 + c_mix)

/-- Event that some active finite-wall rim `P` in `T` makes two visits to `B(x, s)` separated along
`P` by two complementary arcs each leaving `B(x, S)` (Lemma 2.23). -/
def rimNearReturnEvent (T : PeriodicTriangulation) (x : ℂ) (s S : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ (lam : T.Label) (c : Bool) (P : List T.V), T.IsRimOfLabel ω c lam P ∧
    ∃ (i₁ i₂ j₁ j₂ : Fin P.length),
      i₁.val < j₁.val ∧ j₁.val < i₂.val ∧ i₂.val < j₂.val ∧
      ‖T.pos P[i₁.val] - x‖ < s ∧ ‖T.pos P[i₂.val] - x‖ < s ∧
      S ≤ ‖T.pos P[j₁.val] - x‖ ∧ S ≤ ‖T.pos P[j₂.val] - x‖}

/-- **Lemma 2.23 (`lem:near-return`, probability + `B(x, S)`-locality of witness event)**. -/
def NearReturnWitnessStatement (T : PeriodicTriangulation) : Prop :=
  ∃ r₀ c_ret C : ℝ, max 1 (12 * T.dMax) ≤ r₀ ∧ 0 < c_ret ∧ 0 < C ∧
    ∀ (x : ℂ) {s S : ℝ}, r₀ ≤ s → s < S →
      DependsOnFinset (nearReturnWitness T x s S) (T.ballVertsFinset x S) ∧
      (T.critMeasure).real (nearReturnWitness T x s S) ≤ C * (s / S) ^ (2 + c_ret)

/-- **Lemma 2.23 (`lem:near-return`)**. Rim containment, witness locality and probability bound for `T` alone. Agreeing finite spherical triangulations are outside this statement. -/
def NearReturnStatement (T : PeriodicTriangulation) : Prop :=
  ∃ r₀ c_ret C : ℝ, max 1 (12 * T.dMax) ≤ r₀ ∧ 0 < c_ret ∧ 0 < C ∧
    ∀ (x : ℂ) {s S : ℝ}, r₀ ≤ s → s < S →
      rimNearReturnEvent T x s S ⊆ nearReturnWitness T x s S ∧
      DependsOnFinset (nearReturnWitness T x s S) (T.ballVertsFinset x S) ∧
      (T.critMeasure).real (nearReturnWitness T x s S) ≤ C * (s / S) ^ (2 + c_ret)

/-! ### 2. Supporting results -/

/-- **Lemma 2.2 (`lem:even-subgraph`)**: Uniform even-subgraph law on any finite simple spherical
triangulation `T`. -/
theorem thm_lem_2_2_even_subgraph (T : FiniteSphericalTriangulation)
    (f : Finset (Sym2 T.F) → ℝ) :
    (1 / (2 ^ Fintype.card T.V : ℝ)) * ∑ ω : T.V → Bool, f (T.occupiedDualEdges ω) =
      (1 / (T.evenDualSubgraphs.card : ℝ)) * ∑ S ∈ T.evenDualSubgraphs, f S :=
  even_subgraph_uniform_law T f

/-- **Lemma 2.3 (`lem:two-defect`)**: Two-defect subgraph representation of `K(d₁, d₂)` on any
finite simple spherical triangulation `T`. -/
theorem thm_lem_2_3_two_defect (T : FiniteSphericalTriangulation)
    (d₁ d₂ : T.F × Fin 3) (hne : d₁ ≠ d₂) :
    T.Kcorr d₁ d₂ =
      (1 / ((twoDefectSubgraphs T d₁ d₂).card : ℝ)) *
        ∑ M ∈ twoDefectSubgraphs T d₁ d₂, (numCircuitsOfDefect T d₁ d₂ M : ℝ) :=
  two_defect_representation T d₁ d₂ hne

/-- **Proposition 2.4 (`prop:finite-orthogonality`)**: Exact trivalent orthogonality
`⟨Z_t, Z_u⟩ = (3 / 4) δ_{t, u}` on any finite simple spherical triangulation `T` (proved from
Lean's 3 standard axioms alone). -/
theorem thm_prop_2_4_finite_orthogonality (T : FiniteSphericalTriangulation) (t u : T.F) :
    T.innerZ t u = if t = u then (3 / 4 : ℂ) else 0 :=
  finite_orthogonality T t u

/-- **Lemma 2.5 (`lem:triangle-area`)**: Pure complex-algebra triangle area identity
`|p_t|^2 - |q_t|^2 = (4 / √3) Area(t)` and fundamental-domain density identity `A_p - A_q = √3`. -/
theorem thm_lem_2_5_triangle_area (v : Fin 3 → ℂ) (hpos : 0 < triSignedArea v) :
    ‖pCoeff v‖ ^ 2 - ‖qCoeff v‖ ^ 2 = (4 / Real.sqrt 3) * triArea v ∧
    ‖pCoeff v‖ + ‖qCoeff v‖ ≤ 2 * triDiam v :=
  ⟨(triangle_area_identity hpos).1, norm_pCoeff_add_norm_qCoeff_le v⟩

theorem thm_lem_2_5_Ap_sub_Aq (T : PeriodicTriangulation) :
    T.Ap - T.Aq = Real.sqrt 3 :=
  PeriodicTriangulation.Ap_sub_Aq T

/-- **Corollary 2.6 (`cor:finite-bessel`)**: All five finite Bessel identities on any planar patch
`P` of any finite simple spherical triangulation `T` (proved from Lean's 3 standard axioms). -/
theorem thm_cor_2_6_finite_bessel (T : FiniteSphericalTriangulation) (P : T.PlanarPatch)
    (g h : T.F → ℂ) :
    ((1 / (2 ^ Fintype.card T.V : ℝ)) *
        ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω, ‖T.Ufield P g ω lam‖ ^ 2 =
      (3 / 4 : ℝ) * ∑ t ∈ P.Fpl, ‖g t * pCoeff (fun j => P.embed (T.verts t j))‖ ^ 2) ∧
    ((1 / (2 ^ Fintype.card T.V : ℝ)) *
        ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω, ‖T.Qfield P g ω lam‖ ^ 2 =
      (3 / 4 : ℝ) * ∑ t ∈ P.Fpl, ‖g t * qCoeff (fun j => P.embed (T.verts t j))‖ ^ 2) ∧
    (((1 / (2 ^ Fintype.card T.V : ℝ) : ℝ) : ℂ) *
        ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω, T.Ufield P g ω lam * T.Qfield P h ω lam =
      (3 / 4 : ℂ) * ∑ t ∈ P.Fpl,
        g t * h t * pCoeff (fun j => P.embed (T.verts t j)) *
          qCoeff (fun j => P.embed (T.verts t j))) ∧
    ((1 / (2 ^ Fintype.card T.V : ℝ)) *
        ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω, ‖T.Vfield P g ω lam‖ ^ 2 ≤
      (3 / 2 : ℝ) * ∑ t ∈ P.Fpl, ‖g t‖ ^ 2 *
        (‖pCoeff (fun j => P.embed (T.verts t j))‖ ^ 2 +
         ‖qCoeff (fun j => P.embed (T.verts t j))‖ ^ 2)) ∧
    ((1 / (2 ^ Fintype.card T.V : ℝ)) *
        ∑ ω : T.V → Bool, ∑ lam ∈ T.labelsOf ω,
          ((T.Vfield P g ω lam - 2 * T.Qfield P g ω lam) *
            starRingEnd ℂ (T.Vfield P g ω lam)).re =
      Real.sqrt 3 * ∑ t ∈ P.Fpl,
        triArea (fun j => P.embed (T.verts t j)) * ‖g t‖ ^ 2) :=
  ⟨finite_bessel_U T P g, finite_bessel_Q T P g, finite_bessel_UQ T P g h,
   finite_bessel_V T P g, finite_bessel_area_identity T P g⟩

/-- **Lemma 2.10 (`lem:spherical-completion`)**
Every periodic planar triangulation `T` satisfies `SphericalCompletionStatement T`. -/
theorem thm_lem_2_10_spherical_completion (T : PeriodicTriangulation) :
    SphericalCompletionStatement T :=
  spherical_completion T

/-- **Proposition 2.11 (`prop:br-large-rectangles`)**: Large rectangles `LR_20` from
`BollobasRiordanLR T`. -/
theorem thm_prop_2_11_br_large_rectangles (T : PeriodicTriangulation)
    (hBR : BollobasRiordanLR T) :
    ∃ c : ℝ, 0 < c ∧
      ∀ L : ℝ, 100 * (T.dMax + T.dLambda) ≤ L →
        ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
          ∃ m n θ : ℝ, L ≤ m ∧ L ≤ n ∧ m * n = A ∧ 0 ≤ θ ∧ θ < Real.pi ∧
            c ≤ hProb T PeriodicTriangulation.halfParam θ (20 * m) n ∧
            c ≤ vProb T PeriodicTriangulation.halfParam θ m (20 * n) :=
  br_large_rectangles T hBR

/-- **Lemma 2.12 (`lem:bounded-aspect-ratio`)**
Uniform aspect-ratio bound `1 / C₀ ≤ m / n ≤ C₀` for large rectangles `LR_20` on any periodic
planar triangulation `T` (conditional on the vertex estimate `BollobasRiordanLR T`). -/
theorem thm_lem_2_12_bounded_aspect_ratio (T : PeriodicTriangulation)
    (hBR : BollobasRiordanLR T) :
    ∃ (c C₀ A₀ : ℝ), 0 < c ∧ c ≤ 1 ∧ 1 ≤ C₀ ∧ 0 < A₀ ∧
      ∀ A : ℝ, A₀ ≤ A →
        ∃ m n θ : ℝ,
          100 * (T.dMax + T.dLambda) ≤ n ∧ n ≤ m ∧ m / n ≤ C₀ ∧ m * n = A ∧
          0 ≤ θ ∧ θ < Real.pi ∧
          c ≤ hProb T PeriodicTriangulation.halfParam θ (20 * m) n ∧
          c ≤ vProb T PeriodicTriangulation.halfParam θ m (20 * n) :=
  bounded_aspect_ratio_of_br T hBR

/-- **Theorem 1.1(1) / Theorem 2.13 (`thm:all-scales-rsw`)**
All-scales Euclidean RSW box-crossing bounds in every orientation and aspect ratio
together with the uniform
annulus-circuit lower bound, conditional on the vertex estimate `BollobasRiordanLR T`. -/
theorem thm_thm_2_13_all_scales_rsw (T : PeriodicTriangulation)
    (hBR : BollobasRiordanLR T) :
    AllScalesRSWStatement T :=
  all_scales_rsw_of_br T hBR

/-- **Proposition 2.14(1) (`prop:inf-vol-bessel`, one-arm decay)**
`AllScalesRSWStatement T` directly implies `OneArmDecayStatement T`. -/
theorem thm_prop_2_14_part1_one_arm_decay (T : PeriodicTriangulation)
    (hRSW : AllScalesRSWStatement T) :
    OneArmDecayStatement T := by
  rcases hRSW with ⟨_, r₀, c_circ, _, hr₀, _, hc0, hc1, hcirc⟩
  let r_cut : ℝ := max 1 (3 * r₀ 7)
  exact one_arm_decay_from_annulus_circuits T hc0 hc1 (le_max_left _ _)
    (fun b x r hr => hcirc b x r (le_trans (le_max_right _ _) hr))

/-- **Proposition 2.14(1) (`prop:inf-vol-bessel`, one-arm decay)**
polynomial one-arm decay `α₁(r, R) ≤ C (r / R)^{c₁}` for all
`1 ≤ r ≤ R`, conditional on `BollobasRiordanLR T`. -/
theorem thm_prop_2_14_part1_one_arm_decay_of_br (T : PeriodicTriangulation)
    (hBR : BollobasRiordanLR T) :
    OneArmDecayStatement T :=
  one_arm_decay_of_br T hBR

/-- **Proposition 2.14(1), second half (`prop:inf-vol-bessel`, a.s. finite clusters)**
`AllScalesRSWStatement T` directly implies that `ℙ_{1/2}`-almost surely
every black and white cluster in `T` is bounded (hence finite)! -/
theorem thm_prop_2_14_part1_as_finite_clusters (T : PeriodicTriangulation)
    (hRSW : AllScalesRSWStatement T) :
    T.critMeasure {ω : T.V → Bool | ∃ (v : T.V) (c : Bool),
      ∀ R : ℕ, ∃ (w : T.V) (walk : T.G.Walk v w),
        (∀ z ∈ walk.support, ω z = c) ∧ (R : ℝ) ≤ ‖T.pos w - T.pos v‖} = 0 := by
  obtain ⟨c₁, C, hc₁, hC, h1⟩ := thm_prop_2_14_part1_one_arm_decay T hRSW
  exact as_no_infinite_cluster_of_one_arm T hc₁ hC h1

/-- **Proposition 2.14(1), second half**
`ℙ_{1/2}`-a.s.
no infinite black or white cluster exists, conditional on `BollobasRiordanLR T`. -/
theorem thm_prop_2_14_part1_as_finite_clusters_of_br (T : PeriodicTriangulation)
    (hBR : BollobasRiordanLR T) :
    T.critMeasure {ω : T.V → Bool | ∃ (v : T.V) (c : Bool),
      ∀ R : ℕ, ∃ (w : T.V) (walk : T.G.Walk v w),
        (∀ z ∈ walk.support, ω z = c) ∧ (R : ℝ) ≤ ‖T.pos w - T.pos v‖} = 0 :=
  thm_prop_2_14_part1_as_finite_clusters T (thm_thm_2_13_all_scales_rsw T hBR)

/-- **Proposition 2.15 (`prop:closed-sum-tail`, shifted density formula)**. -/
theorem thm_prop_2_15_shifted_density (T : PeriodicTriangulation) (κ : ℂ) :
    (3 / (4 * T.fundArea)) *
        ∑ t ∈ T.fundFaces, ‖qCoeff (T.triPos t) + κ * starRingEnd ℂ (pCoeff (T.triPos t))‖ ^ 2 =
      T.Aq + ‖κ‖ ^ 2 * T.Ap + 2 * (starRingEnd ℂ κ * T.Apq).re :=
  PeriodicTriangulation.Aq_shifted_eq T κ

/-- **Lemma 2.20 (`lem:hex-indicator`)**: Finite planar Hex duality on any triangulated disk
quadrilateral `D` (via Gale's dual walk). -/
theorem thm_lem_2_20_hex_duality (D : TriangulatedDiskQuad) (ω : D.V → Bool) :
    D.HasMonoPath ω true D.arc1 D.arc3 ∨ D.HasMonoPath ω false D.arc2 D.arc4 :=
  D.hex_duality ω

/-- **Lemma 2.21 (`lem:ordered-colors`)**: Color-sequence invariance of ordered disjoint crossings
in any finite planar rectangle crossing system `R` (given `PlanarRectCrossingSystem`). -/
theorem thm_lem_2_21_ordered_colors (R : PlanarRectCrossingSystem) {k : ℕ}
    (U : Finset R.V) (τ₁ τ₂ : Fin k → Bool) :
    R.orderedCrossingProb U τ₁ = R.orderedCrossingProb U τ₂ :=
  R.ordered_colors_invariance U τ₁ τ₂

/-- **Lemma 2.23 (`lem:near-return`)**
Reimer's inequality, RSW and the five-arm bounds give locality and a probability
bound for the near-return witness. -/
theorem thm_lem_2_23_near_return_witness (T : PeriodicTriangulation)
    (hReimer : ReimerInequality T PeriodicTriangulation.halfParam)
    (hRSW : AllScalesRSWStatement T)
    (h5 : CriticalFiveArmStatement T) :
    NearReturnWitnessStatement T := by
  have h1 := thm_prop_2_14_part1_one_arm_decay T hRSW
  rcases h1 with ⟨c₁, C₁, hc₁, hC₁, h1bd⟩
  rcases h5 with ⟨c₅, C₅, r₅, hc₅, hc5le, hr₅, h5bd⟩
  have hC₅ : 0 < C₅ := lt_of_lt_of_le hc₅ hc5le
  have : IsProbabilityMeasure (T.percMeasure PeriodicTriangulation.halfParam) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  have : IsProbabilityMeasure T.critMeasure := this
  have hle_alpha : ∀ {j : ℕ} (word : Fin j → Bool) (x : ℂ) {r R : ℝ}, r < R →
      (T.critMeasure).real (armEvent T word x r R) ≤
        alphaArm T PeriodicTriangulation.halfParam word r R := by
    intro j word x r R hrR
    unfold alphaArm
    simp only [not_le.mpr hrR, ↓reduceIte]
    have hbdd : BddAbove (Set.range fun y : ℂ =>
        (T.percMeasure PeriodicTriangulation.halfParam).real (armEvent T word y r R)) :=
      ⟨1, by rintro _ ⟨y, rfl⟩; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
    exact le_ciSup hbdd x
  have hw1B : word1B = (fun _ : Fin 1 => true) := funext fun i => by fin_cases i; rfl
  have hw1W : word1W = (fun _ : Fin 1 => false) := funext fun i => by fin_cases i; rfl
  let r_loc : ℝ := max r₅ (12 * T.dMax)
  have hr_loc_ge1 : 1 ≤ r_loc := le_trans hr₅ (le_max_left _ _)
  have hr_loc_ge : max 1 (12 * T.dMax) ≤ r_loc :=
    max_le hr_loc_ge1 (le_max_right _ _)
  obtain ⟨C, hC, hret⟩ := near_return_witness_bound T hReimer hr_loc_ge1 hC₅ hC₁ hc₁
    (fun {x r R} hr hrR =>
      le_trans (hle_alpha word5Poly x hrR) (h5bd (le_trans (le_max_left _ _) hr) (le_of_lt hrR)).2.1)
    (fun {x r R} hr hrR =>
      le_trans (hle_alpha word5PolyDual x hrR)
        (h5bd (le_trans (le_max_left _ _) hr) (le_of_lt hrR)).2.2.2.1)
    (fun {x r R} hr hrR => le_trans (hle_alpha word1B x hrR)
      (by rw [hw1B]; exact h1bd true (le_trans hr_loc_ge1 hr) (le_of_lt hrR)))
    (fun {x r R} hr hrR => le_trans (hle_alpha word1W x hrR)
      (by rw [hw1W]; exact h1bd false (le_trans hr_loc_ge1 hr) (le_of_lt hrR)))
    (fun x r R => ⟨T.ballVertsFinset x (max r R + 2 * T.dMax),
      dependsOnFinset_armEvent T word5Poly x r R,
      dependsOnFinset_armEvent T word5PolyDual x r R,
      dependsOnFinset_armEvent T word1B x r R,
      dependsOnFinset_armEvent T word1W x r R⟩)
  refine ⟨r_loc, c₁, C, hr_loc_ge, hc₁, hC, fun x {s S} hs hsS => ?_⟩
  exact ⟨dependsOnFinset_nearReturnWitness T x (le_trans (le_max_right _ _) hs) hsS,
    hret x hs hsS⟩

/-- The vertex cut in the induced graph in Lemma 2.24(2). -/
theorem thm_lem_2_24_two_site_cut (T : PeriodicTriangulation) (A_verts : Finset T.V)
    (C_in C_out : Set T.V) (ω : T.V → Bool) (c : Bool)
    (hno3 : ¬ Menger.HasDisjointPaths (colorInducedGraph T A_verts ω c)
        {v | v.1 ∈ C_in} {v | v.1 ∈ C_out} 3) :
    ∃ K : Finset T.V, K.card ≤ 2 ∧ (∀ v ∈ K, v ∈ A_verts ∧ ω v = c) ∧
      let ω' : T.V → Bool := fun v => if v ∈ K then !c else ω v
      ∀ (u v : T.V) (w : T.G.Walk u v),
        u ∈ C_in → v ∈ C_out → (∀ z ∈ w.support, z ∈ A_verts ∧ ω' z = c) → False :=
  two_site_color_cut T A_verts C_in C_out ω c hno3

end PercolationRSW
