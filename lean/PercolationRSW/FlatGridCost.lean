-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatGridHarris

@[expose] public section

/-!
# The uniform price of the transverse bars

An inward free end gives no upper bound on the radii of its earlier
vertices. Exhaust the event by finite balls before applying local Harris.
No support, simplicity or order assumption is needed in the final bound.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Grid

open MeasureTheory GuardAnnuli ArmSeparation
open Filter (Tendsto atTop Eventually)
open SweepPass (width)
open scoped Classical

variable {T : PeriodicTriangulation} {out : Bool} {R t η s L : ℝ} {m l : ℕ}
  {p : unitInterval} {profile : ℝ → ℝ} {u : Index m η} {i : Fin m}
  {paths : Fin m → List T.V} {z : Fin m → ℂ} {v : T.V}
  {word : Fin m → Bool} {K : Keep T m}

local notation "𝓟" => Measure.real (PeriodicTriangulation.percMeasure T p)

local instance : IsProbabilityMeasure (T.percMeasure p) := by
  unfold PeriodicTriangulation.percMeasure
  infer_instance

theorem OnGrid.adjacent (h : OnGrid T out R t η paths z u) (hv : v ∈ paths i) :
    ∃ w, T.G.Adj v w := by
  have hl : 2 ≤ (paths i).length := by
    obtain ⟨w,hw,_,_,hn,_⟩ := (h.window i).suffix
    exact hn.trans hw.length_le
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hv
  cases k with
  | zero => exact ⟨_,h.walk i 0 (by omega)⟩
  | succ k => exact ⟨_,(h.walk i k hk).symm⟩

theorem grid_dep {P : Finset T.V} (word : Fin m → Bool)
    (hs : ∀ paths z, OnGrid T out R t η paths z u → K paths (faces u) z →
      ∀ i, ∀ v ∈ paths i, v ∈ P) :
    DependsOnFinset (grid T out R t word K u) P := by
  intro ω σ he
  have transfer (ω σ : T.V → Bool) (he : ∀ v ∈ P, ω v = σ v)
      (h : ω ∈ grid T out R t word K u) : σ ∈ grid T out R t word K u := by
    obtain ⟨paths,z,hg,hc,hK⟩ := h
    exact ⟨paths,z,hg,fun i v hv => (he v (hs _ _ hg hK i v hv)).symm.trans (hc i v hv),hK⟩
  exact ⟨transfer ω σ he,transfer σ ω (fun v hv => (he v hv).symm)⟩

theorem grid_ball {B : ℝ} (word : Fin m → Bool)
    (hs : ∀ paths z, OnGrid T out R t η paths z u → K paths (faces u) z →
      ∀ i, ∀ v ∈ paths i, ‖T.pos v‖ ≤ B) :
    DependsOnFinset (grid T out R t word K u) (T.ballVertsFinset 0 B) := by
  apply grid_dep
  intro paths z hg hK i v hv
  obtain ⟨w,hw⟩ := hg.adjacent hv
  exact T.mem_ballVertsFinset_of_adj _ _ hw (by rw [sub_zero]; exact hs _ _ hg hK i v hv)

theorem grid_outward (word : Fin m → Bool) (K : Keep T m) (u : Index m η) :
    DependsOnFinset (grid T true R t word K u)
      (T.ballVertsFinset 0 (2*(R + η*(8*R) + T.dMax))) := by
  apply grid_ball
  intro paths z hg _ i v hv
  have hb := (hg.window i).bound v hv
  simp only [level,sign,↓reduceIte] at hb
  have h := max_le_iff.mp (show box (T.pos v) ≤ R + η*(8*R) + T.dMax by linarith)
  linarith [Complex.norm_le_abs_re_add_abs_im (T.pos v)]

def cutoff (K : Keep T m) (n : ℕ) : Keep T m :=
  fun paths f z => K paths f z ∧ ∀ i, ∀ v ∈ paths i, ‖T.pos v‖ ≤ n

theorem cutoff_dep (word : Fin m → Bool) (K : Keep T m) (u : Index m η) (n : ℕ) :
    DependsOnFinset (grid T out R t word (cutoff K n) u) (T.ballVertsFinset 0 n) :=
  grid_ball word fun _ _ _ h => h.2

theorem cutoff_mono (word : Fin m → Bool) (K : Keep T m) (u : Index m η) :
    Monotone fun n => grid T out R t word (cutoff K n) u := by
  rintro a b hab ω ⟨paths,z,hg,hc,hK,hb⟩
  exact ⟨paths,z,hg,hc,hK,fun i v hv => (hb i v hv).trans (Nat.cast_le.mpr hab)⟩

theorem grid_eq_iUnion (word : Fin m → Bool) (K : Keep T m) (u : Index m η) :
    grid T out R t word K u = ⋃ n, grid T out R t word (cutoff K n) u := by
  ext ω
  constructor
  · rintro ⟨paths,z,hg,hc,hK⟩
    let P := Finset.univ.biUnion fun i => (paths i).toFinset
    obtain ⟨b,hb⟩ := (P.finite_toSet.image fun v => ‖T.pos v‖).bddAbove
    obtain ⟨n,hn⟩ := exists_nat_gt b
    refine Set.mem_iUnion.mpr ⟨n,paths,z,hg,hc,hK,?_⟩
    intro i v hv
    have hmem : v ∈ P := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,List.mem_toFinset.mpr hv⟩
    exact (hb (Set.mem_image_of_mem _ hmem)).trans hn.le
  · intro h
    obtain ⟨_,paths,z,hg,hc,hK,_⟩ := Set.mem_iUnion.mp h
    exact ⟨paths,z,hg,hc,hK⟩

private theorem measurable_dep {A : Event T} {P : Finset T.V}
    (h : DependsOnFinset A P) : MeasurableSet A := by
  have heq : A = P.restrict ⁻¹' {g : P → Bool | extendFalse P g ∈ A} := by
    ext σ
    exact h σ (extendFalse P (P.restrict σ))
      (fun v hv => by simp [extendFalse,Finset.restrict,hv])
  rw [heq]
  exact (Finset.measurable_restrict P) MeasurableSet.of_discrete

theorem grid_measurable (word : Fin m → Bool) (K : Keep T m) (u : Index m η) :
    MeasurableSet (grid T out R t word K u) := by
  rw [grid_eq_iUnion]
  exact MeasurableSet.iUnion fun n => measurable_dep (cutoff_dep word K u n)

theorem free_measurable (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (word : Fin m → Bool) (K : Keep T m) : MeasurableSet (free T out R t η word K) := by
  rw [free_eq_union sc ht]
  exact MeasurableSet.iUnion fun u => grid_measurable word K u

theorem free_dep {P : Finset T.V} (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (h : ∀ u : Index m η, DependsOnFinset (grid T out R t word K u) P) :
    DependsOnFinset (free T out R t η word K) P := by
  rw [free_eq_union sc ht]
  intro ω σ he
  simp only [Set.mem_iUnion]
  exact exists_congr fun u => h u ω σ he

theorem Bar.crosses {ω : T.V → Bool} {c : Bool} (b : Bar T out R u paths i c ω)
    (hη : 0 < η) : ω ∈ crossing T out R u i c := by
  simp only [crossing,HalfPlanePacking.Box.crossing,tile,length_eq hη,
    (rect _ _ _).1,(rect _ _ _).2.1,(rect _ _ _).2.2]
  exact ⟨b.path,b.len,b.walk,b.color,b.interior,b.bottom,b.top⟩

theorem attached_eq (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hR : HasUniformEuclideanRSW T p s L profile)
    (word : Fin m → Bool) (K : Keep T m) (u : Index m η) :
    attached T out R t word K u =
      grid T out R t word K u ∩ (⋂ i, crossing T out R u i (word i)) := by
  ext ω
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨e.paths,e.z,e.onGrid,e.paint,e.keep⟩,
      Set.mem_iInter.mpr fun i => (e.bar i).crosses sc.pos⟩
  · exact fun h => attach sc ht hsmall hR h.1 (Set.mem_iInter.mp h.2)

theorem attached_dep {P : Finset T.V} (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hR : HasUniformEuclideanRSW T p s L profile)
    (hd : DependsOnFinset (grid T out R t word K u) P) :
    DependsOnFinset (attached T out R t word K u)
      (P ∪ Finset.univ.biUnion (patch T out R u)) := by
  rw [attached_eq sc ht hsmall hR]
  intro ω σ he
  refine and_congr (hd ω σ fun v hv => he v (Finset.mem_union_left _ hv)) ?_
  simp only [Set.mem_iInter]
  exact forall_congr' fun i => crossing_dep sc hR out u i (word i) ω σ fun v hv =>
    he v (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hv⟩))

theorem attached_measurable (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hR : HasUniformEuclideanRSW T p s L profile)
    (word : Fin m → Bool) (K : Keep T m) (u : Index m η) :
    MeasurableSet (attached T out R t word K u) := by
  rw [attached_eq sc ht hsmall hR]
  exact (grid_measurable word K u).inter (MeasurableSet.iInter fun i =>
    measurable_dep (crossing_dep sc hR out u i (word i)))

theorem grid_limit {a b : ℝ}
    (h : ∀ n, 𝓟 (grid T out R t word (cutoff K n) u) * a ≤ b) :
    𝓟 (grid T out R t word K u) * a ≤ b := by
  have ht : Tendsto (fun n => (T.percMeasure p) (grid T out R t word (cutoff K n) u))
      atTop (nhds ((T.percMeasure p) (grid T out R t word K u))) := by
    rw [grid_eq_iUnion]
    exact tendsto_measure_iUnion_atTop (cutoff_mono word K u)
  have hr := (ENNReal.tendsto_toReal (measure_ne_top (T.percMeasure p)
    (grid T out R t word K u))).comp ht
  exact le_of_tendsto (hr.mul_const a) (Eventually.of_forall h)

/-- Local Harris with arbitrary geometric restrictions on the old paths,
including in the inward direction. -/
theorem Clear.lower {E : Fin m → Event T} {S : Fin m → Finset T.V} {D : Event T} {q : ℝ}
    (h : Clear T out R t u S) (hq : 0 ≤ q) (hb : ∀ i, q ≤ 𝓟 (E i))
    (hd : ∀ i, DependsOnFinset (E i) (S i)) (hs : Pairwise fun i k => Disjoint (S i) (S k))
    (hu : ∀ i, word i = true → IsUpperSet (E i)) (hl : ∀ i, word i = false → IsLowerSet (E i))
    (hg : grid T out R t word K u ∩ (⋂ i, E i) ⊆ D) :
    𝓟 (grid T out R t word K u) * q^m ≤ 𝓟 D := by
  apply grid_limit
  intro n
  have sub : grid T out R t word (cutoff K n) u ∩ (⋂ i, E i) ⊆ D := by
    rintro ω ⟨⟨paths,z,hg',hc,hK,_⟩,he⟩
    exact hg ⟨⟨paths,z,hg',hc,hK⟩,he⟩
  obtain ⟨e,he⟩ := h.corridors hq hb hd hs hu hl ⟨_,cutoff_dep word K u n⟩ sub
  exact (mul_le_mul_of_nonneg_left he measureReal_nonneg).trans (e.prob p)

/-- One RSW factor per bar, including arbitrary repetitions of half-sides. -/
theorem attached_lower (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hR : HasUniformEuclideanRSW T p s L profile)
    (u : Index m η) :
    𝓟 (grid T out R t word K u) * profile (ratio η)^m ≤ 𝓟 (attached T out R t word K u) := by
  apply grid_limit
  intro n
  refine (attached_lower_of_dep sc ht hsmall hR (out := out)
    ⟨_,cutoff_dep word K u n⟩).trans (measureReal_mono ?_)
  rintro ω ⟨e⟩
  exact ⟨⟨e.paths,e.z,e.onGrid,e.paint,e.keep.1,e.bar⟩⟩

def freeFactor (profile : ℝ → ℝ) (η : ℝ) :=
  profile (ratio η) / (8 * (gridSize (width η) : ℝ))

theorem freeFactor_pos (sc : Scales s L η (8*R) l) (hR : HasUniformEuclideanRSW T p s L profile) :
    0 < freeFactor profile η := by
  unfold freeFactor gridSize
  exact div_pos (factor_pos sc hR) (by positivity)

/-- Fix a grid sequence before gluing. The lower bound and number of
possible sequences depend on the width parameter and arm count only,
with the RSW profile fixed. -/
theorem optimal_attachment (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (hsmall : rad η (8*R) (1/16) ≤ t/10) (hR : HasUniformEuclideanRSW T p s L profile)
    (out : Bool) (word : Fin m → Bool) (K : Keep T m) :
    ∃ u : Index m η, (∀ w : Index m η, 𝓟 (grid T out R t word K w) ≤ 𝓟 (grid T out R t word K u)) ∧
      𝓟 (free T out R t η word K) * freeFactor profile η ^ m ≤
        𝓟 (attached T out R t word K u) := by
  let _ : Nonempty (Index m η) := ⟨fun _ => ((.east,true),⟨0,Nat.zero_lt_succ _⟩)⟩
  obtain ⟨u,hmax,h⟩ := exists_optimal_landing p (grid T out R t word K)
    (free_eq_union (out := out) sc ht word K).subset
  rw [card,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at h
  refine ⟨u,hmax,le_trans ?_ (attached_lower sc ht hsmall hR u)⟩
  rw [freeFactor,div_pow,← mul_div_assoc,div_le_iff₀ (by unfold gridSize; positivity)]
  exact (mul_le_mul_of_nonneg_right h (pow_nonneg (factor_pos sc hR).le m)).trans_eq (by ring)

end PercolationRSW.ArmSweep.Flat.Grid
