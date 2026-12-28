-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FiveMass
public import PercolationRSW.SwitchConstruction
public import PercolationRSW.OneArmJoin
public import PercolationRSW.ArmSeparationInduction

@[expose] public section

/-!
# Adaptive switching in the five-arm quadrilateral

All probabilities below live on one product space. At a fixed trace, test
rectangle crossings in an auxiliary configuration, keeping only the colors
in the fresh region. Outside that region even the tested rectangles may
overlap old reveals. Charge the test by local Harris, then partition by
the observed trace. The support for the next step can depend on this trace.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PercolationRSW.SwitchProbability

open MeasureTheory PeriodicTriangulation SimpleGraph FiveArmSwitch SwitchConstruction
open ArmSeparation (sectionOn local_harris Monochrome)
open Annular (Event Bound Preserves)
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {p : unitInterval} {c : Bool}
  {ω σ : T.V → Bool} {S U : Finset T.V} {A E G : Event T} {q d : ℝ}

local instance : IsProbabilityMeasure (T.percMeasure p) := by
  unfold percMeasure
  infer_instance

local notation "ℙ" => Measure.real (PeriodicTriangulation.percMeasure T p)

/-- An auxiliary success with the same spins as the actual sample throughout U. -/
def project (U : Finset T.V) (A : Event T) : Event T :=
  {ω | ∃ ξ ∈ A, ∀ v ∈ U, ξ v = ω v}

theorem project_dep (U : Finset T.V) (A : Event T) : DependsOnFinset (project U A) U := by
  intro ω σ he
  exact ⟨fun ⟨ξ, hξ, h⟩ => ⟨ξ, hξ, fun v hv => (h v hv).trans (he v hv)⟩,
    fun ⟨ξ, hξ, h⟩ => ⟨ξ, hξ, fun v hv => (h v hv).trans (he v hv).symm⟩⟩

theorem project_mono (U : Finset T.V) (h : Preserves c A) : Preserves c (project U A) := by
  rintro ω σ he ⟨ξ, hξ, hU⟩
  refine ⟨fun v => if v ∈ U then σ v else ξ v, h ?_ hξ, fun v hv => ite_eq_left hv⟩
  intro v hv
  by_cases hu : v ∈ U
  · rw [ite_eq_left hu]
    exact he v ((hU v hu).symm.trans hv)
  · rwa [ite_eq_right hu]

theorem project_bound (U : Finset T.V) (h : Bound p c A q) :
    Bound p c (project U A) q :=
  ⟨project_mono U h.mono, ⟨_, project_dep _ _⟩, h.nn,
    h.lower.trans (measureReal_mono fun ω hω => ⟨ω, hω, fun _ _ => rfl⟩)⟩

/-- Only changes inside U in favor of c have to preserve the exterior event. -/
def Local (c : Bool) (U : Finset T.V) (E : Event T) : Prop :=
  ∀ ⦃ω σ⦄, (∀ v ∉ U, ω v = σ v) → (∀ v ∈ U, ω v = c → σ v = c) → ω ∈ E → σ ∈ E

theorem Local.sections (h : Local c U E) (ξ : T.V → Bool) :
    Monochrome c (sectionOn U ξ E) := by
  have hm : Preserves c (sectionOn U ξ E) := by
    intro ω σ he hω
    apply h _ _ hω
    · intro v hv
      simp [hv]
    · intro v hv
      simpa only [ite_eq_left hv] using he v
  cases c
  · exact hm.lower
  · exact hm.upper

theorem Local.inter (h : Local c U E) (hA : DependsOnFinset A S)
    (hd : Disjoint S U) : Local c U (E ∩ A) :=
  fun ω σ h₁ h₂ he => ⟨h h₁ h₂ he.1,
    (hA ω σ (fun v hv => h₁ v (Finset.disjoint_left.mp hd hv))).mp he.2⟩

theorem local_product (hE : DependsOnFinset E S) (hl : Local c U E)
    (hA : Bound p c A q) : ℙ E * q ≤ ℙ (E ∩ project U A) := by
  have h := project_bound U hA
  refine (mul_le_mul_of_nonneg_left h.lower measureReal_nonneg).trans
    (local_harris p hE (project_dep U A) hl.sections ?_)
  cases c
  · exact h.mono.lower
  · exact h.mono.upper

/-- In particular, an entirely unobserved region has its original law. -/
theorem project_independent (hE : DependsOnFinset E S)
    (hd : Disjoint S U) (A : Event T) :
    ℙ (E ∩ project U A) = ℙ E * ℙ (project U A) :=
  percMeasure_inter_eq_mul_of_disjoint T p hd hE (project_dep U A)

theorem dep_inter {V : Finset T.V} (hE : DependsOnFinset E S) (hA : DependsOnFinset A V) :
    DependsOnFinset (E ∩ A) (S ∪ V) := by
  intro ω σ he
  exact and_congr (hE ω σ fun v hv => he v (Finset.mem_union_left _ hv))
    (hA ω σ fun v hv => he v (Finset.mem_union_right _ hv))

private theorem measurable (h : DependsOnFinset E S) : MeasurableSet E := by
  have he : E = S.restrict ⁻¹' {f : S → Bool | extendFalse S f ∈ E} := by
    ext ω
    exact h _ _ fun v hv => by simp [extendFalse, Finset.restrict, hv]
  rw [he]
  exact (Finset.measurable_restrict S) MeasurableSet.of_discrete

/-- A stopped history, including its own queried sites. -/
structure Trace (T : PeriodicTriangulation) where
  seen : Finset T.V
  event : Event T
  dep : DependsOnFinset event seen

namespace Trace

def start (T : PeriodicTriangulation) : Trace T :=
  ⟨∅, Set.univ, fun _ _ _ => Iff.rfl⟩

def add (H K : Trace T) : Trace T :=
  ⟨H.seen ∪ K.seen, H.event ∩ K.event, dep_inter H.dep K.dep⟩

/-- A deterministic procedure need only replay a successful trace when
all its queries give the same answers. -/
def ofReplay {ι : Type*} (read : (T.V → Bool) → Option ι) (seen : ι → Finset T.V)
    (replay : ∀ i ω, read ω = some i → ∀ σ, (∀ v ∈ seen i, ω v = σ v) → read σ = some i)
    (i : ι) : Trace T where
  seen := seen i
  event := {ω | read ω = some i}
  dep ω σ he := ⟨fun h => replay i ω h σ he,
    fun h => replay i σ h ω fun v hv => (he v hv).symm⟩

theorem ofReplay_disjoint {ι : Type*} (read : (T.V → Bool) → Option ι)
    (seen : ι → Finset T.V) (replay) :
    Pairwise fun i j => Disjoint (ofReplay read seen replay i).event
      (ofReplay read seen replay j).event := by
  intro i j h
  exact Set.disjoint_left.mpr fun _ hi hj => h (Option.some.inj (Eq.trans (Eq.symm hi) hj))

end Trace

/-- A sum over successful alternatives, with no uniformity of the supports
and no independence between the alternatives and the triggering event A.
The output is retained in the old history, so the lemma can be iterated. -/
theorem alternatives {ι : Type*} [Fintype ι] (hE : DependsOnFinset E S)
    (hG : MeasurableSet G) (K : ι → Trace T)
    (disj : Pairwise fun i j => Disjoint (K i).event (K j).event)
    (cover : ∀ ω ∈ E, ω ∈ A → ∃ i, ω ∈ (K i).event)
    (hd : 0 ≤ d) (next : ∀ i, (E ∩ (K i).event).Nonempty →
      ℙ (E ∩ (K i).event) * d ≤ ℙ ((E ∩ (K i).event) ∩ G)) :
    ℙ (E ∩ A) * d ≤ ℙ (E ∩ G) := by
  let F := fun i => E ∩ (K i).event
  have hm (i) : MeasurableSet (F i) := measurable (dep_inter hE (K i).dep)
  have hp : Pairwise fun i j => Disjoint (F i) (F j) :=
    fun _ _ h => (disj h).mono Set.inter_subset_right Set.inter_subset_right
  have hsub : E ∩ A ⊆ ⋃ i, F i := by
    rintro ω ⟨he, ha⟩
    obtain ⟨i, hi⟩ := cover ω he ha
    exact Set.mem_iUnion.mpr ⟨i, he, hi⟩
  calc
    _ ≤ ℙ (⋃ i, F i) * d := mul_le_mul_of_nonneg_right (measureReal_mono hsub) hd
    _ = ∑ i, ℙ (F i) * d := by rw [measureReal_iUnion_fintype hp hm, Finset.sum_mul]
    _ ≤ ∑ i, ℙ (F i ∩ G) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : (F i).Nonempty
      · exact next i h
      · simp [Set.not_nonempty_iff_eq_empty.mp h]
    _ = ℙ (⋃ i, F i ∩ G) := (measureReal_iUnion_fintype
      (fun _ _ h => (hp h).mono Set.inter_subset_left Set.inter_subset_left)
      (fun i => (hm i).inter hG)).symm
    _ ≤ ℙ (E ∩ G) := by
      refine measureReal_mono ?_
      exact Set.iUnion_subset fun _ _ h => ⟨h.1.1, h.2⟩

/-! ## Uniform trials from bounded aspect ratios -/

/-- The length is in the direction of the desired crossing, at any angle. -/
structure Box where
  center : ℂ
  angle : ℝ
  length : ℝ
  width : ℝ

def Box.cross (B : Box) (T : PeriodicTriangulation) (c : Bool) : Event T :=
  {ω | HasColorCrossing T c (rotatedRect B.angle B.center B.length B.width)
    (rectLeftSide B.angle B.center B.length B.width)
    (rectRightSide B.angle B.center B.length B.width) ω}

theorem Box.finite (B : Box) (T : PeriodicTriangulation) (c : Bool) :
    ∃ S, DependsOnFinset (B.cross T c) S := by
  refine ⟨_, dependsOnFinset_hasColorCrossing_rect T c B.angle B.center B.length B.width ?_ ?_⟩
  · rintro z ⟨hx, hy⟩
    exact rotatedRect_norm_le (θ := B.angle)
      ⟨by rw [hx, abs_neg, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)],
        by linarith [le_abs_self B.width]⟩
  · rintro z ⟨hx, hy⟩
    exact rotatedRect_norm_le (θ := B.angle)
      ⟨by rw [hx, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)],
        by linarith [le_abs_self B.width]⟩

theorem Box.mono (B : Box) (T : PeriodicTriangulation) (c : Bool) :
    Preserves c (B.cross T c) := by
  rintro ω σ he ⟨l, hn, hw, hc, hi, hf, ht⟩
  exact ⟨l, hn, hw, fun z hz => he z (hc z hz), hi, hf, ht⟩

/-- Uniform over the spatial scales, packing centers and all histories. -/
structure Budget where
  aspect : ℝ
  scale : ℝ
  count : ℕ
  aspect_ge_one : 1 ≤ aspect
  scale_pos : 0 < scale

theorem Budget.aspect_pos (b : Budget) : 0 < b.aspect :=
  zero_lt_one.trans_le b.aspect_ge_one

variable {b : Budget} {r R : ℝ}

/-- A costing rectangle of fixed aspect fits inside the desired rectangle
with its two short sides at exactly the prescribed ends. -/
def Fits (b : Budget) (r : ℝ) (B : Box) : Prop :=
  b.scale * r ≤ B.length / b.aspect ∧ B.length / b.aspect ≤ B.width

def rectangles (T : PeriodicTriangulation) (c : Bool) (L : List Box) : Event T :=
  {ω | ∀ B ∈ L, ω ∈ B.cross T c}

def Prices (T : PeriodicTriangulation) (p : unitInterval) (b : Budget) (r q : ℝ) : Prop :=
  ∀ (c : Bool) (L : List Box), L.length ≤ b.count → (∀ B ∈ L, Fits b r B) →
    Bound p c (rectangles T c L) q

theorem price_of_boxes (h : ∀ (c : Bool) (B : Box), Fits b r B →
    q ≤ ℙ (B.cross T c)) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    Prices T p b r (q ^ b.count) := by
  intro c L hL hf
  have estimate : ∀ l : List Box, (∀ B ∈ l, Fits b r B) →
      Bound p c (rectangles T c l) (q ^ l.length) := by
    intro l
    induction l with
    | nil =>
      intro _
      have eq : rectangles T c [] = Set.univ := by ext; simp [rectangles]
      rw [eq, List.length_nil, pow_zero]
      exact ⟨fun _ _ _ _ => trivial, ⟨∅, fun _ _ _ => Iff.rfl⟩, zero_le_one,
        probReal_univ.ge⟩
    | cons B l ih =>
      intro ha
      have eq : rectangles T c (B :: l) = rectangles T c l ∩ B.cross T c := by
        ext
        simp [rectangles, and_comm]
      rw [eq, List.length_cons, pow_succ]
      exact (ih fun B' hB => ha B' (List.mem_cons_of_mem _ hB)).inter
        ⟨B.mono T c, B.finite T c, hq, h c B (ha B (List.mem_cons_self ..))⟩
  have hb := estimate L hf
  exact ⟨hb.mono, hb.dep, pow_nonneg hq _,
    (pow_le_pow_of_le_one hq hq' hL).trans hb.lower⟩

/-- Just one entry of the RSW profile is used, even when the shapes,
directions and number of boxes depend on the previously observed spins. -/
theorem prices_of_rsw {s : ℝ} {f : ℝ → ℝ}
    (hrs : ∀ L : ℝ, HasUniformEuclideanRSW T p s L f) (hs : s ≤ b.scale * r) :
    Prices T p b r (f b.aspect ^ b.count) := by
  obtain ⟨hq, hq'⟩ := (hrs 0).2.1 _ b.aspect_pos
  apply price_of_boxes _ hq.le (by linarith)
  intro c B hB
  -- Use length/aspect as the height. Require the width in the crossing
  -- direction to be at least the RSW threshold as well.
  have h₁ := hs.trans hB.1
  have hw : b.aspect * (B.length / b.aspect) = B.length := mul_div_cancel₀ _ b.aspect_pos.ne'
  have h₂ : s ≤ B.length := by
    have hk := b.aspect_ge_one
    have hΛ : 0 ≤ T.dLambda := by unfold dLambda; positivity
    have h₀ : 0 ≤ s := by linarith [(hrs 0).1, T.dMax_pos]
    exact h₁.trans ((le_mul_of_one_le_left (h₀.trans h₁) hk).trans_eq hw)
  have hb := (hrs (max (B.length / b.aspect) B.length)).2.2 b.aspect
    (B.length / b.aspect) B.angle B.center b.aspect_pos h₁ (le_max_left _ _)
    (by rwa [hw]) (by rw [hw]; exact le_max_right _ _)
  dsimp only at hb
  rw [hw] at hb
  have hsmall : f b.aspect ≤ ℙ {ω | HasColorCrossing T c
      (rotatedRect B.angle B.center B.length (B.length / b.aspect))
      (rectLeftSide B.angle B.center B.length (B.length / b.aspect))
      (rectRightSide B.angle B.center B.length (B.length / b.aspect)) ω} := by
    cases c
    · exact hb.2.2.1
    · exact hb.1
  refine hsmall.trans (measureReal_mono ?_)
  rintro ω ⟨l, hn, hstep, hc, hi, ⟨x, hx, hx', hx''⟩, ⟨y, hy, hy', hy''⟩⟩
  have ht := hB.2
  refine ⟨l, hn, hstep, hc, ?_, ⟨x, hx, hx', by linarith⟩, ⟨y, hy, hy', by linarith⟩⟩
  intro i h₀ hi'
  obtain ⟨hx, hy⟩ := hi i h₀ hi'
  exact ⟨hx, by linarith⟩

/-- The RSW test may extend outside the fresh region. Only the retained
part of any auxiliary witness may be used in the actual configuration. -/
structure Trial (T : PeriodicTriangulation) (b : Budget) (r : ℝ) where
  fresh : Finset T.V
  boxes : List Box
  count : boxes.length ≤ b.count
  fit : ∀ B ∈ boxes, Fits b r B

namespace Trial

variable (t : Trial T b r)

def success (c : Bool) : Event T := project t.fresh (rectangles T c t.boxes)

theorem gain (h : Prices T p b r q) (hE : DependsOnFinset E S)
    (hl : Local c t.fresh E) : ℙ E * q ≤ ℙ (E ∩ t.success c) :=
  local_product hE hl (h c t.boxes t.count t.fit)

theorem two (u : Trial T b r) (h : Prices T p b r q) (hq : 0 ≤ q)
    (hE : DependsOnFinset E S) (ht : Local true t.fresh E) (hu : Local false u.fresh E)
    (hd : Disjoint t.fresh u.fresh) :
    ℙ E * (q * q) ≤ ℙ ((E ∩ t.success true) ∩ u.success false) := by
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (t.gain h hE ht) hq).trans
    (u.gain h (dep_inter hE (project_dep _ _)) (hu.inter (project_dep _ _) hd))

end Trial

/-! ## Cluster exploration and a stopped lowest crossing

The white component of the bottom edge is discovered by testing the seeds
and the neighbors of discovered sites. Its black vertex boundary is known
at that stopping time. A crossing on that boundary may therefore be chosen
before looking into either upper corridor.
-/

namespace Flood

variable {D : Region T} {B : Set T.V} {v : T.V} {K : Finset T.V}

def cluster (D : Region T) (B : Set T.V) (c : Bool) (ω : T.V → Bool) : Finset T.V :=
  D.vertices.filter (Reaches D ω c Set.univ B)

theorem mem_cluster : v ∈ cluster D B c ω ↔ Reaches D ω c Set.univ B v :=
  Finset.mem_filter.trans ⟨And.right, fun h => ⟨h.start.1, h⟩⟩

def seen (D : Region T) (B : Set T.V) (K : Finset T.V) : Finset T.V :=
  D.vertices.filter fun x => x ∈ B ∨ x ∈ K ∨ ∃ y ∈ K, D.graph.Adj x y

/-- Replaying the observations gives exactly the same component. The
reverse inclusion rules out additional paths from the unexplored side. -/
theorem replay (he : ∀ v ∈ seen D B (cluster D B c ω), ω v = σ v) :
    cluster D B c σ = cluster D B c ω := by
  ext v
  rw [mem_cluster, mem_cluster]
  constructor
  · rintro ⟨z, hz, w, hw⟩
    induction w with
    | nil =>
      obtain ⟨hv, _, hc⟩ := hw _ (Walk.start_mem_support _)
      exact Reaches.here hv trivial
        ((he _ (Finset.mem_filter.mpr ⟨hv, .inl hz⟩)).trans hc) hz
    | @cons x y z e w ih =>
      have h : Reaches D ω c Set.univ B y :=
        ih hz fun a ha => hw a (List.mem_cons_of_mem _ ha)
      obtain ⟨hx, _, hc⟩ := hw _ (List.mem_cons_self ..)
      exact h.step e hx trivial ((he _ (Finset.mem_filter.mpr
        ⟨hx, .inr (.inr ⟨y, mem_cluster.mpr h, e⟩)⟩)).trans hc)
  · rintro ⟨z, hz, w, hw⟩
    refine ⟨z, hz, w, fun x hx => ?_⟩
    have h : x ∈ cluster D B c ω := mem_cluster.mpr
      ⟨z, hz, w.dropUntil x hx, fun _ hy => hw _ (w.support_dropUntil_subset_support hx hy)⟩
    obtain ⟨hd, hu, hc⟩ := hw x hx
    exact ⟨hd, hu, (he _ (Finset.mem_filter.mpr ⟨hd, .inr (.inl h)⟩)).symm.trans hc⟩

def trace (D : Region T) (B : Set T.V) (c : Bool) (K : Finset T.V) : Trace T where
  seen := seen D B K
  event := {ω | cluster D B c ω = K}
  dep ω σ he := by
    constructor
    · intro h
      change cluster D B c ω = K at h
      subst K
      exact replay he
    · intro h
      change cluster D B c σ = K at h
      subst K
      exact replay (fun v hv => (he v hv).symm)

theorem trace_disjoint (D : Region T) (B : Set T.V) (c : Bool) :
    Pairwise fun K L => Disjoint (trace D B c K).event (trace D B c L).event := by
  intro i j h
  exact Set.disjoint_left.mpr fun _ hi hj => h (Eq.trans (Eq.symm hi) hj)

/-- The graph boundary on the unexplored side, excluding the cluster. -/
def rim (D : Region T) (K : Finset T.V) : Set T.V :=
  {x | x ∈ D.vertices ∧ x ∉ K ∧ ∃ y ∈ K, D.graph.Adj x y}

theorem rim_seen (h : v ∈ rim D K) : v ∈ seen D B K :=
  Finset.mem_filter.mpr ⟨h.1, .inr (.inr h.2.2)⟩

theorem rim_spec (he : cluster D B c ω = K) (hv : v ∈ rim D K) :
    ω v = !c ∧ Contact D ω c Set.univ B v := by
  subst K
  obtain ⟨hd, hn, y, hy, e⟩ := hv
  have h := mem_cluster.mp hy
  refine ⟨?_, y, e, h⟩
  have ne : ω v ≠ c := fun hc => hn (mem_cluster.mpr (h.step e hd trivial hc))
  cases c <;> cases hv : ω v <;> simp_all

/-- Any prescribed set strictly beyond this boundary is fresh. -/
theorem fresh (p : unitInterval) (hd : Disjoint (seen D B K) U)
    (hA : DependsOnFinset A U) (a : Bool) :
    (T.percMeasure p).real ((trace D B a K).event ∩ A) =
      (T.percMeasure p).real (trace D B a K).event * (T.percMeasure p).real A :=
  percMeasure_inter_eq_mul_of_disjoint T p hd (trace D B a K).dep hA

end Flood

/-- The middle patch and rail endpoints fixed by the preceding traces.
The sites between the rails do not have to be observed yet. -/
structure Basin (T : PeriodicTriangulation) where
  P : Patch T
  h : ℕ
  room : h + 1 < P.n

namespace Basin

variable (M : Basin T)

def bottom := M.P.arc (M.h + 1) (M.P.n - 1)

def White (ω : T.V → Bool) : Prop :=
  ∀ i, M.h < i → i < M.P.n → ω (M.P.B i) = false

def middle (hw : M.White ω) : Middle T ω true :=
  ⟨M.P, M.h, M.room, hw⟩

abbrev Path := M.P.disk.graph.Walk (M.P.B 0) (M.P.B M.h)

/-- A purely uncolored test on a possible finite trace K. -/
def Spans (K : Finset T.V) : Prop :=
  ∃ w : M.Path, w.IsPath ∧ ∀ x ∈ w.support, x ∈ Flood.rim M.P.disk K

abbrev Index := ↥(M.P.disk.vertices.powerset.filter M.Spans)

def record (i : M.Index) : Trace T := Flood.trace M.P.disk M.bottom false i.val

theorem disjoint : Pairwise fun i j => Disjoint (M.record i).event (M.record j).event :=
  fun _ _ h => Flood.trace_disjoint _ _ _ (fun he => h (Subtype.ext he))

theorem spans (i : M.Index) : M.Spans i.val := (Finset.mem_filter.mp i.property).2

/-- The same simple path for every configuration in the trace. -/
def path (i : M.Index) : M.Path := (M.spans i).choose

theorem simple (i : M.Index) : (M.path i).IsPath := (M.spans i).choose_spec.1

theorem observed (i : M.Index) : ∀ z ∈ (M.path i).support, z ∈ (M.record i).seen :=
  fun z hz => Flood.rim_seen ((M.spans i).choose_spec.2 z hz)

theorem path_spec {i : M.Index} (hi : ω ∈ (M.record i).event) :
    ∀ z ∈ (M.path i).support, z ∈ M.P.disk.vertices ∧ ω z = true ∧
      Contact M.P.disk ω false Set.univ M.bottom z :=
  fun z hz => ⟨((M.spans i).choose_spec.2 z hz).1,
    Flood.rim_spec (c := false) hi ((M.spans i).choose_spec.2 z hz)⟩

theorem cover (hw : M.White ω) (hc : (M.middle hw).crosses) :
    ∃ i, ω ∈ (M.record i).event := by
  let K := Flood.cluster M.P.disk M.bottom false ω
  obtain ⟨w, hs, hg⟩ := (M.middle hw).frontier hc
  have hK : M.Spans K := by
    refine ⟨w, hs, fun x hx => ?_⟩
    obtain ⟨hd, ⟨y, e, hy⟩, hcol⟩ := hg x hx
    refine ⟨hd, ?_, y, Flood.mem_cluster.mpr hy, e⟩
    intro h
    have bad : true = false := hcol.symm.trans (Flood.mem_cluster.mp h).start.2.2
    cases bad
  have hk : K ⊆ M.P.disk.vertices := Finset.filter_subset _ _
  exact ⟨⟨K, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hk, hK⟩⟩, rfl⟩

end Basin

/-! ## The top disk and the five actual targets

The east window and the north side in FiveQuad need not share a vertex.
Use two touching auxiliary arcs in the top patch, each with connections
of its designated color to the corresponding real target. These connections
must stay off the horizontal cut. For example, a black path from the east
window to the north side can itself be the right auxiliary arc. -/

variable {D : Region T} {I : Fin 5 → Set T.V} {X : Set ℂ}
  {W L Z : Set T.V} {v : T.V}

theorem continue_reaches (h : Reaches D ω c W L v)
    (ext : ∀ z ∈ L, ω z = c → Reaches D ω c W Z z) : Reaches D ω c W Z v := by
  obtain ⟨y, hy, w, hw⟩ := h
  obtain ⟨z, hz, u, hu⟩ := ext y hy (hw _ w.end_mem_support).2.2
  refine ⟨z, hz, w.append u, fun x hx => ?_⟩
  exact (Walk.mem_support_append_iff w u |>.mp hx).elim (hw x) (hu x)

/-- Continue a contact while staying in the original target's component.
This retains exactly the disjointness proved by Stage.zones_pairwise. -/
theorem continue_contact (h : Contact D ω c {x | Reaches D ω c W L x} L v)
    (ext : ∀ z ∈ L, ω z = c → Reaches D ω c W Z z) :
    Contact D ω c {x | Reaches D ω c W L x} Z v := by
  apply h.extend
  intro z hz hc
  obtain ⟨y, hy, w, hw⟩ := ext z hz hc
  refine ⟨y, hy, w, fun x hx => ⟨(hw _ hx).1, ?_, (hw _ hx).2.2⟩⟩
  refine ⟨z, hz, (w.takeUntil x hx).reverse, fun t ht => hw t ?_⟩
  rw [Walk.support_reverse, List.mem_reverse] at ht
  exact w.support_takeUntil_subset_support hx ht

/-- A monochromatic guard attached at just one site suffices to bridge
the gap from the common auxiliary corner to a real target. -/
theorem arc_bridge (P : Patch T) {l u : ℕ} (hu : u < P.n)
    (he : P.disk.graph ≤ D.graph) (hd : ∀ z ∈ P.disk.vertices, z ∈ D.vertices)
    (free : P.arc l u ⊆ W) (color : ∀ z ∈ P.arc l u, ω z = c)
    (land : ∃ z ∈ P.arc l u, z ∈ Z) :
    ∀ z ∈ P.arc l u, ω z = c → Reaches D ω c W Z z := by
  obtain ⟨y, hy, hy'⟩ := land
  intro z hz _
  obtain ⟨w, hw⟩ := P.along hu hz hy
  refine ⟨y, hy', w.mapLe he, ?_⟩
  rw [Walk.support_mapLe_eq_support]
  intro x hx
  refine ⟨hd x ?_, free (hw x hx), color x (hw x hx)⟩
  obtain ⟨k, _, rfl⟩ := hw x hx
  exact P.inside k

def above (P : Patch T) (m : ℕ) : Set T.V :=
  {z | z ∈ P.disk.vertices ∧ z ∉ P.arc 0 (m-1)}

/-- Geometric data at the final sweep. These are input walks and two
target extensions. There is no choice of a switch site, no ordering of the
contacts and no disjointness requirement on arms of a given color. -/
structure Window (D : Region T) (I : Fin 5 → Set T.V) where
  P : Patch T
  m : ℕ
  a : ℕ
  corner : ℕ
  z : ℕ
  lo : ℕ
  hi : ℕ
  hlo : 0 < lo
  hhi : hi < m - 1
  ma : m ≤ a
  ac : a ≤ corner
  cz : corner ≤ z
  last : z < P.n
  edges : P.disk.graph ≤ D.graph
  inside : ∀ x ∈ P.disk.vertices, x ∈ D.vertices
  start : P.B 0 ∈ I 3
  finish : P.B (m-1) ∈ I 0

structure Roof (D : Region T) (I : Fin 5 → Set T.V) (ω : T.V → Bool)
    extends Window D I where
  black : ∀ x ∈ P.arc 0 (m-1), ω x = true
  east : ∀ x ∈ P.arc a corner, ω x = true → Reaches D ω true (above P m) (I 1) x
  north : ∀ x ∈ P.arc corner z, ω x = false → Reaches D ω false (above P m) (I 2) x

structure Cap (D : Region T) (I : Fin 5 → Set T.V) (ω : T.V → Bool)
    extends Roof D I ω where
  right : P.Incoming ω true m lo hi (P.arc a corner)
  left : P.Incoming ω false m lo hi (P.arc corner z)

namespace Cap

variable (C : Cap D I ω)

def base := C.P.arc C.lo C.hi

def targets : Fin 5 → Set T.V :=
  ![I 0, C.P.arc C.a C.corner, C.P.arc C.corner C.z, I 3, I 4]

/-- The spanning black path separates the *extended* white contacts.
Only the real-target crossing theorem is needed. -/
theorem separate (meet : Crossing D I) (g : Stage D C.targets ω true true)
    (ht : g.top = above C.P C.m) : g.Separated Set.univ := by
  constructor
  · apply Set.disjoint_left.mpr
    intro x hr hb
    have bad : true = false := (Reaches.start hr).2.2.symm.trans (Reaches.start hb).2.2
    cases bad
  · have sub : g.topLeft ⊆ {z | Reaches D ω false g.top (I 2) z} := by
      intro x hx
      apply continue_reaches (L := C.P.arc C.corner C.z) hx
      rw [ht]
      exact C.north
    apply Disjoint.mono_left sub
    apply g.H.separates
    intro w hw b hb hw' hb'
    have ne {x y} (hx : x ∈ g.H.path.support) (hy : ω y = false) : x ≠ y := by
      rintro rfl
      have bad : true = false := (g.H.good _ hx).2.symm.trans hy
      cases bad
    exact meet (.inl g.H.right) hw g.H.left hb
      (ne g.H.path.end_mem_support hw') (ne g.H.path.end_mem_support hb')
      (ne g.H.path.start_mem_support hw') (ne g.H.path.start_mem_support hb')

theorem switch (meet : Crossing D I) (loc : ∀ z ∈ C.base, T.pos z ∈ X)
    (bottom : ∀ z ∈ C.base, Contact D ω false Set.univ (I 4) z) :
    ω ∈ switchIn D I true X := by
  obtain ⟨g, hsub, ht, _⟩ :=
    stage_of_walks (I := C.targets) C.P C.hlo C.hhi C.ma C.ac C.cz C.last
      C.edges C.inside C.black C.finish (Set.Subset.refl _) (Set.Subset.refl _)
      C.start C.right C.left
  obtain ⟨v, hv, hc⟩ := g.contacts (U := Set.univ) (fun z hz => bottom z (hsub hz))
  have arms (i : Fin 5) : Contact D ω (word true i) (g.zones Set.univ v hv i) (I i) v := by
    fin_cases i
    · exact hc 0
    · apply continue_contact (W := g.top) (L := C.P.arc C.a C.corner) (hc 1)
      rw [ht]
      exact C.east
    · apply continue_contact (W := g.top) (L := C.P.arc C.corner C.z) (hc 2)
      rw [ht]
      exact C.north
    · exact hc 3
    · exact hc 4
  choose f hf using fun i => (arms i).arm (g.avoids hv i)
  obtain ⟨hd, hcol⟩ := g.H.good _ (g.base hv).1
  refine ⟨v, loc v (hsub hv), f, hd, hcol, fun i => (hf i).1, ?_⟩
  intro i j hij x hx hx'
  exact Set.disjoint_left.mp (g.zones_pairwise (C.separate meet g ht) hv hij)
    ((hf i).2 _ hx) ((hf j).2 _ hx')

/-- Attach the bottom continuation at a single anchor, using the stopped
frontier for every candidate site of the sweep. -/
theorem switch_of_record (meet : Crossing D I) (M : Basin T) (i : M.Index)
    (hi : ω ∈ (M.record i).event) (hw : M.White ω)
    (he : M.P.disk.graph ≤ D.graph) (hd : ∀ z ∈ M.P.disk.vertices, z ∈ D.vertices)
    (exit : ∃ z ∈ M.bottom, Reaches D ω false Set.univ (I 4) z)
    (sub : ∀ z ∈ C.base, z ∈ (M.path i).support)
    (loc : ∀ z ∈ M.P.disk.vertices, T.pos z ∈ X) :
    ω ∈ switchIn D I true X := by
  have out := (M.middle hw).outlet he (fun z hz _ => ⟨hd z hz, trivial⟩) exit
  exact C.switch meet (fun z hz => loc z (M.path_spec hi z (sub z hz)).1)
    (fun z hz => out.join (M.path_spec hi z (sub z hz)).2.2)

end Cap

/-! ## Trimming and transferring paths from an auxiliary sample -/

/-- An exterior walk in the actual sample meets a fresh auxiliary walk.
The second walk ends at a neighbor of the cut. Neither the color of that
cut vertex in the auxiliary sample nor any spins past the hit are used. -/
def Arrival (P : Patch T) (m lo hi : ℕ) (target : Set T.V) (c : Bool)
    (U : Finset T.V) (ω ξ : T.V → Bool) : Prop :=
  ∃ x ∈ target, ∃ u, ∃ e : P.disk.graph.Walk x u,
    (∀ z ∈ e.support, z ∈ P.disk.vertices ∧ z ∉ P.arc 0 (m-1) ∧ ω z = c) ∧
    ∃ k, lo ≤ k ∧ k ≤ hi ∧ ∃ v, P.disk.graph.Adj v (P.B k) ∧
      ∃ w : P.disk.graph.Walk u v, ∀ z ∈ w.support,
        z ∈ P.disk.vertices ∧ z ∉ P.arc 0 (m-1) ∧ z ∈ U ∧ ξ z = c

theorem Arrival.incoming {P : Patch T} {m lo hi : ℕ} {ξ : T.V → Bool}
    (h : Arrival P m lo hi L c U ω ξ) (hi' : hi < m-1) (hm : m ≤ P.n)
    (agree : ∀ v ∈ U, ξ v = ω v) : P.Incoming ω c m lo hi L := by
  obtain ⟨x, hx, u, e, he, k, hkl, hku, v, adj, w, hw⟩ := h
  have hk : P.B k ∈ P.arc 0 (m-1) := ⟨k, ⟨Nat.zero_le _, by omega⟩, rfl⟩
  let t := e.append w
  have ht (z) (hz : z ∈ t.support) :
      z ∈ P.disk.vertices ∧ z ∉ P.arc 0 (m-1) ∧ ω z = c := by
    rcases (Walk.mem_support_append_iff e w).mp hz with hz | hz
    · exact he z hz
    obtain ⟨hd, ho, hu, hc⟩ := hw z hz
    exact ⟨hd, ho, (agree z hu).symm.trans hc⟩
  let p := t.append (.cons adj .nil)
  have hp (z) : z ∈ p.support ↔ z ∈ t.support ∨ z = P.B k := by
    rw [show p = t.append (.cons adj .nil) from rfl, Walk.mem_support_append_iff]
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h => h.elim Or.inl (fun h => h.elim
      (fun e => Or.inl (e.symm ▸ t.end_mem_support)) Or.inr),
      fun h => h.imp_right Or.inr⟩
  refine ⟨x, hx, _, p, ⟨_, p.end_mem_support, hk⟩, ?_, ?_⟩
  · intro z hz hn
    have hs := ht z ((hp z |>.mp hz).resolve_right (by rintro rfl; exact hn hk))
    exact ⟨hs.1, hs.2.2⟩
  · intro j hj hmem
    have hj' : P.B j ∈ P.arc 0 (m-1) := ⟨j, ⟨Nat.zero_le _, by omega⟩, rfl⟩
    have eq := ((hp _).mp hmem).resolve_left (fun h => (ht _ h).2.1 hj')
    have hje := P.boundary.inj j (by omega) k (by omega) eq
    omega

/-- For the middle test the two rail portions are already black. The
auxiliary configuration supplies only the intervening sites. -/
structure Rails (M : Basin T) where
  right : ℕ
  left : ℕ
  hr : right ≤ M.h
  hl : left ≤ M.h

namespace Rails

variable {M : Basin T} (F : Rails M)

def Black (ω : T.V → Bool) : Prop :=
  (∀ k ≤ F.right, ω (M.P.B k) = true) ∧
  (∀ k, F.left ≤ k → k ≤ M.h → ω (M.P.B k) = true)

def Trim (U : Finset T.V) (ξ : T.V → Bool) : Prop :=
  ∃ x ∈ M.P.arc 0 F.right, ∃ y ∈ M.P.arc F.left M.h, ∃ w : M.P.disk.graph.Walk x y,
    ∀ z ∈ w.support, z ∈ M.P.disk.vertices ∧
      (z ∈ M.P.arc 0 F.right ∨ z ∈ M.P.arc F.left M.h ∨ z ∈ U ∧ ξ z = true)

theorem succeeds {ξ : T.V → Bool} (hw : M.White ω) (hb : F.Black ω)
    (trim : F.Trim U ξ) (agree : ∀ v ∈ U, ξ v = ω v) :
    ∃ i, ω ∈ (M.record i).event := by
  obtain ⟨x, hx, y, hy, w, hg⟩ := trim
  apply M.cover hw
  apply (M.middle hw).crosses_of_rails F.hr hb.1 hb.2
  refine ⟨x, hx, y, hy, w, fun z hz => ⟨(hg z hz).1, trivial, ?_⟩⟩
  rcases (hg z hz).2 with ⟨k, ⟨_, hk⟩, rfl⟩ | ⟨k, ⟨hk, hk'⟩, rfl⟩ | ⟨hu, hc⟩
  · exact hb.1 k hk
  · exact hb.2 k hk hk'
  · exact (agree _ hu).symm.trans hc

end Rails

/-! ## The finite exterior landing event -/

/-- A mouth at the inner collar and an allowed region for each of the
five exterior walks. The lanes may overlap far from the collar. The
additional restrictions (for example first exits) refer only to the lists. -/
structure Exterior (D : Region T) (I : Fin 5 → Set T.V) where
  mouth : Fin 5 → Set T.V
  lane : Fin 5 → Set T.V
  geometry : (Fin 5 → List T.V) → Prop

namespace Exterior

variable (e : Exterior D I)

def event : Event T :=
  {ω | ∃ l : Fin 5 → List T.V, e.geometry l ∧
    (∀ i, ∃ hn : l i ≠ [], (l i).head hn ∈ e.mouth i ∧ (l i).getLast hn ∈ I i ∧
      IsVertexWalk D.graph (l i) ∧ ∀ z ∈ l i,
        z ∈ D.vertices ∧ z ∈ e.lane i ∧ ω z = word5Poly i) ∧
    ∀ i j, i ≠ j → ∀ z ∈ l i, z ∉ l j}

def sites : Finset T.V := D.vertices.filter fun z => ∃ i, z ∈ e.lane i

/-- It suffices to check the color of every lane that meets the new sites. -/
def Compatible (c : Bool) (U : Finset T.V) : Prop :=
  ∀ i, ∀ z ∈ U, z ∈ e.lane i → word5Poly i = c

theorem retain (h : ∀ i, ∀ z ∈ D.vertices, z ∈ e.lane i →
    ω z = word5Poly i → σ z = word5Poly i) (hw : ω ∈ e.event) : σ ∈ e.event := by
  obtain ⟨l, hg, hl, hd⟩ := hw
  refine ⟨l, hg, fun i => ?_, hd⟩
  obtain ⟨hn, hx, hy, hs, hc⟩ := hl i
  refine ⟨hn, hx, hy, hs, fun z hz => ?_⟩
  obtain ⟨hv, hu, ha⟩ := hc z hz
  exact ⟨hv, hu, h i z hv hu ha⟩

theorem dep : DependsOnFinset e.event e.sites := by
  intro ω σ he
  exact ⟨e.retain fun i z hv hu hc =>
      (he _ (Finset.mem_filter.mpr ⟨hv, i, hu⟩)).symm.trans hc,
    e.retain fun i z hv hu hc => (he _ (Finset.mem_filter.mpr ⟨hv, i, hu⟩)).trans hc⟩

theorem local_of_compatible (h : e.Compatible c U) : Local c U e.event := by
  intro ω σ ho hi
  apply e.retain
  intro i z _ hz hc
  by_cases hu : z ∈ U
  · rw [h i z hu hz] at hc ⊢
    exact hi z hu hc
  · exact (ho z hu).symm.trans hc

/-- Keep the mixed-color exterior event separate from the old stopped
history. It may still involve the T_i part of the next fresh region. -/
def atTrace (H : Trace T) := e.event ∩ H.event

theorem at_dep (H : Trace T) : DependsOnFinset (e.atTrace H) (e.sites ∪ H.seen) :=
  dep_inter e.dep H.dep

theorem at_local {H : Trace T} (h : e.Compatible c U) (hd : Disjoint H.seen U) :
    Local c U (e.atTrace H) := (e.local_of_compatible h).inter H.dep hd

end Exterior

/-! ## Probability along a finite adaptive construction -/

variable {e : Exterior D I} {H : Trace T}

/-- One admissible move from a stopped history. The exterior need only
be monotone in the sites in this test. -/
structure Move (e : Exterior D I) (H : Trace T) (b : Budget) (r : ℝ) (c : Bool)
    extends Trial T b r where
  untouched : Disjoint H.seen fresh
  compatible : e.Compatible c fresh

/-- The stochastic cost of a trial followed by a deterministic partition.
The continuation only needs a proof on nonempty histories. -/
theorem branch {ι : Type*} [Fintype ι] {t : Trial T b r}
    (hG : MeasurableSet G) (K : ι → Trace T)
    (disj : Pairwise fun i j => Disjoint (K i).event (K j).event)
    (trigger : ℙ (e.atTrace H) * q ≤ ℙ (e.atTrace H ∩ t.success c))
    (cover : ∀ ω ∈ e.atTrace H, ∀ ξ ∈ rectangles T c t.boxes,
      (∀ v ∈ t.fresh, ξ v = ω v) → ∃ i, ω ∈ (K i).event)
    (hd : 0 ≤ d) (next : ∀ i, (e.atTrace (H.add (K i))).Nonempty →
      ℙ (e.atTrace (H.add (K i))) * d ≤ ℙ (e.atTrace (H.add (K i)) ∩ G)) :
    ℙ (e.atTrace H) * (q * d) ≤ ℙ (e.atTrace H ∩ G) := by
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right trigger hd).trans
    (alternatives (e.at_dep H) hG K disj ?_ hd ?_)
  · rintro ω ho ⟨ξ, hξ, he⟩
    exact cover ω ho ξ hξ he
  · intro i
    rw [show e.atTrace H ∩ (K i).event = e.atTrace (H.add (K i)) from Set.inter_assoc ..]
    exact next i

/-- A finite deterministic selection of the bottom barrier or the side
barriers. The certificate includes every site inspected to certify the
selected extremal paths and the exterior connections. It can be much
smaller than the union of the auxiliary rectangles. -/
structure Reveal (e : Exterior D I) (H : Trace T) (b : Budget) (r : ℝ) (c : Bool) where
  test : Move e H b r c
  Index : Type
  finite : Fintype Index
  read : (T.V → Bool) → Option Index
  seen : Index → Finset T.V
  replay : ∀ i ω, read ω = some i → ∀ σ, (∀ v ∈ seen i, ω v = σ v) → read σ = some i
  cover : ∀ ω ∈ e.atTrace H, ∀ ξ ∈ rectangles T c test.boxes,
    (∀ v ∈ test.fresh, ξ v = ω v) → ∃ i, read ω = some i

namespace Reveal

variable (a : Reveal e H b r c)

def record := Trace.ofReplay a.read a.seen a.replay

def history (i : a.Index) : Trace T := H.add (a.record i)

theorem gain (prices : Prices T p b r q) (hG : MeasurableSet G) (hd : 0 ≤ d)
    (next : ∀ i, (e.atTrace (a.history i)).Nonempty →
      ℙ (e.atTrace (a.history i)) * d ≤ ℙ (e.atTrace (a.history i) ∩ G)) :
    ℙ (e.atTrace H) * (q * d) ≤ ℙ (e.atTrace H ∩ G) := by
  let _ := a.finite
  exact branch hG a.record (Trace.ofReplay_disjoint _ _ _)
    (a.test.toTrial.gain prices (e.at_dep H) (e.at_local a.test.compatible a.test.untouched))
    a.cover hd next

end Reveal

/-- Both fresh regions are fixed by the previous traces. In
particular the auxiliary samples for the two colors can be different.
The two gluing requirements refer separately to one color each. -/
structure Upper (e : Exterior D I) (H : Trace T) (b : Budget) (r : ℝ)
    (M : Basin T) (i : M.Index) where
  black : Move e (H.add (M.record i)) b r true
  white : Move e (H.add (M.record i)) b r false
  apart : Disjoint black.fresh white.fresh
  roof : ∀ ω ∈ e.atTrace (H.add (M.record i)),
    ∀ ξ ∈ rectangles T true black.boxes, (∀ z ∈ black.fresh, ξ z = ω z) →
    ∃ C : Roof D I ω,
    (∀ z ∈ C.P.arc C.lo C.hi, z ∈ (M.path i).support) ∧
    Arrival C.P C.m C.lo C.hi (C.P.arc C.a C.corner) true black.fresh ω ξ ∧
    (∀ ξ ∈ rectangles T false white.boxes, (∀ z ∈ white.fresh, ξ z = ω z) →
      Arrival C.P C.m C.lo C.hi (C.P.arc C.corner C.z) false white.fresh ω ξ)

/-- The fixed information immediately after the side barriers. In
particular, the old history can be nonmonotone in every revealed site. -/
structure Horizontal (e : Exterior D I) (H : Trace T) (X : Set ℂ)
    (b : Budget) (r : ℝ) where
  M : Basin T
  rails : Rails M
  edges : M.P.disk.graph ≤ D.graph
  inside : ∀ z ∈ M.P.disk.vertices, z ∈ D.vertices
  location : ∀ z ∈ M.P.disk.vertices, T.pos z ∈ X
  barriers : ∀ ω ∈ e.atTrace H, M.White ω ∧ rails.Black ω ∧
    ∃ z ∈ M.bottom, Reaches D ω false Set.univ (I 4) z
  test : Trial T b r
  fresh : Disjoint (e.sites ∪ H.seen) test.fresh
  trim : ∀ ξ ∈ rectangles T true test.boxes, rails.Trim test.fresh ξ
  upper : ∀ i, (e.atTrace (H.add (M.record i))).Nonempty →
    Nonempty (Upper e H b r M i)

namespace Horizontal

variable (a : Horizontal e H X b r)

/-- Exact independence of the middle test from the particular past.
No independence of the exterior and the preceding side barriers is used. -/
theorem independent :
    ℙ (e.atTrace H ∩ a.test.success true) =
      ℙ (e.atTrace H) * ℙ (a.test.success true) :=
  project_independent (e.at_dep H) a.fresh _

theorem terminal (meet : Crossing D I) {i : a.M.Index} (u : Upper e H b r a.M i) :
    (e.atTrace (H.add (a.M.record i)) ∩ u.black.success true) ∩ u.white.success false ⊆
      switchIn D I true X := by
  rintro ω ⟨⟨ho, ξ, hξ, he⟩, σ, hσ, hf⟩
  obtain ⟨C, hsub, hb, hw⟩ := u.roof ω ho ξ hξ he
  have hm := C.ma.trans (C.ac.trans (C.cz.trans C.last.le))
  let cap : Cap D I ω :=
    ⟨C, hb.incoming C.hhi hm he, (hw σ hσ hf).incoming C.hhi hm hf⟩
  obtain ⟨hbot, _, exit⟩ := a.barriers ω ⟨ho.1, ho.2.1⟩
  exact cap.switch_of_record meet a.M i ho.2.2 hbot a.edges a.inside exit hsub a.location

include a in
theorem gain (prices : Prices T p b r q) (hq : 0 ≤ q) (meet : Crossing D I) :
    ℙ (e.atTrace H) * (q * (q * q)) ≤ ℙ (e.atTrace H ∩ switchIn D I true X) := by
  have trigger : ℙ (e.atTrace H) * q ≤ ℙ (e.atTrace H ∩ a.test.success true) := by
    rw [a.independent]
    exact mul_le_mul_of_nonneg_left
      (project_bound a.test.fresh (prices true _ a.test.count a.test.fit)).lower
      measureReal_nonneg
  refine branch (measurableSet_switchIn ..) a.M.record a.M.disjoint trigger ?_
    (mul_nonneg hq hq) ?_
  · intro ω ho ξ hξ he
    obtain ⟨hw, hb, _⟩ := a.barriers ω ho
    exact a.rails.succeeds hw hb (a.trim ξ hξ) he
  · intro i hi
    obtain ⟨u⟩ := a.upper i hi
    have lower := u.black.toTrial.two u.white.toTrial prices hq
      (e.at_dep (H.add (a.M.record i)))
      (e.at_local u.black.compatible u.black.untouched)
      (e.at_local u.white.compatible u.white.untouched) u.apart
    exact lower.trans (measureReal_mono fun _ h => ⟨h.1.1, a.terminal meet u h⟩)

end Horizontal

/-- A three-stage construction at one center. The paired black side
barriers cost one monochrome list of boxes. The middle crossing has a
separate, independent test. Neither the indices nor the supports have
to be uniform across histories. -/
structure Construction (e : Exterior D I) (X : Set ℂ) (b : Budget) (r : ℝ) where
  bottom : Reveal e (Trace.start T) b r false
  sides : ∀ i, (e.atTrace (bottom.history i)).Nonempty →
    ∃ a : Reveal e (bottom.history i) b r true,
      ∀ j, (e.atTrace (a.history j)).Nonempty →
        Nonempty (Horizontal e (a.history j) X b r)

/-- Five paid monochrome lists: bottom, sides, horizontal, black, white.
The proof sums exact cylinder probabilities, also at degenerate p. -/
theorem Construction.product (C : Construction e X b r)
    (prices : Prices T p b r q) (hq : 0 ≤ q) (meet : Crossing D I) :
    ℙ e.event * q ^ 5 ≤ ℙ (e.event ∩ switchIn D I true X) := by
  have hg := measurableSet_switchIn D I true X
  have eq : e.atTrace (Trace.start T) = e.event := Set.inter_univ _
  rw [← eq, show q ^ 5 = q * (q * (q * (q * q))) by ring]
  apply C.bottom.gain prices hg (by positivity)
  intro i hi
  obtain ⟨a, ha⟩ := C.sides i hi
  apply a.gain prices hg (by positivity)
  intro j hj
  obtain ⟨m⟩ := ha j hj
  exact m.gain prices hq meet

end

end PercolationRSW.SwitchProbability

namespace PercolationRSW.FiveQuad

open MeasureTheory PeriodicTriangulation SwitchProbability FiveArmSwitch

variable {T : PeriodicTriangulation}

/-- The three scales/position parameters here are r, R and the packing center x. -/
abbrev ExteriorFamily (T : PeriodicTriangulation) :=
  ∀ (_r R : ℝ) (_x : ℂ), Exterior (domain T R) (ends T R)

/-- The initial exterior comparison at the prescribed mouths. This is a
separate landing problem, including the change of center and outer domain. -/
def ExteriorComparison (e : ExteriorFamily T) : Prop :=
  ∃ a s : ℝ, 0 < a ∧ ∀ {r R : ℝ}, s ≤ r → 40*r ≤ R →
    ∀ x : ℂ, openDisk x (4*r) ⊆ openDisk 0 (R/2) →
      a * alphaArm T halfParam word5Poly r R ≤ T.critMeasure.real (e r R x).event

/-- Purely deterministic input: a uniform box budget, the two barrier
explorations, the middle patch, and the landing walks for its stopped
frontiers. No probability inequality occurs in this condition. -/
def FreshConstruction (e : ExteriorFamily T) : Prop :=
  ∃ (b : Budget) (s : ℝ), ∀ {r R : ℝ}, s ≤ r → 40*r ≤ R →
    ∀ x : ℂ, openDisk x (4*r) ⊆ openDisk 0 (R/2) →
      Nonempty (Construction (e r R x) (openDisk x (4*r)) b r)

/-- Uniform comparison even with the original exterior event retained. -/
theorem switching_comparison {e : ExteriorFamily T}
    (hBR : BollobasRiordanLR T) (h : FreshConstruction e) :
    ∃ q s : ℝ, 0 < q ∧ ∀ {r R : ℝ}, s ≤ r → 40*r ≤ R →
      ∀ x : ℂ, openDisk x (4*r) ⊆ openDisk 0 (R/2) →
        T.critMeasure.real (e r R x).event * q ≤
          T.critMeasure.real ((e r R x).event ∩
            switchIn (domain T R) (ends T R) true (openDisk x (4*r))) := by
  obtain ⟨b, s, hc⟩ := h
  obtain ⟨a, f, _, hf, hrs⟩ := critical_uniform_rsw_of_br T hBR
  have hp := (hf b.aspect b.aspect_pos).1
  refine ⟨(f b.aspect ^ b.count) ^ 5, max s (max T.dMax (a / b.scale)), by positivity, ?_⟩
  intro r R hr hR x hx
  simp only [max_le_iff] at hr
  have ha : a ≤ b.scale * r := by
    rw [mul_comm]
    exact (div_le_iff₀ b.scale_pos).mp hr.2.2
  obtain ⟨C⟩ := hc hr.1 hR x hx
  exact C.product (prices_of_rsw hrs ha) (by positivity)
    (crosses T (by linarith [hr.2.1, T.dMax_pos]))

/-- Proposition 2.17, the local mass needed for both FiveQuad estimates.
All stochastic inputs after the exterior landing follow from RSW. -/
theorem mass_of_switching {e : ExteriorFamily T}
    (hBR : BollobasRiordanLR T) (land : ExteriorComparison e)
    (geom : FreshConstruction e) : Mass T := by
  obtain ⟨a, s, ha, hland⟩ := land
  obtain ⟨q, t, hq, hswitch⟩ := switching_comparison hBR geom
  have : IsProbabilityMeasure T.critMeasure := by
    unfold critMeasure percMeasure
    infer_instance
  refine ⟨q * a, max s t, by positivity, ?_⟩
  intro r R hr hR x hx
  obtain ⟨hs, ht⟩ := max_le_iff.mp hr
  rw [mul_assoc, mul_comm q]
  exact (mul_le_mul_of_nonneg_right (hland hs hR x hx) hq.le).trans
    ((hswitch ht hR x hx).trans (measureReal_mono Set.inter_subset_right))

end PercolationRSW.FiveQuad

namespace PercolationRSW.SwitchProbability

open MeasureTheory PeriodicTriangulation SimpleGraph FiveArmSwitch SwitchConstruction
open Annular (Event)
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {c : Bool} {ω σ : T.V → Bool} {U : Finset T.V}

/-! ## Concrete bottom and side explorations

The same exploration works in all three orientations. Use a patch with
three auxiliary boundary arcs. Paint the two terminal arcs c and the
edge facing outwards !c, without querying any of their true spins.
The retained crossing, with these auxiliary arcs removed, is in the
actual sample. The connector from outside is stopped at its first hit.
-/

/-- Trim a walk to the stretch from its last visit to A before its first
visit to B. Only the endpoints can be in the terminal sets. -/
theorem between {V : Type*} {G : SimpleGraph V} {A B : Set V} {x y : V}
    (w : G.Walk x y) (hx : x ∈ A) (hy : y ∈ B) (hd : Disjoint A B) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ u : G.Walk a b, u.IsPath ∧
      ∀ z ∈ u.support, z ∈ w.support ∧ (z ∈ A → z = a) ∧ (z ∈ B → z = b) := by
  obtain ⟨b, hb, v, p, e, q, rfl, hp⟩ :=
    first_entry w (Set.disjoint_left.mp hd hx) ⟨y, w.end_mem_support, hy⟩
  let t := p.append (.cons e .nil)
  have ht (z) (hz : z ∈ t.support) :
      z ∈ (p.append (.cons e q)).support ∧ (z ∈ B → z = b) := by
    rw [Walk.mem_support_append_iff]
    rcases (Walk.mem_support_append_iff ..).mp hz with h | h
    · exact ⟨.inl h, fun h' => (hp _ h h').elim⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | rfl
    · exact ⟨.inl p.end_mem_support, fun h => (hp _ p.end_mem_support h).elim⟩
    · exact ⟨.inr (List.mem_cons_of_mem _ q.start_mem_support), fun _ => rfl⟩
  obtain ⟨a, ha, u, f, d, g, hrev, hf⟩ :=
    first_entry t.reverse (Set.disjoint_right.mp hd hb) ⟨x, t.reverse.end_mem_support, hx⟩
  let s := f.append (.cons d .nil)
  refine ⟨a, ha, b, hb, s.reverse.bypass, s.reverse.bypass_isPath, fun z hz => ?_⟩
  have hs := s.reverse.support_bypass_subset_support hz
  rw [Walk.support_reverse, List.mem_reverse] at hs
  have hm : z ∈ f.support ∨ z = a := by
    rcases (Walk.mem_support_append_iff ..).mp hs with h | h
    · exact .inl h
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | rfl
    · exact .inl f.end_mem_support
    · exact .inr rfl
  have ht' : z ∈ t.support := by
    rw [← List.mem_reverse, ← Walk.support_reverse, hrev, Walk.mem_support_append_iff]
    exact hm.imp_right (by rintro rfl; exact List.mem_cons_of_mem _ g.start_mem_support)
  exact ⟨(ht z ht').1, fun h => hm.resolve_left (fun hf' => hf z hf' h), (ht z ht').2⟩

structure Fence (T : PeriodicTriangulation) where
  M : Basin T
  F : Rails M
  ordered : F.right < F.left

namespace Fence

variable (f : Fence T)

def A := f.M.P.arc 0 f.F.right
def B := f.M.P.arc f.F.left f.M.h

def live : Finset T.V := f.M.P.disk.vertices.filter fun z =>
  z ∉ f.A ∧ z ∉ f.B ∧ z ∉ f.M.bottom

theorem disjoint : Disjoint f.A f.B := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨k, ⟨_, hk⟩, rfl⟩ ⟨j, ⟨hj, hj'⟩, he⟩
  have := f.F.hr
  have := f.ordered
  have := f.M.room
  have := f.M.P.boundary.inj j (by omega) k (by omega) he
  omega

theorem off_bottom {x : T.V} (hx : x ∈ f.A ∨ x ∈ f.B) : x ∉ f.M.bottom := by
  have h : x ∈ f.M.P.arc 0 f.M.h := by
    rcases hx with ⟨k, ⟨hk, hk'⟩, rfl⟩ | ⟨k, ⟨_, hk⟩, rfl⟩
    · exact ⟨k, ⟨hk, hk'.trans f.F.hr⟩, rfl⟩
    · exact ⟨k, ⟨Nat.zero_le _, hk⟩, rfl⟩
  obtain ⟨k, ⟨_, hk⟩, rfl⟩ := h
  rintro ⟨j, ⟨hj, hj'⟩, he⟩
  have := f.M.room
  have := f.M.P.boundary.inj j (by omega) k (by omega) he
  omega

def paint (c : Bool) (ω : T.V → Bool) (z : T.V) : Bool :=
  if z ∈ f.M.bottom then !c else if z ∈ f.A ∨ z ∈ f.B then c else ω z

theorem on_rail {x : T.V} (h : x ∈ f.A ∨ x ∈ f.B) : f.paint c ω x = c := by
  simp only [paint, ite_eq_right (f.off_bottom h), ite_eq_left h]

theorem on_live {x : T.V} (h : x ∈ f.live) : f.paint c ω x = ω x := by
  obtain ⟨_, ha, hb, hm⟩ := Finset.mem_filter.mp h
  simp [paint, ha, hb, hm]

def middle (c : Bool) (ω : T.V → Bool) : Middle T (f.paint c ω) c where
  P := f.M.P
  h := f.M.h
  room := f.M.room
  white i hi hi' := ite_eq_left (show f.M.P.B i ∈ f.M.bottom from
    ⟨i, ⟨hi, by omega⟩, rfl⟩)

def cluster (c : Bool) (ω : T.V → Bool) :=
  Flood.cluster f.M.P.disk f.M.bottom (!c) (f.paint c ω)

/-- The two endpoints are on auxiliary rails. Every remaining vertex
of the trimmed path is genuine on the corresponding trace. -/
structure Cut (i : f.M.Index) where
  a : T.V
  b : T.V
  ha : a ∈ f.A
  hb : b ∈ f.B
  w : f.M.P.disk.graph.Walk a b
  simple : w.IsPath
  sub : ∀ z ∈ w.support, z ∈ (f.M.path i).support ∧
    (z ∈ f.A → z = a) ∧ (z ∈ f.B → z = b)

theorem hasCut (i : f.M.Index) : Nonempty (f.Cut i) := by
  have ha : f.M.P.B 0 ∈ f.A := ⟨0, ⟨le_rfl, Nat.zero_le _⟩, rfl⟩
  have hb : f.M.P.B f.M.h ∈ f.B := ⟨_, ⟨f.F.hl, le_rfl⟩, rfl⟩
  obtain ⟨a, ha, b, hb, w, hs, hw⟩ := between (f.M.path i) ha hb f.disjoint
  exact ⟨a, b, ha, hb, w, hs, hw⟩

def cut (i : f.M.Index) : f.Cut i := Classical.choice (f.hasCut i)

def body (i : f.M.Index) : Set T.V :=
  {z | z ∈ (f.cut i).w.support ∧ z ∉ f.A ∧ z ∉ f.B}

theorem cut_color {i : f.M.Index} (hi : f.cluster c ω = i.val) :
    ∀ z ∈ (f.cut i).w.support, z ∈ f.M.P.disk.vertices ∧ f.paint c ω z = c := by
  intro z hz
  have h := (f.M.spans i).choose_spec.2 z ((f.cut i).sub z hz).1
  have hc := (Flood.rim_spec (c := !c) (ω := f.paint c ω) (B := f.M.bottom) hi h).1
  exact ⟨h.1, by simpa using hc⟩

theorem body_color {i : f.M.Index} (hi : f.cluster c ω = i.val) :
    ∀ z ∈ f.body i, z ∈ f.live ∧ ω z = c := by
  rintro z ⟨hz, ha, hb⟩
  obtain ⟨hd, hc⟩ := f.cut_color hi z hz
  have hm : z ∉ f.M.bottom := by
    intro h
    rw [paint, ite_eq_left h] at hc
    cases c <;> cases hc
  have hv : z ∈ f.live := Finset.mem_filter.mpr ⟨hd, ha, hb, hm⟩
  exact ⟨hv, (f.on_live hv).symm.trans hc⟩

/-- An ordinary crossing in the free strip, allowed to touch the rails.
No lowest, leftmost or rightmost choice occurs in the input. -/
def Across (c : Bool) (ω : T.V → Bool) : Prop :=
  ∃ x ∈ f.A, ∃ y ∈ f.B, ∃ w : f.M.P.disk.graph.Walk x y, ∀ z ∈ w.support,
    z ∈ f.M.P.disk.vertices ∧ (z ∈ f.A ∨ z ∈ f.B ∨ z ∈ f.live ∧ ω z = c)

theorem index_of_across (cross : f.Across c ω) :
    ∃ i : f.M.Index, f.cluster c ω = i.val := by
  obtain ⟨x, hx, y, hy, w, hw⟩ := cross
  have hc : (f.middle c ω).crosses := by
    apply (f.middle c ω).crosses_of_rails (l := f.F.left) f.F.hr
    · exact fun k hk => f.on_rail (.inl ⟨k, ⟨Nat.zero_le _, hk⟩, rfl⟩)
    · exact fun k hk hk' => f.on_rail (.inr ⟨k, ⟨hk, hk'⟩, rfl⟩)
    · refine ⟨x, hx, y, hy, w, fun z hz => ⟨(hw z hz).1, trivial, ?_⟩⟩
      rcases (hw z hz).2 with h | h | ⟨h, hh⟩
      · exact f.on_rail (.inl h)
      · exact f.on_rail (.inr h)
      · exact (f.on_live h).trans hh
  obtain ⟨p, hs, hp⟩ := (f.middle c ω).frontier hc
  have span : f.M.Spans (f.cluster c ω) := by
    refine ⟨p, hs, fun z hz => ?_⟩
    obtain ⟨hd, ⟨y, e, hy⟩, hcol⟩ := hp z hz
    refine ⟨hd, ?_, y, Flood.mem_cluster.mpr hy, e⟩
    intro h
    have bad : c = !c := hcol.symm.trans (Flood.mem_cluster.mp h).start.2.2
    cases c <;> cases bad
  have hk : f.cluster c ω ⊆ f.M.P.disk.vertices := Finset.filter_subset _ _
  exact ⟨⟨_, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hk, span⟩⟩, rfl⟩

/-- Genuine sites on the cut or connected to the auxiliary outer edge
without using the cut or the two rails. This is a function of i alone. -/
def outer (i : f.M.Index) : Finset T.V :=
  f.live.filter fun z => z ∈ f.body i ∨
    ∃ y ∈ f.M.bottom, ∃ w : f.M.P.disk.graph.Walk z y, ∀ x ∈ w.support,
      x ∈ f.M.bottom ∨ (x ∈ f.live ∧ x ∉ f.body i)

theorem seen_outer {i : f.M.Index} (hi : f.cluster c ω = i.val)
    {z : T.V} (hz : z ∈ Flood.seen f.M.P.disk f.M.bottom i.val) (hv : z ∈ f.live) :
    z ∈ f.outer i := by
  refine Finset.mem_filter.mpr ⟨hv, ?_⟩
  by_cases h : z ∈ f.body i
  · exact .inl h
  right
  have conn (x) (hx : x ∈ i.val) :
      Reaches f.M.P.disk (f.paint c ω) (!c) Set.univ f.M.bottom x :=
    Flood.mem_cluster.mp (show x ∈ f.cluster c ω by rwa [hi])
  have keep (x) (hd : x ∈ f.M.P.disk.vertices) (hc : f.paint c ω x = !c) :
      x ∈ f.M.bottom ∨ x ∈ f.live ∧ x ∉ f.body i := by
    by_cases hm : x ∈ f.M.bottom
    · exact .inl hm
    have bad (he : f.paint c ω x = c) : False := by
      have h' := he.symm.trans hc
      cases c <;> cases h'
    exact .inr ⟨Finset.mem_filter.mpr ⟨hd, fun ha => bad (f.on_rail (.inl ha)),
      fun hb => bad (f.on_rail (.inr hb)), hm⟩,
      fun hx => bad (f.cut_color hi x hx.1).2⟩
  rcases (Finset.mem_filter.mp hz).2 with hb | hk | ⟨x, hx, e⟩
  · exact ((Finset.mem_filter.mp hv).2.2.2 hb).elim
  · obtain ⟨y, hy, w, hw⟩ := conn z hk
    exact ⟨y, hy, w, fun x hx => keep x (hw x hx).1 (hw x hx).2.2⟩
  · obtain ⟨y, hy, w, hw⟩ := conn x hx
    refine ⟨y, hy, .cons e w, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact .inr ⟨hv, h⟩
    · exact keep u (hw u hu).1 (hw u hu).2.2

/-- In particular none of the sites behind the selected barrier need
to be queried to identify it. -/
theorem replay {i : f.M.Index} (hi : f.cluster c ω = i.val)
    (he : ∀ z ∈ f.outer i, ω z = σ z) : f.cluster c σ = i.val := by
  refine Eq.trans (Flood.replay ?_) hi
  intro z hz
  change z ∈ Flood.seen f.M.P.disk f.M.bottom (f.cluster c ω) at hz
  rw [hi] at hz
  by_cases h : z ∈ f.live
  · rw [f.on_live h, f.on_live h, he z (f.seen_outer hi hz h)]
  obtain ⟨hd, _⟩ := Finset.mem_filter.mp hz
  unfold paint
  split
  · rfl
  next hb =>
    split
    · rfl
    next ha =>
      exact (h (Finset.mem_filter.mpr ⟨hd, fun h => ha (.inl h),
        fun h => ha (.inr h), hb⟩)).elim

/-! ### The transverse feed into a barrier -/

/-- The vertical feed hits the actual part of the trimmed crossing. The
feed starts with a single edge from the auxiliary bottom onto a live site.
It may touch the opposite edge of the patch more than once. -/
theorem hit (i : f.M.Index)
    (seed : ∀ k, f.M.h < k → k < f.M.P.n → f.M.P.B k ∈ i.val) {k l : ℕ} {u : T.V}
    (hk : f.M.h < k) (hk' : k < f.M.P.n) (hl : f.F.right < l) (hl' : l < f.F.left)
    (e : f.M.P.disk.graph.Adj (f.M.P.B k) u) (w : f.M.P.disk.graph.Walk u (f.M.P.B l))
    (live : ∀ z ∈ w.support, z ∈ f.live) :
    ∃ z ∈ w.support, z ∈ f.body i := by
  obtain ⟨a, ⟨_, ha⟩, he⟩ := (f.cut i).ha
  obtain ⟨b, ⟨hb, hb'⟩, he'⟩ := (f.cut i).hb
  have meet : PathsMeet f.M.P.disk (f.cut i).a (f.M.P.B l) (f.cut i).b (f.M.P.B k) := by
    rw [← he, ← he']
    exact Disk.pathsMeet_of_cycle f.M.P.simple f.M.P.ccw 0 (ha.trans_lt hl)
      (hl'.trans_le hb) (hb'.trans_lt hk) hk'.le
  let t := Walk.cons e w
  obtain ⟨z, hz, hz'⟩ := meet.walks (f.cut i).w t.reverse
    (fun z hz => ((f.M.spans i).choose_spec.2 z ((f.cut i).sub z hz).1).1) (by
      intro z hz
      rw [Walk.support_reverse, List.mem_reverse] at hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact f.M.P.inside k
      · exact (Finset.mem_filter.mp (live z hz)).1)
  rw [Walk.support_reverse, List.mem_reverse] at hz'
  rcases List.mem_cons.mp hz' with rfl | hz'
  · -- For a realizable trace the cut misses the auxiliary bottom.
    have h := (f.M.spans i).choose_spec.2 _ ((f.cut i).sub _ hz).1
    exact False.elim (h.2.1 (seed k hk hk'))
  obtain ⟨_, ha, hb, _⟩ := Finset.mem_filter.mp (live z hz')
  exact ⟨z, hz', hz, ha, hb⟩

theorem seeds {i : f.M.Index} (hi : f.cluster c ω = i.val)
    (k : ℕ) (hk : f.M.h < k) (hk' : k < f.M.P.n) : f.M.P.B k ∈ i.val := by
  rw [← hi]
  have h : f.M.P.B k ∈ f.M.bottom := ⟨k, ⟨hk, by omega⟩, rfl⟩
  exact Flood.mem_cluster.mpr (Reaches.here (f.M.P.inside _) trivial (ite_eq_left h) h)

/-- Stop the vertical feed on first reaching the barrier. This proof
keeps the whole prefix in the support calculated from i. -/
theorem first_reach (i : f.M.Index) {u v y : T.V} (hy : y ∈ f.M.bottom)
    (e : f.M.P.disk.graph.Adj y u) (w : f.M.P.disk.graph.Walk u v)
    (hw : ∀ z ∈ w.support, z ∈ f.live ∧ ω z = c)
    (hh : ∃ z ∈ w.support, z ∈ f.body i) :
    Reaches f.M.P.disk ω c ↑(f.outer i) (f.body i) u := by
  have bodyLive (x) (hx : x ∈ w.support) (hb : x ∈ f.body i) :
      x ∈ f.M.P.disk.vertices ∧ x ∈ f.outer i ∧ ω x = c :=
    ⟨(Finset.mem_filter.mp (hw x hx).1).1, Finset.mem_filter.mpr ⟨(hw x hx).1, .inl hb⟩,
      (hw x hx).2⟩
  by_cases hu : u ∈ f.body i
  · obtain ⟨hd, ho, hc⟩ := bodyLive _ w.start_mem_support hu
    exact Reaches.here hd ho hc hu
  obtain ⟨b, hb, a, q, edge, s, rfl, hq⟩ := first_entry w hu hh
  have pre (x) (hx : x ∈ q.support) := hw x ((Walk.mem_support_append_iff ..).mpr (.inl hx))
  have hb' := bodyLive b ((Walk.mem_support_append_iff ..).mpr
    (.inr (List.mem_cons_of_mem _ s.start_mem_support))) hb
  refine ⟨b, hb, q.append (.cons edge .nil), fun x hx => ?_⟩
  have hx' : x ∈ q.support ∨ x = b := by
    rcases (Walk.mem_support_append_iff ..).mp hx with h | h
    · exact .inl h
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | rfl
    · exact .inl q.end_mem_support
    · exact .inr rfl
  rcases hx' with hx' | rfl
  · obtain ⟨hv, hc⟩ := pre x hx'
    refine ⟨(Finset.mem_filter.mp hv).1, Finset.mem_filter.mpr
      ⟨hv, .inr ⟨y, hy, (Walk.cons e (q.takeUntil x hx')).reverse, ?_⟩⟩, hc⟩
    intro z hz
    rw [Walk.support_reverse, List.mem_reverse] at hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact .inl hy
    have ht := q.support_takeUntil_subset_support hx' hz
    exact .inr ⟨(pre z ht).1, hq z ht⟩
  · exact hb'

end Fence

/-- The extra inspected strip joins a transverse bar at a landing mouth
to the first live vertex of the feed. A walk can visit a junction twice,
so this representation also permits a bar with a branch. -/
structure Feed (T : PeriodicTriangulation) where
  f : Fence T
  strip : Finset T.V
  transverse : List T.V → Prop

namespace Feed

variable (d : Feed T)

abbrev Index := d.f.M.Index

def extra (ω : T.V → Bool) (c : Bool) (u : T.V) : Prop :=
  ∃ l : List T.V, d.transverse l ∧ IsVertexWalk T.G l ∧ u ∈ l ∧
    ∀ z ∈ l, z ∈ d.strip ∧ ω z = c

def Vertical (c : Bool) (ω : T.V → Bool) : Prop :=
  ∃ k l, d.f.M.h < k ∧ k < d.f.M.P.n ∧ d.f.F.right < l ∧ l < d.f.F.left ∧
    ∃ u, d.f.M.P.disk.graph.Adj (d.f.M.P.B k) u ∧ d.extra ω c u ∧
      ∃ w : d.f.M.P.disk.graph.Walk u (d.f.M.P.B l),
        ∀ z ∈ w.support, z ∈ d.f.live ∧ ω z = c

/-- The successful stopping event, including a *truncated* transverse feed. -/
def stopped (c : Bool) (i : d.Index) : Event T :=
  {ω | d.f.cluster c ω = i.val ∧
    ∃ u, d.extra ω c u ∧ Reaches d.f.M.P.disk ω c ↑(d.f.outer i) (d.f.body i) u}

def queried (i : d.Index) : Finset T.V := d.f.outer i ∪ d.strip

theorem stops (h₁ : d.f.Across c ω) (h₂ : d.Vertical c ω) :
    ∃ i, ω ∈ d.stopped c i := by
  obtain ⟨i, hi⟩ := d.f.index_of_across h₁
  obtain ⟨k, l, hk, hk', hl, hl', u, e, hx, w, hw⟩ := h₂
  have hh := d.f.hit i (d.f.seeds hi) hk hk' hl hl' e w (fun z hz => (hw z hz).1)
  exact ⟨i, hi, u, hx, d.f.first_reach i ⟨k, ⟨hk, by omega⟩, rfl⟩ e w hw hh⟩

theorem replay {i : d.Index} (hi : ω ∈ d.stopped c i)
    (he : ∀ z ∈ d.queried i, ω z = σ z) : σ ∈ d.stopped c i := by
  obtain ⟨h, u, ⟨l, ht, hs, hu, hl⟩, y, hy, w, hw⟩ := hi
  have ho (z) (hz : z ∈ d.f.outer i) := he z (Finset.mem_union_left _ hz)
  refine ⟨d.f.replay h ho, u, ⟨l, ht, hs, hu, fun z hz => ?_⟩, y, hy, w, fun z hz => ?_⟩
  · obtain ⟨hm, hc⟩ := hl z hz
    exact ⟨hm, (he z (Finset.mem_union_right _ hm)).symm.trans hc⟩
  · obtain ⟨hd, hm, hc⟩ := hw z hz
    exact ⟨hd, hm, (ho z hm).symm.trans hc⟩

theorem unique {i j : d.Index} (hi : ω ∈ d.stopped c i) (hj : ω ∈ d.stopped c j) :
    i = j := Subtype.ext (hi.1.symm.trans hj.1)

theorem queried_sub (i : d.Index) : d.queried i ⊆ d.f.live ∪ d.strip := by
  intro z hz
  exact Finset.mem_union.mpr ((Finset.mem_union.mp hz).imp_left
    fun h => (Finset.mem_filter.mp h).1)

/-- Only the actual strip and the retained part of the sample are needed.
A vertical test in an auxiliary sample can traverse the whole patch. -/
theorem transfer {ξ : T.V → Bool} (h₁ : d.f.Across c ξ) (h₂ : d.Vertical c ξ)
    (hU : d.f.live ∪ d.strip ⊆ U) (he : ∀ z ∈ U, ξ z = ω z) :
    ∃ i, ω ∈ d.stopped c i := by
  obtain ⟨i, hi⟩ := d.stops h₁ h₂
  exact ⟨i, d.replay hi (fun z hz => he z (hU (d.queried_sub i hz)))⟩

end Feed

/-! ### Charging one bottom feed or a pair of side feeds -/

variable {D : Region T} {I : Fin 5 → Set T.V} {e : Exterior D I} {H : Trace T}
  {b : Budget} {r : ℝ} {X : Set ℂ} {n : ℕ}

/-- A single monochrome RSW test for n barriers. It is enough to trim
the auxiliary crossings into ordinary crossings and transverse feeds on
the fixed patches, without mentioning the selected paths. -/
structure Barriers (e : Exterior D I) (H : Trace T) (b : Budget) (r : ℝ)
    (c : Bool) (n : ℕ) where
  test : Move e H b r c
  feed : Fin n → Feed T
  subset : ∀ j, (feed j).f.live ∪ (feed j).strip ⊆ test.fresh
  trim : ∀ ξ ∈ rectangles T c test.boxes, ∀ j, (feed j).f.Across c ξ ∧ (feed j).Vertical c ξ

namespace Barriers

variable (a : Barriers e H b r c n)

abbrev Index := ∀ j, (a.feed j).Index

def done (ω : T.V → Bool) (i : a.Index) : Prop :=
  ∀ j, ω ∈ (a.feed j).stopped c (i j)

def read (ω : T.V → Bool) : Option a.Index :=
  if h : ∃ i, a.done ω i then some h.choose else none

theorem read_iff (i : a.Index) : a.read ω = some i ↔ a.done ω i := by
  unfold read
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec,
      fun hi => funext fun j => (a.feed j).unique (h.choose_spec j) (hi j)⟩
  next h =>
    exact ⟨by simp, fun hi => (h ⟨i, hi⟩).elim⟩

def seen (i : a.Index) := Finset.univ.biUnion fun j => (a.feed j).queried (i j)

theorem seen_sub (i : a.Index) : a.seen i ⊆ a.test.fresh := by
  intro z hz
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hz
  exact a.subset j ((a.feed j).queried_sub _ hj)

theorem replay (i : a.Index) (ω) (hi : a.read ω = some i)
    (σ) (he : ∀ z ∈ a.seen i, ω z = σ z) : a.read σ = some i := by
  rw [a.read_iff] at hi ⊢
  intro j
  exact (a.feed j).replay (hi j) fun z hz =>
    he z (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hz⟩)

/-- Both disjointness and the support of the selected outcome are now
theorems. The reader records the clusters, not all rectangle spins. -/
def reveal : Reveal e H b r c where
  test := a.test
  Index := a.Index
  finite := inferInstance
  read := a.read
  seen := a.seen
  replay := a.replay
  cover ω _ ξ hξ he := by
    choose i hi using fun j =>
      (a.feed j).transfer (a.trim ξ hξ j).1 (a.trim ξ hξ j).2 (a.subset j) he
    exact ⟨i, (a.read_iff _).mpr hi⟩

abbrev history (i : a.Index) : Trace T := a.reveal.history i

theorem stopped {i : a.Index} (hi : ω ∈ (a.history i).event) (j : Fin n) :
    ω ∈ (a.feed j).stopped c (i j) := (a.read_iff i).mp hi.2 j

theorem color {i : a.Index} (hi : ω ∈ (a.history i).event) (j : Fin n) :
    ∀ z ∈ (a.feed j).f.body (i j), ω z = c :=
  fun z hz => ((a.feed j).f.body_color (a.stopped hi j).1 z hz).2

end Barriers

/-! ### Joining the stopped connector to a real target -/

private theorem within {V : Type*} {G : SimpleGraph V} {a b u v : V}
    (w : G.Walk a b) (hu : u ∈ w.support) (hv : v ∈ w.support) :
    ∃ p : G.Walk u v, ∀ z ∈ p.support, z ∈ w.support := by
  refine ⟨(w.takeUntil u hu).reverse.append (w.takeUntil v hv), fun z hz => ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
  exact hz.elim (fun h => w.support_takeUntil_subset_support hu h)
    (fun h => w.support_takeUntil_subset_support hv h)

private theorem drop_first {V : Type*} {G : SimpleGraph V} {a b u v : V}
    (w : G.Walk a b) (hs : w.IsPath)
    (hu : u ∈ w.support) (hv : v ∈ w.support) (hua : u ≠ a) (hva : v ≠ a) :
    ∃ x, ∃ t : G.Walk x b, t.IsPath ∧ u ∈ t.support ∧ v ∈ t.support ∧
      ∀ z ∈ t.support, z ∈ w.support ∧ z ≠ a := by
  cases w with
  | nil => exact (hua (List.mem_singleton.mp hu)).elim
  | cons h w =>
    refine ⟨_, w, ?_, (List.mem_cons.mp hu).resolve_left hua,
      (List.mem_cons.mp hv).resolve_left hva, fun z hz =>
        ⟨List.mem_cons_of_mem _ hz, fun he => (List.nodup_cons.mp hs.support_nodup).1
          (he ▸ hz)⟩⟩
    exact hs.of_cons

theorem Fence.connected (f : Fence T) {i : f.M.Index} {u v : T.V}
    (hu : u ∈ f.body i) (hv : v ∈ f.body i) :
    ∃ w : f.M.P.disk.graph.Walk u v, ∀ z ∈ w.support, z ∈ f.body i := by
  obtain ⟨x, p, hp, hu', hv', hs⟩ := drop_first (f.cut i).w (f.cut i).simple hu.1 hv.1
    (fun h => hu.2.1 (h.symm ▸ (f.cut i).ha)) (fun h => hv.2.1 (h.symm ▸ (f.cut i).ha))
  obtain ⟨y, q, _, hu'', hv'', ht⟩ := drop_first p.reverse hp.reverse
    (u := u) (v := v) (by simpa) (by simpa)
    (fun h => hu.2.2 (h.symm ▸ (f.cut i).hb)) (fun h => hv.2.2 (h.symm ▸ (f.cut i).hb))
  obtain ⟨w, hw⟩ := within q hu'' hv''
  refine ⟨w, fun z hz => ?_⟩
  obtain ⟨hz', hb⟩ := ht _ (hw _ hz)
  rw [Walk.support_reverse, List.mem_reverse] at hz'
  obtain ⟨hm, ha⟩ := hs _ hz'
  have h := (f.cut i).sub z hm
  exact ⟨hm, fun h' => ha (h.2.1 h'), fun h' => hb (h.2.2 h')⟩

/-- A purely spatial intersection requirement on the transverse bar
and its assigned exterior walk. It mentions no spins or observations. -/
structure Feed.Lands (a : Feed T) (e : Exterior D I) (j : Fin 5) : Prop where
  edges : T.G ≤ D.graph
  live : ∀ z ∈ a.f.live, z ∈ D.vertices
  strip : ∀ z ∈ a.strip, z ∈ D.vertices
  meet : ∀ l, e.geometry l → IsVertexWalk D.graph (l j) →
    (∀ z ∈ l j, z ∈ e.lane j) → ∀ t, a.transverse t → IsVertexWalk T.G t →
    (∀ z ∈ t, z ∈ a.strip) → ∃ z ∈ l j, z ∈ t

variable {a : Feed T} {j : Fin 5}

def Feed.zone (a : Feed T) (e : Exterior D I) (j : Fin 5) (i : a.Index) : Set T.V :=
  ↑(a.queried i) ∪ e.lane j

theorem Feed.Lands.attach (h : a.Lands e j) (he : ω ∈ e.event) (i : a.Index)
    {u : T.V} (hx : a.extra ω (word5Poly j) u) :
    Reaches D ω (word5Poly j) (a.zone e j i) (I j) u := by
  obtain ⟨l, hg, hl, _⟩ := he
  obtain ⟨t, ht, hw, hu, hc⟩ := hx
  obtain ⟨hn, _, hy, hs, hcol⟩ := hl j
  obtain ⟨z, hz, hz'⟩ := h.meet l hg hs (fun x hx => (hcol x hx).2.1)
    t ht hw (fun x hx => (hc x hx).1)
  obtain ⟨p, hp⟩ := walk_of_isVertexWalk t (List.ne_nil_of_mem hu) hw
  obtain ⟨q, hq⟩ := walk_of_isVertexWalk (l j) hn hs
  obtain ⟨w, hsub⟩ := within p (u := u) (v := z) (by rwa [hp]) (by rwa [hp])
  have hm : z ∈ q.support := by rwa [hq]
  refine ⟨_, hy, (w.mapLe h.edges).append (q.dropUntil z hm), fun x hx => ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_mapLe_eq_support] at hx
  rcases hx with hx | hx
  · have hxt := hsub x hx
    rw [hp] at hxt
    exact ⟨h.strip _ (hc x hxt).1, .inl (Finset.mem_union_right _ (hc x hxt).1),
      (hc x hxt).2⟩
  · have hxl := q.support_dropUntil_subset_support hm hx
    rw [hq] at hxl
    exact hcol x hxl |>.imp_right fun hv => ⟨.inr hv.1, hv.2⟩

theorem Feed.Lands.exit (h : a.Lands e j) (he : ω ∈ e.event) {i : a.Index}
    (hi : ω ∈ a.stopped (word5Poly j) i) :
    ∀ z ∈ a.f.body i, Reaches D ω (word5Poly j) (a.zone e j i) (I j) z := by
  intro z hz
  obtain ⟨hc, u, hx, v, hv, w, hw⟩ := hi
  obtain ⟨y, hy, p, hp⟩ := h.attach he i hx
  obtain ⟨q, hq⟩ := a.f.connected hz hv
  have sub : a.f.M.P.disk.graph ≤ D.graph := a.f.M.P.disk.primal.trans h.edges
  refine ⟨y, hy, ((q.append w.reverse).mapLe sub).append p, fun x hmem => ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_mapLe_eq_support, Walk.mem_support_append_iff,
    Walk.support_reverse, List.mem_reverse] at hmem
  rcases hmem with (hmem | hmem) | hmem
  · obtain ⟨hd, hcol⟩ := a.f.body_color hc x (hq x hmem)
    have out : x ∈ a.f.outer i := Finset.mem_filter.mpr ⟨hd, .inl (hq x hmem)⟩
    exact ⟨h.live _ hd, .inl (Finset.mem_union_left _ out), hcol⟩
  · obtain ⟨_, hd, hcol⟩ := hw x hmem
    exact ⟨h.live _ (Finset.mem_filter.mp hd).1, .inl (Finset.mem_union_left _ hd), hcol⟩
  · exact hp x hmem

/-! ### Assembly with the three stopped barriers -/

/-- A sufficient way to handle the gap between the east and north targets.
A black guard from a site of the east window ends on the north edge. Its
last site is the common corner. Keep the north arc on the real north side. -/
def Window.guard (W : Window D I) (hcut : ∀ z ∈ W.P.arc 0 (W.m-1), ω z = true)
    (hguard : ∀ z ∈ W.P.arc W.a W.corner, ω z = true)
    (east : W.P.B W.a ∈ I 1) (north : W.P.arc W.corner W.z ⊆ I 2) : Roof D I ω := by
  have hm := W.ma
  have hl := W.last
  have ha := W.ac
  have hc := W.cz
  have hh := W.hhi
  have free (k) (hk : W.a ≤ k) (hk' : k ≤ W.z) : W.P.B k ∈ above W.P W.m := by
    refine ⟨W.P.inside _, ?_⟩
    rintro ⟨l, ⟨_, h⟩, he⟩
    have := W.P.boundary.inj l (by omega) k (by omega) he
    omega
  refine ⟨W, hcut, arc_bridge W.P (hc.trans_lt hl) W.edges W.inside ?_ hguard
    ⟨_, ⟨W.a, ⟨le_rfl, ha⟩, rfl⟩, east⟩, ?_⟩
  · rintro _ ⟨k, ⟨hk, hk'⟩, rfl⟩
    exact free k hk (hk'.trans hc)
  · intro z hz h
    refine Reaches.here ?_ ?_ h (north hz)
    · obtain ⟨k, _, rfl⟩ := hz
      exact W.inside _ (W.P.inside _)
    · obtain ⟨k, ⟨hk, hk'⟩, rfl⟩ := hz
      exact free k (ha.trans hk) hk'

/-- A simple spanning path made by splicing both stopped arms onto the
horizontal crossing. Even after loop erasure, all sites outside the side
regions lie on the previously selected frontier. -/
theorem extend_span (M : Basin T) (i : M.Index) (hi : ω ∈ (M.record i).event)
    (hedge : M.P.disk.graph ≤ D.graph) (hin : ∀ z ∈ M.P.disk.vertices, z ∈ D.vertices)
    {L R : Set T.V} (west : Reaches D ω true L (I 3) (M.P.B M.h))
    (east : Reaches D ω true R (I 0) (M.P.B 0)) :
    ∃ s : Span D ω true (I 3) (I 0), ∀ z ∈ s.trace, z ∉ L ∪ R → z ∈ (M.path i).support := by
  obtain ⟨x, hx, p, hp⟩ := west
  obtain ⟨y, hy, q, hq⟩ := east
  let w := (p.reverse.append ((M.path i).reverse.mapLe hedge)).append q
  have hw (z) (hz : z ∈ w.support) :
      z ∈ D.vertices ∧ ω z = true ∧ (z ∉ L ∪ R → z ∈ (M.path i).support) := by
    simp only [w, Walk.mem_support_append_iff, Walk.support_mapLe_eq_support,
      Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with (hz | hz) | hz
    · exact ⟨(hp z hz).1, (hp z hz).2.2, fun h => (h (.inl (hp z hz).2.1)).elim⟩
    · have h := M.path_spec hi z hz
      exact ⟨hin z h.1, h.2.1, fun _ => hz⟩
    · exact ⟨(hq z hz).1, (hq z hz).2.2, fun h => (h (.inr (hq z hz).2.1)).elim⟩
  have sub := w.support_bypass_subset_support
  exact ⟨⟨x, y, hx, hy, w.bypass, w.bypass_isPath,
    fun z hz => ⟨(hw z (sub hz)).1, (hw z (sub hz)).2.1⟩⟩,
    fun z hz => (hw z (sub hz)).2.2⟩

/-- Geometry above a spanning path. The black boxes may
also force the guard across the gap at the northeast corner. No black
color hypothesis on the horizontal arc is required. -/
structure Landing (e : Exterior D I) (H : Trace T) (b : Budget) (r : ℝ)
    (M : Basin T) (i : M.Index) (outside : Set T.V) where
  black : Move e (H.add (M.record i)) b r true
  white : Move e (H.add (M.record i)) b r false
  apart : Disjoint black.fresh white.fresh
  patch : ∀ ω ∈ e.atTrace (H.add (M.record i)), ∀ s : Span D ω true (I 3) (I 0),
    (∀ z ∈ s.trace, z ∉ outside → z ∈ (M.path i).support) →
    ∀ ξ ∈ rectangles T true black.boxes, (∀ z ∈ black.fresh, ξ z = ω z) →
    ∃ W : Window D I,
      W.P.arc 0 (W.m-1) ⊆ s.trace ∧
      (∀ z ∈ W.P.arc W.lo W.hi, z ∉ outside) ∧
      (∀ z ∈ W.P.arc W.a W.corner, ω z = true) ∧
      W.P.B W.a ∈ I 1 ∧ W.P.arc W.corner W.z ⊆ I 2 ∧
      Arrival W.P W.m W.lo W.hi (W.P.arc W.a W.corner) true black.fresh ω ξ ∧
      ∀ σ ∈ rectangles T false white.boxes, (∀ z ∈ white.fresh, σ z = ω z) →
        Arrival W.P W.m W.lo W.hi (W.P.arc W.corner W.z) false white.fresh ω σ

/-- Index 0 of the pair of side tests is west, index 1 east. -/
def flanks (s : Barriers e H b r true 2) (i : s.Index) : Set T.V :=
  (s.feed 0).zone e 3 (i 0) ∪ (s.feed 1).zone e 0 (i 1)

/-- Pasting the three observed boundaries into a middle disk. All
incidences are uncolored. In particular, the input does not need to
postulate a white bottom extension or black rail colors. -/
structure Placement (X : Set ℂ)
    (bot : Barriers e (Trace.start T) b r false 1) (i : bot.Index)
    (s : Barriers e (bot.history i) b r true 2) (j : s.Index) where
  M : Basin T
  rails : Rails M
  edges : M.P.disk.graph ≤ D.graph
  inside : ∀ z ∈ M.P.disk.vertices, z ∈ D.vertices
  location : ∀ z ∈ M.P.disk.vertices, T.pos z ∈ X
  bottom : M.bottom ⊆ (bot.feed 0).f.body (i 0)
  left : M.P.arc rails.left M.h ⊆ (s.feed 0).f.body (j 0)
  right : M.P.arc 0 rails.right ⊆ (s.feed 1).f.body (j 1)
  test : Trial T b r
  fresh : Disjoint (e.sites ∪ (s.history j).seen) test.fresh
  trim : ∀ ξ ∈ rectangles T true test.boxes, rails.Trim test.fresh ξ
  landing : ∀ k, (e.atTrace ((s.history j).add (M.record k))).Nonempty →
    Nonempty (Landing e (s.history j) b r M k (flanks s j))

namespace Placement

variable {bot : Barriers e (Trace.start T) b r false 1} {i : bot.Index}
  {s : Barriers e (bot.history i) b r true 2} {j : s.Index}
  (g : Placement X bot i s j)

theorem barriers (h : (bot.feed 0).Lands e 4) (ho : ω ∈ e.atTrace (s.history j)) :
    g.M.White ω ∧ g.rails.Black ω ∧
      ∃ z ∈ g.M.bottom, Reaches D ω false Set.univ (I 4) z := by
  have hbot : ω ∈ (bot.history i).event := ho.2.1
  have hs : ω ∈ (s.history j).event := ho.2
  refine ⟨fun k hk hk' =>
      bot.color hbot 0 _ (g.bottom ⟨k, ⟨hk, by omega⟩, rfl⟩),
    ⟨fun k hk => s.color hs 1 _ (g.right ⟨k, ⟨Nat.zero_le _, hk⟩, rfl⟩),
      fun k hk hk' => s.color hs 0 _ (g.left ⟨k, ⟨hk, hk'⟩, rfl⟩)⟩, ?_⟩
  have := g.M.room
  have hm : g.M.P.B (g.M.h+1) ∈ g.M.bottom := ⟨_, ⟨le_rfl, by omega⟩, rfl⟩
  obtain ⟨z, hz, w, hw⟩ := h.exit ho.1 (bot.stopped hbot 0) _ (g.bottom hm)
  exact ⟨_, hm, z, hz, w, fun x hx => ⟨(hw x hx).1, trivial, (hw x hx).2.2⟩⟩

def upper (west : (s.feed 0).Lands e 3) (east : (s.feed 1).Lands e 0)
    (k : g.M.Index) (a : Landing e (s.history j) b r g.M k (flanks s j)) :
    Upper e (s.history j) b r g.M k where
  black := a.black
  white := a.white
  apart := a.apart
  roof ω h ξ hξ he := by
    have hs : ω ∈ (s.history j).event := h.2.1
    have hl := west.exit h.1 (s.stopped hs 0) _ (g.left ⟨_, ⟨g.rails.hl, le_rfl⟩, rfl⟩)
    have hr := east.exit h.1 (s.stopped hs 1) _
      (g.right ⟨0, ⟨le_rfl, Nat.zero_le _⟩, rfl⟩)
    obtain ⟨path, hp⟩ := extend_span (I := I) g.M k h.2.2 g.edges g.inside hl hr
    obtain ⟨W, hW, hmid, hg, hE, hN, hb, hw⟩ := a.patch ω h path hp ξ hξ he
    have hc (z) (hz : z ∈ W.P.arc 0 (W.m-1)) := (path.good z (hW hz)).2
    refine ⟨W.guard hc hg hE hN, ?_, hb, hw⟩
    intro z hz
    apply hp z _ (hmid _ hz)
    apply hW
    change z ∈ W.P.arc W.lo W.hi at hz
    obtain ⟨l, ⟨_, h'⟩, rfl⟩ := hz
    exact ⟨l, ⟨Nat.zero_le _, h'.trans W.hhi.le⟩, rfl⟩

def horizontal (south : (bot.feed 0).Lands e 4)
    (west : (s.feed 0).Lands e 3) (east : (s.feed 1).Lands e 0) :
    Horizontal e (s.history j) X b r where
  M := g.M
  rails := g.rails
  edges := g.edges
  inside := g.inside
  location := g.location
  barriers _ := g.barriers south
  test := g.test
  fresh := g.fresh
  trim := g.trim
  upper k hk := (g.landing k hk).map (g.upper west east k)

end Placement

/-- A more concrete sufficient input for Construction. The first three
barriers are implemented by actual stopped explorations with fixed
boundary orientations. All stopping, path choice and transfer proofs
are supplied by this module. -/
structure Geometry (e : Exterior D I) (X : Set ℂ) (b : Budget) (r : ℝ) where
  bottom : Barriers e (Trace.start T) b r false 1
  south : (bottom.feed 0).Lands e 4
  sides : ∀ i, (e.atTrace (bottom.history i)).Nonempty →
    ∃ s : Barriers e (bottom.history i) b r true 2,
      (s.feed 0).Lands e 3 ∧ (s.feed 1).Lands e 0 ∧
      ∀ j, (e.atTrace (s.history j)).Nonempty → Nonempty (Placement X bottom i s j)

def Geometry.construction (g : Geometry e X b r) : Construction e X b r where
  bottom := g.bottom.reveal
  sides i hi := by
    obtain ⟨s, hl, hr, hs⟩ := g.sides i hi
    exact ⟨s.reveal, fun j hj => (hs j hj).map fun p => p.horizontal g.south hl hr⟩

end
end PercolationRSW.SwitchProbability

namespace PercolationRSW.FiveQuad

open SwitchProbability PeriodicTriangulation

/-- Fully spatial alternative to FreshConstruction. The geometry consists
of patches, incidence, support separation and deterministic box-to-walk
trimming, with one uniform aspect, size and count budget. -/
def SwitchGeometry {T : PeriodicTriangulation} (e : ExteriorFamily T) : Prop :=
  ∃ (b : Budget) (s : ℝ), ∀ {r R : ℝ}, s ≤ r → 40*r ≤ R →
    ∀ x : ℂ, openDisk x (4*r) ⊆ openDisk 0 (R/2) →
      Nonempty (Geometry (e r R x) (openDisk x (4*r)) b r)

theorem SwitchGeometry.fresh {T : PeriodicTriangulation} {e : ExteriorFamily T}
    (h : SwitchGeometry e) : FreshConstruction e := by
  obtain ⟨b, s, h⟩ := h
  exact ⟨b, s, fun hr hR x hx => (h hr hR x hx).map Geometry.construction⟩

theorem mass_of_geometry {T : PeriodicTriangulation} {e : ExteriorFamily T}
    (hBR : BollobasRiordanLR T) (land : ExteriorComparison e)
    (geom : SwitchGeometry e) : Mass T :=
  mass_of_switching hBR land geom.fresh

/-! ## Reducing the initial exterior comparison to two local losses

Take separated arms at a nearby maximizing center and keep the actual
walks. Cover their landing positions by a finite family of possible routes.
Conflicts near the two boundaries can be charged by their unconditional
local probabilities, using disjointness from shortened annular blocks.
The constants for the macroscopic arcs are fixed before choosing this
finite refinement. No lower estimate for the separation rate as the
mesh tends to zero is needed.
-/

open MeasureTheory FiveArmSwitch
open Annular (Event)

noncomputable section

variable {T : PeriodicTriangulation} {D : Region T} {I : Fin 5 → Set T.V}
  {e : Exterior D I} {r R q ε s K : ℝ} {x y : ℂ} {b : Budget} {n : ℕ}

local notation "P" => Measure.real (PeriodicTriangulation.critMeasure T)

local instance : IsProbabilityMeasure T.critMeasure := by
  unfold critMeasure percMeasure
  infer_instance

/-- One choice of five inner and five outer ports. The intermediate
routes only have to avoid the corridors of the wrong color. -/
structure Route (e : Exterior D I) (b : Budget) (r : ℝ) where
  ports : Fin 5 → Set T.V
  core : Exterior D ports
  black : Trial T b r
  white : Trial T b r
  apart : Disjoint black.fresh white.fresh
  black_ok : core.Compatible true black.fresh
  white_ok : core.Compatible false white.fresh
  paste : ∀ ω ∈ core.event, ∀ ξ ∈ rectangles T true black.boxes,
    (∀ z ∈ black.fresh, ξ z = ω z) → ∀ σ ∈ rectangles T false white.boxes,
    (∀ z ∈ white.fresh, σ z = ω z) → ω ∈ e.event

theorem Route.gain (g : Route e b r) (prices : Prices T halfParam b r q) (hq : 0 ≤ q) :
    P g.core.event * (q*q) ≤ P e.event := by
  refine (g.black.two g.white prices hq g.core.dep
    (g.core.local_of_compatible g.black_ok) (g.core.local_of_compatible g.white_ok)
    g.apart).trans (measureReal_mono (μ := T.critMeasure) ?_)
  rintro ω ⟨⟨h, ξ, hξ, he⟩, σ, hσ, hf⟩
  exact g.paste ω h ξ hξ he σ hσ hf

/-- At the fixed center x, the two losses are supported inside 10r
and outside R/5 respectively. Their probabilities are marginal ones.
The two losses need not be independent of each other or of the arms. -/
structure Collars (e : Exterior D I) (b : Budget) (n : ℕ) (x : ℂ) (r R ε : ℝ)
    (J O : Fin 5 → AngleArc) where
  routes : Fin n → Route e b r
  inner : Trace T
  outer : Trace T
  near : ∀ z ∈ inner.seen, ‖T.pos z - x‖ ≤ 10*r
  far : ∀ z ∈ outer.seen, R/5 ≤ ‖T.pos z - x‖
  small_in : T.critMeasure.real inner.event ≤ ε
  small_out : T.critMeasure.real outer.event ≤ ε
  cover : ArmRecoding.landingWalks T word5Poly J O x (5*r) (R/3) (T.dMax + T.dLambda) ⊆
    (⋃ k, (routes k).core.event) ∪ (inner.event ∪ outer.event)

private theorem loss {A : Event T} {U : Finset T.V} {B : Event T}
    (hsub : A ⊆ B) (hdep : DependsOnFinset B U) (H : Trace T) (hdis : Disjoint U H.seen)
    (hprice : P B ≤ K * P A) (hsmall : P H.event ≤ ε) :
    P (A ∩ H.event) ≤ K * P A * ε := by
  refine (measureReal_mono (Set.inter_subset_inter hsub (Set.Subset.refl _))).trans ?_
  have he : P (B ∩ H.event) = P B * P H.event :=
    percMeasure_inter_eq_mul_of_disjoint T halfParam hdis hdep H.dep
  rw [he]
  exact mul_le_mul hprice hsmall measureReal_nonneg (measureReal_nonneg.trans hprice)

namespace Collars

variable {J O : Fin 5 → AngleArc} (g : Collars e b n x r R ε J O)

/-- Removing a bad inner collar costs at most K times its unconditional
probability relative to the original ordered five arms. -/
theorem inner_loss (hJ : Annular.Join halfParam y (armEvent T word5Poly y) s K)
    (hs : 4*T.dMax ≤ s) (hr : s ≤ 5*r) (hR : 40*r ≤ R)
    (hd : T.dMax + T.dLambda ≤ r) (hy : ‖y-x‖ ≤ T.dLambda) :
    P (armEvent T word5Poly y (5*r) (R/3) ∩ g.inner.event) ≤
      K * P (armEvent T word5Poly y (5*r) (R/3)) * ε := by
  refine loss (Annular.subset_block (by linarith [T.dMax_pos]) le_rfl)
    Annular.dep_block g.inner ?_ (hJ.shorten_inner hs hr (by linarith [T.dMax_pos]))
    g.small_in
  refine Finset.disjoint_left.mpr fun v hv hv' => ?_
  have ht := norm_add_le (T.pos v - x) (x - y)
  rw [sub_add_sub_cancel, norm_sub_rev x y] at ht
  linarith [(Annular.mem_collar hv).1, g.near v hv', T.dMax_pos]

theorem outer_loss (hJ : Annular.Join halfParam y (armEvent T word5Poly y) s K)
    (hs : 4*T.dMax ≤ s) (hr : s ≤ 5*r) (hR : 40*r ≤ R)
    (hd : T.dMax + T.dLambda ≤ r) (hy : ‖y-x‖ ≤ T.dLambda) :
    P (armEvent T word5Poly y (5*r) (R/3) ∩ g.outer.event) ≤
      K * P (armEvent T word5Poly y (5*r) (R/3)) * ε := by
  refine loss (Annular.subset_block le_rfl (by linarith [T.dMax_pos]))
    Annular.dep_block g.outer ?_ (hJ.shorten_outer hs hr (by linarith [T.dMax_pos]))
    g.small_out
  refine Finset.disjoint_left.mpr fun v hv hv' => ?_
  have ht := norm_add_le (T.pos v - y) (y - x)
  rw [sub_add_sub_cancel] at ht
  linarith [(Annular.mem_collar hv).2, g.far v hv', T.dMax_pos]

theorem routes_bound (prices : Prices T halfParam b r q) (hq : 0 < q) :
    P (⋃ k, (g.routes k).core.event) ≤ n * (P e.event / (q*q)) := by
  have h (i) : P (g.routes i).core.event ≤ P e.event / (q*q) :=
    (le_div_iff₀ (by positivity : 0 < q*q)).mpr ((g.routes i).gain prices hq.le)
  have hu := measureReal_biUnion_finset_le (μ := T.critMeasure)
    Finset.univ (fun i => (g.routes i).core.event)
  simpa using hu.trans (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)

end Collars

/-- A sufficient refinement of *macroscopic* separated landing windows.
Each smaller mesh can have its own aspect and box budget. -/
def CollarData (e : ExteriorFamily T) : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1/20 ∧
    ∀ ε : ℝ, 0 < ε → ∃ (b : Budget) (n : ℕ) (s : ℝ), 0 < n ∧
      ∀ {r R : ℝ}, s ≤ r → 40*r ≤ R → ∀ x : ℂ,
        openDisk x (4*r) ⊆ openDisk 0 (R/2) →
        ∃ J O : Fin 5 → AngleArc, IsSeparatedArcs (2*η) J ∧ IsSeparatedArcs (2*η) O ∧
          Nonempty (Collars (e r R x) b n x r R ε J O)

private theorem collar_cost {E a c : ℝ} (hn : 0 < n) (hq : 0 < q) (ha : 0 ≤ a)
    (hε : 4*K*ε ≤ c)
    (h : c * a ≤ n * (E / (q*q)) + (K * a * ε + K * a * ε)) :
    (q*q * (c/2) / n) * a ≤ E := by
  have h' : c/2 * a ≤ n * (E / (q*q)) := by
    linarith only [h, mul_le_mul_of_nonneg_right hε ha]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < n)]
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < q*q)] at h'
  linarith only [h']

namespace Collars

variable {J O : Fin 5 → AngleArc} (g : Collars e b n x r R ε J O)
  {η c : ℝ}

include g in
theorem compare (hJ : Annular.Join halfParam y (armEvent T word5Poly y) s K)
    (hs : 4*T.dMax ≤ s) (hr : s ≤ 5*r) (hR : 40*r ≤ R)
    (hd : T.dMax + T.dLambda ≤ r) (hy : ‖y-x‖ ≤ T.dLambda)
    (hη : η ≤ 1) (hwidth : T.dLambda ≤ η * (5*r - (T.dMax + T.dLambda)) / 8)
    (hj : IsSeparatedArcs (2*η) J) (ho : IsSeparatedArcs (2*η) O)
    (hsep : ∀ A B : Fin 5 → AngleArc, IsSeparatedArcs η A → IsSeparatedArcs η B →
      c * P (armEvent T word5Poly y (5*r) (R/3)) ≤
        P (armEventSeparated T word5Poly A B y (5*r) (R/3)))
    (prices : Prices T halfParam b r q) (hq : 0 < q) (hn : 0 < n) (hε : 4*K*ε ≤ c) :
    (q*q * (c/2) / n) * P (armEvent T word5Poly y (5*r) (R/3)) ≤ P e.event := by
  obtain ⟨A, ha, hin⟩ := ArmRecoding.exists_inside hj
  obtain ⟨B, hb, hout⟩ := ArmRecoding.exists_inside ho
  let F := armEvent T word5Poly y (5*r) (R/3)
  let E := armEventSeparated T word5Poly A B y (5*r) (R/3)
  have hw : E ⊆ ArmRecoding.landingWalks T word5Poly J O x (5*r) (R/3)
      (T.dMax + T.dLambda) :=
    ArmRecoding.separated_subset_landingWalks hy
      (by linarith [T.dMax_pos]) (by linarith [T.dMax_pos]) hwidth ha.1 hη hin hout
  have hs' : E ⊆ (⋃ i, (g.routes i).core.event) ∪
      ((F ∩ g.inner.event) ∪ (F ∩ g.outer.event)) := by
    intro ω hω
    have hf : ω ∈ F := RadialArm.separated_subset_bulk hb hω
    rcases g.cover (hw hω) with h | h | h
    · exact .inl h
    · exact .inr (.inl ⟨hf, h⟩)
    · exact .inr (.inr ⟨hf, h⟩)
  refine collar_cost hn hq measureReal_nonneg hε ?_
  exact ((hsep A B ha hb).trans (measureReal_mono hs')).trans
    ((measureReal_union_le _ _).trans (add_le_add (g.routes_bound prices hq)
      ((measureReal_union_le _ _).trans
        (add_le_add (g.inner_loss hJ hs hr hR hd hy) (g.outer_loss hJ hs hr hR hd hy)))))

end Collars

/-- Recover the initial exterior mass using long-arm separation and
the two small marginal losses. The proof never changes the angular
order at a cut. The shifted landing walks are the original witnesses. -/
theorem exterior_of_collars {e : ExteriorFamily T} (hBR : BollobasRiordanLR T)
    (hLong : Annular.LongArmData T) (data : CollarData e) : ExteriorComparison e := by
  obtain ⟨η, hη, hη', data⟩ := data
  have hsmall : η < 1 / (4 * ((5 : ℕ) : ℝ)) := by norm_num; linarith
  obtain ⟨c, _, t, _, hc, _, _, _, hsep, _⟩ :=
    hLong.critical hBR (j := 5) (by decide) word5Poly η η hη hsmall hη hsmall
  obtain ⟨s, K, hs, hK, hj⟩ := five_join hLong hBR
  have hK' := zero_lt_one.trans_le hK
  let ε := c / (4*K)
  have hε : 4*K*ε ≤ c := by unfold ε; rw [mul_div_cancel₀ _ (by positivity : 4*K ≠ 0)]
  obtain ⟨b, n, t₀, hn, hdata⟩ := data ε (by unfold ε; positivity)
  obtain ⟨u, f, _, hf, hrs⟩ := critical_uniform_rsw_of_br T hBR
  let q := f b.aspect ^ b.count
  have hq : 0 < q := pow_pos (hf _ b.aspect_pos).1 _
  refine ⟨(q*q*(c/2)/n) / K,
    max (max s t) (max (max t₀ (u / b.scale)) (max (T.dMax + T.dLambda) (8*T.dLambda/η))),
    by positivity, ?_⟩
  intro r R hr hR x hx
  simp only [max_le_iff] at hr
  obtain ⟨⟨hr, ht⟩, ⟨ht₀, hu⟩, hd, hwidth⟩ := hr
  have hp := T.dMax_pos
  have hbase : s ≤ 5*r := by linarith
  have hscale : 2 * (5*r) ≤ R/3 := by linarith
  have prices : Prices T halfParam b r q :=
    prices_of_rsw hrs (by rw [mul_comm]; exact (div_le_iff₀ b.scale_pos).mp hu)
  obtain ⟨y, hy, hmax⟩ := ArmRecoding.exists_maximizer T halfParam word5Poly x
    (show r < R by linarith)
  have hcompare : alphaArm T halfParam word5Poly r R ≤
      K * P (armEvent T word5Poly y (5*r) (R/3)) := by
    rw [hmax]
    refine le_trans ?_ ((hj y).compare hs hbase hscale)
    exact measureReal_mono (μ := T.critMeasure) (Annular.subset_block (by linarith) (by linarith))
  obtain ⟨J, O, hJ, hO, ⟨g⟩⟩ := hdata ht₀ hR x hx
  have hw : T.dLambda ≤ η * (5*r - (T.dMax + T.dLambda)) / 8 := by
    have h₁ := (div_le_iff₀ hη).mp hwidth
    have h₂ := mul_le_mul_of_nonneg_left (show r ≤ 5*r - (T.dMax + T.dLambda) by linarith) hη.le
    linarith
  refine le_trans ?_ (g.compare (hj y) hs hbase hR hd hy (by linarith) hw hJ hO
    (hsep y _ _ · · (by linarith) hscale) prices hq hn hε)
  let rate := q*q*(c/2)/n
  rw [div_mul_eq_mul_div, div_le_iff₀ hK', mul_assoc rate, mul_comm _ K]
  exact mul_le_mul_of_nonneg_left hcompare (show 0 ≤ rate by unfold rate; positivity)

theorem mass_of_collars {e : ExteriorFamily T} (hBR : BollobasRiordanLR T)
    (hLong : Annular.LongArmData T) (data : CollarData e) (geom : SwitchGeometry e) : Mass T :=
  mass_of_geometry hBR (exterior_of_collars hBR hLong data) geom

end
end PercolationRSW.FiveQuad
