-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SweepPassLanding
public import PercolationRSW.HalfPlanePacking

@[expose] public section

/-!
# The outward half-square pass

Use one set of sweep parameters at all the trial radii, even for different
catalogues of different lengths. The good events are the actual sweep
trials. The free events are the unconditioned path witnesses of
`SweepPassLanding`, with no trace of earlier failures in their definition.
-/

namespace PercolationRSW.SweepPass

open MeasureTheory GuardAnnuli
open ArmSeparation (Side count outerRadius trial_range Localized Costs Pass failed first
  Corridors sectionOn)
open HalfPlanePacking (Box corridor cost corridor_depends corridor_upper corridor_lower corridor_rsw)
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {p : unitInterval} {j i d : ℕ}
  {r R s L δ η M : ℝ} {profile : ℝ → ℝ}
  {starts : Set (Fin j → T.V)} {word : Fin j → Bool} {A D : Event T}

local instance : IsProbabilityMeasure (T.percMeasure p) := by
  unfold PeriodicTriangulation.percMeasure
  infer_instance

local notation "𝓟" => Measure.real (PeriodicTriangulation.percMeasure T p)

/-- The sweep parameters are chosen before the base radius, span, product
parameter and catalogue. -/
structure Tuning (T : PeriodicTriangulation) (profile : ℝ → ℝ) (δ : ℝ) where
  m : ℕ
  l : ℕ
  η : ℝ
  nonempty : 0 < m
  pos : 0 < η
  small : η < (2 : ℝ)^(-(48 : ℤ))
  law : ∀ {p : unitInterval} {s L N : ℝ}, HasUniformEuclideanRSW T p s L profile →
    ReimerInequality T p → max 1 (20*s) ≤ η*(2*N) → 2*N ≤ L →
    ∀ C : Test T N, Scales s L η (2*N) l ∧ Local (2*N) (C.good m η) ∧
      (T.percMeasure p).real (C.good m η)ᶜ ≤ δ

theorem uniform (T : PeriodicTriangulation) (hδ : 0 < δ)
    (hf : ∀ a, 0 < a → 0 < profile a ∧ profile a ≤ 1/2) :
    Nonempty (Tuning T profile δ) := by
  obtain ⟨m,l,η,hm,hη,hu,h⟩ := ArmSweep.uniform_trial T hδ hf
  refine ⟨⟨m,l,η,hm,hη,hu,?_⟩⟩
  intro p s L N hR hRe hn hN C
  obtain ⟨sc,hs⟩ := h hR hRe hn hN C.shift
  exact ⟨sc,hs C.fit⟩

/-- Only the count d active annuli require catalogues. -/
structure Schedule (T : PeriodicTriangulation) (r : ℝ) (d : ℕ) where
  test : ∀ i, i < count d → Test T (outerRadius r d i)

variable {P : Tuning T profile δ} {S : Schedule T r d}

/-- A single lower threshold and a single upper cutoff for the entire schedule. -/
structure Range (P : Tuning T profile δ) (p : unitInterval) (s L r : ℝ) (d : ℕ) : Prop where
  rsw : HasUniformEuclideanRSW T p s L profile
  reimer : ReimerInequality T p
  large : max 1 (20*s) ≤ P.η*(4*r)
  cutoff : 2^d * r ≤ L

theorem Range.pos (h : Range P p s L r d) : 0 < r := by
  have hm : 0 < P.η*(4*r) := zero_lt_one.trans_le ((le_max_left _ _).trans h.large)
  linarith [pos_of_mul_pos_right hm P.pos.le]

def good (P : Tuning T profile δ) (S : Schedule T r d) (i : ℕ) : Event T :=
  if hi : i < count d then (S.test i hi).good P.m P.η else ∅

/-- The actual landing scale at trial number i. -/
def radius (r : ℝ) (d i : ℕ) := 2 * outerRadius r d i

theorem radius_eq (hi : i < count d) :
    radius r d i = 2^(d - (2*i+1)) * r ∧ 2 * radius r d i = 2^(d - 2*i) * r :=
  ⟨(ArmSeparation.trial_radii r hi).1, (ArmSeparation.trial_radii r hi).2.1⟩

def land (P : Tuning T profile δ) (r : ℝ) (d : ℕ) (starts : Set (Fin j → T.V))
    (word : Fin j → Bool) (i : ℕ) : Event T :=
  free T starts word r P.η (radius r d i)

def U (T : PeriodicTriangulation) (r : ℝ) (d i : ℕ) := sites T (radius r d i)

theorem Range.at_trial (h : Range P p s L r d) (S : Schedule T r d) (hi : i < count d) :
    Scales s L P.η (radius r d i) P.l ∧ Local (radius r d i) (good P S i) ∧
      𝓟 (good P S i)ᶜ ≤ δ := by
  rw [good, dite_eq_left hi]
  obtain ⟨hl,hu,_⟩ := trial_range h.pos hi
  have hn : max 1 (20*s) ≤ P.η * (2*outerRadius r d i) :=
    h.large.trans (mul_le_mul_of_nonneg_left (by linarith) P.pos.le)
  exact P.law h.rsw h.reimer hn (by linarith [h.cutoff,h.pos]) (S.test i hi)

theorem Range.local_good (h : Range P p s L r d) (S : Schedule T r d) (i : ℕ) :
    Local (radius r d i) (good P S i) := by
  by_cases hi : i < count d
  · exact (h.at_trial S hi).2.1
  rw [good, dite_eq_right hi]
  exact ⟨∅,fun _ _ _ => Iff.rfl, by simp⟩

/-- A support selected from the proved locality of the specified trial. -/
def Range.support (h : Range P p s L r d) (S : Schedule T r d) (i : ℕ) : Finset T.V :=
  (h.local_good S i).choose

theorem Range.good_dep (h : Range P p s L r d) (S : Schedule T r d) (i : ℕ) :
    DependsOnFinset (good P S i) (h.support S i) :=
  (h.local_good S i).choose_spec.1

theorem Range.located (h : Range P p s L r d) (S : Schedule T r d) :
    Localized .outer (fun v => box (T.pos v)) r d (h.support S) (U T r d) := by
  intro i hi
  constructor
  · intro v hv
    obtain ⟨hl,hu⟩ := (h.local_good S i).choose_spec.2 v hv
    unfold radius at hl hu
    constructor <;> linarith [T.dMax_pos]
  · intro v hv
    have hb := sites_bound (T := T) (M := radius r d i) hv
    unfold radius at hb
    linarith

theorem Range.land_dep (h : Range P p s L r d) (S : Schedule T r d) (hi : i < count d) :
    DependsOnFinset (land P r d starts word i) (U T r d i) :=
  free_dep (h.at_trial S hi).1 h.rsw

theorem Range.failure (h : Range P p s L r d) (S : Schedule T r d) (hi : i < count d) :
    𝓟 (good P S i)ᶜ ≤ δ :=
  (h.at_trial S hi).2.2

private theorem measurable_dep {V : Finset T.V} (h : DependsOnFinset A V) : MeasurableSet A := by
  have heq : A = V.restrict ⁻¹' {g : V → Bool | extendFalse V g ∈ A} := by
    ext σ
    exact h σ (extendFalse V (V.restrict σ))
      (fun v hv => by simp [extendFalse, Finset.restrict, hv])
  rw [heq]
  exact (Finset.measurable_restrict V) MeasurableSet.of_discrete

theorem Range.success (h : Range P p s L r d) (S : Schedule T r d) (hi : i < count d) :
    1 - δ ≤ 𝓟 (good P S i) := by
  have hfail := h.failure S hi
  rw [measureReal_compl (measurable_dep (h.good_dep S i)), probReal_univ] at hfail
  linarith

theorem Range.trial_product (h : Range P p s L r d) (S : Schedule T r d)
    (I : Finset ℕ) (hI : I ⊆ Finset.range (count d)) :
    𝓟 (⋂ i ∈ I, good P S i) = ∏ i ∈ I, 𝓟 (good P S i) :=
  ArmSeparation.prob_trials_product p (fun i _ => h.good_dep S i)
    (fun i hi k hk => ((h.located S).disjoint h.pos i hi k hk).1) I hI

theorem Range.failed_product (h : Range P p s L r d) (S : Schedule T r d)
    {m : ℕ} (hm : m ≤ count d) :
    𝓟 (failed (good P S) m) = ∏ i ∈ Finset.range m, 𝓟 (good P S i)ᶜ :=
  ArmSeparation.prob_failed p (fun i _ => h.good_dep S i)
    (fun i hi k hk => ((h.located S).disjoint h.pos i (hi.trans_le hm) k hk).1)

theorem Range.failed_le (h : Range P p s L r d) (S : Schedule T r d)
    {m : ℕ} (hm : m ≤ count d) : 𝓟 (failed (good P S) m) ≤ δ^m :=
  ArmSeparation.prob_failed_le p (fun i _ => h.good_dep S i)
    (fun i hi k hk => ((h.located S).disjoint h.pos i (hi.trans_le hm) k hk).1)
    (fun _ hi => h.failure S (hi.trans_le hm))

theorem Range.past_land (h : Range P p s L r d) (S : Schedule T r d) (hi : i < count d) :
    𝓟 (failed (good P S) i ∩ land P r d starts word i) =
      𝓟 (failed (good P S) i) * 𝓟 (land P r d starts word i) :=
  ArmSeparation.failed_inter p (fun k _ => h.good_dep S k) (h.land_dep S hi)
    (fun k hk => ((h.located S).disjoint h.pos i hi k hk).2)

theorem Range.past_grid (h : Range P p s L r d) (S : Schedule T r d) (hi : i < count d)
    (u : Index j P.η) :
    let B := grid T starts word r P.η (radius r d i) u
    𝓟 (failed (good P S) i ∩ B) = 𝓟 (failed (good P S) i) * 𝓟 B :=
  ArmSeparation.failed_inter p (fun k _ => h.good_dep S k)
    (grid_dep (h.at_trial S hi).1 h.rsw u)
    (fun k hk => ((h.located S).disjoint h.pos i hi k hk).2)

/-- Only a geometric drawing at each active scale is needed. -/
def Drawings (S : Schedule T r d) (starts : Set (Fin j → T.V)) : Prop :=
  ∀ i, ∀ hi : i < count d, Screens (S.test i hi) starts r (2^d*r)

theorem Range.separates (h : Range P p s L r d) (g : Drawings S starts)
    (hi : i < count d) :
    source T starts word r (2^d*r) ∩ good P S i ⊆ land P r d starts word i := by
  obtain ⟨hl,hu,_⟩ := trial_range h.pos hi
  rw [good, dite_eq_left hi]
  exact separate (by linarith [h.pos]) hu (h.at_trial S hi).1 h.rsw (g i hi)

/-- The first-success estimate holds before any gluing assumption. -/
theorem Range.first_sum (h : Range P p s L r d) (g : Drawings S starts)
    (word : Fin j → Bool) :
    𝓟 (source T starts word r (2^d*r)) ≤
      (∑ i ∈ Finset.range (count d), δ^i * 𝓟 (land P r d starts word i)) + δ^count d :=
  ArmSeparation.prob_le_first_sum p (fun i _ => h.good_dep S i) (fun _ hi => h.land_dep S hi)
    (fun i hi k hk => ((h.located S).disjoint h.pos i hi k hk).1)
    (fun i hi k hk => ((h.located S).disjoint h.pos i hi k hk).2)
    (fun _ hi => h.failure S hi) (fun _ hi _ hω => h.separates g hi ⟨hω.1,hω.2.2⟩)

/-! ## Deterministic plans for the three extension operations

The input for a plan consists of actual RSW rectangles, their disjoint color
supports and the pathwise joining rule. The cost is a product of profile
values. There are no probability estimates for glued events among the inputs.
-/

/-- The supports include all sites used by endpoint edges, not just sites in
the closed rectangles. -/
structure Boxes (T : PeriodicTriangulation) (s L : ℝ) where
  rect : Bool → List Box
  support : Bool → Finset T.V
  fits : ∀ c, ∀ b ∈ rect c, b.Fits s L ∧ b.Inside T (support c)
  apart : Disjoint (support true) (support false)

namespace Boxes

variable (Q : Boxes T s L)

def event (c : Bool) : Event T := corridor T c (Q.rect c)

def price (profile : ℝ → ℝ) : ℝ :=
  cost profile (Q.rect true) * cost profile (Q.rect false)

theorem lower (hR : HasUniformEuclideanRSW T p s L profile) :
    Q.price profile ≤ 𝓟 (Q.event true) * 𝓟 (Q.event false) := by
  obtain ⟨_,hb⟩ := corridor_rsw hR true (Q.fits true)
  obtain ⟨hp,hw⟩ := corridor_rsw hR false (Q.fits false)
  exact mul_le_mul hb hw hp.le measureReal_nonneg

/-- No conditioning on the sweep history is involved in this constructor. -/
def corridors {V : Finset T.V} (dep : DependsOnFinset A V)
    (hb : ∀ ξ, IsUpperSet (sectionOn (Q.support true) ξ A))
    (hw : ∀ ξ, IsLowerSet (sectionOn (Q.support false) ξ A))
    (glue : ∀ ω ∈ A, ω ∈ Q.event true → ω ∈ Q.event false → ω ∈ D) :
    Corridors T A D where
  black := Q.event true
  white := Q.event false
  oldSites := V
  blackSites := Q.support true
  whiteSites := Q.support false
  old_dep := dep
  black_dep := corridor_depends true fun b h => (Q.fits true b h).2
  white_dep := corridor_depends false fun b h => (Q.fits false b h).2
  disjoint := Q.apart
  upper := corridor_upper T _
  lower := corridor_lower T _
  locally_upper := hb
  locally_lower := hw
  glue := fun ω h => glue ω h.1.1 h.1.2 h.2

def empty (T : PeriodicTriangulation) (s L : ℝ) : Boxes T s L where
  rect := fun _ => []
  support := fun _ => ∅
  fits := by simp
  apart := by simp

end Boxes

/-- A deterministic plan starting from a specified sequence of grid cells.
Only the extended paths need to be joined. A crossing of each enlarged box
is available via `OnGrid.crossing`. -/
structure Extension (T : PeriodicTriangulation) {j : ℕ} (starts : Set (Fin j → T.V))
    (word : Fin j → Bool) (s L r M : ℝ) {η : ℝ} (u : Index j η) (D : Event T) where
  boxes : Boxes T s L
  clear : ∀ c, Clear T word M u c (boxes.support c)
  glue : ∀ (E : Landing T starts r η M), OnGrid E u →
    ∀ ω, E.Paint word ω → ω ∈ boxes.event true → ω ∈ boxes.event false → ω ∈ D

variable {u : Index j η}

def Extension.corridors (e : Extension T starts word s L r M u D)
    (hp : 0 < M) : Corridors T (grid T starts word r η M u) D :=
  e.boxes.corridors (grid_finite u) ((e.clear true).upper hp)
    ((e.clear false).lower hp) (by
      intro ω hω
      obtain ⟨E,hE,hg⟩ := grid_iff.mp hω
      exact e.glue E hg ω hE)

theorem Extension.cost (e : Extension T starts word s L r M u D) {C : ℝ}
    (hp : 0 < M) (hR : HasUniformEuclideanRSW T p s L profile)
    (hc : 0 ≤ C) (h : 1 ≤ C * e.boxes.price profile) :
    ∃ q : Corridors T (grid T starts word r η M u) D, 1 ≤ C * (𝓟 q.black * 𝓟 q.white) :=
  ⟨e.corridors hp, h.trans (mul_le_mul_of_nonneg_left (e.boxes.lower hR) hc)⟩

/-- No geometric plan is needed for an impossible landing sequence. -/
def Extension.vacuous (sc : Scales s L η M i) (hn : ¬Admissible M u) :
    Extension T starts word s L r M u D where
  boxes := Boxes.empty T s L
  clear := by intro c v hv; exact False.elim (Finset.notMem_empty v hv)
  glue := fun _ hg => False.elim (hn (hg.admissible sc))

/-- First extension from the free grid. The same conclusion is useful at
a single prescribed grid, for its ordinary dyadic extensions. -/
theorem grid_corridors {C : ℝ} (sc : Scales s L η M i)
    (hR : HasUniformEuclideanRSW T p s L profile) (hc : 1 ≤ C)
    (plan : Admissible M u → ∃ e : Extension T starts word s L r M u D,
      1 ≤ C * e.boxes.price profile) :
    ∃ q : Corridors T (grid T starts word r η M u) D, 1 ≤ C * (𝓟 q.black * 𝓟 q.white) := by
  by_cases h : Admissible M u
  · obtain ⟨e,he⟩ := plan h
    exact e.cost sc.M_pos hR (zero_le_one.trans hc) he
  · apply (Extension.vacuous sc h).cost sc.M_pos hR (zero_le_one.trans hc)
    simpa [Extension.vacuous, Boxes.price, Boxes.empty, cost] using hc

/-- A ratio-four seed starts from no old paths. -/
structure Seed (T : PeriodicTriangulation) (s L : ℝ) (D : Event T) where
  boxes : Boxes T s L
  glue : ∀ ω, ω ∈ boxes.event true → ω ∈ boxes.event false → ω ∈ D

def Seed.corridors (e : Seed T s L D) : Corridors T Set.univ D :=
  e.boxes.corridors (V := ∅) (fun _ _ _ => Iff.rfl)
    (fun _ _ _ _ _ => Set.mem_univ _) (fun _ _ _ _ _ => Set.mem_univ _)
    (fun ω _ => e.glue ω)

theorem Seed.cost (e : Seed T s L D) {c : ℝ} (hR : HasUniformEuclideanRSW T p s L profile)
    (h : c ≤ e.boxes.price profile) :
    ∃ q : Corridors T Set.univ D, c ≤ 𝓟 q.black * 𝓟 q.white :=
  ⟨e.corridors, h.trans (e.boxes.lower hR)⟩

/-! ## The grid pass -/

/-- A fixed landing sequence at scale 2^n r. It has its own separation
parameter independent of the failure budget of the random sweep. -/
def fixed (T : PeriodicTriangulation) {j : ℕ} (starts : Set (Fin j → T.V))
    (word : Fin j → Bool) (r : ℝ) {β : ℝ} (v : Index j β) (n : ℕ) : Event T :=
  grid T starts word r β (2^n * r) v

variable {a : Costs} {β : ℝ} {v : Index j β}

/-- Geometry for a fixed ratio. In each extension the target
radius is exactly twice the old radius. For a free landing only admissible
sequences need a plan. Each numerical inequality concerns only the aspect
ratios in the proposed plan and the fixed profile. -/
structure Plans (T : PeriodicTriangulation) {j : ℕ} (starts : Set (Fin j → T.V))
    (word : Fin j → Bool) (profile : ℝ → ℝ) (a : Costs) (s L r η : ℝ)
    (d : ℕ) {β : ℝ} (v : Index j β) : Prop where
  first : 1 ≤ a.C₂
  rebox : ∀ i < count d, ∀ u : Index j η, Admissible (radius r d i) u →
    ∃ e : Extension T starts word s L r (radius r d i) u
      (grid T starts word r β (2 * radius r d i) v), 1 ≤ a.C₂ * e.boxes.price profile
  step : ∀ n, 2 ≤ n → n < d →
    ∃ e : Extension T starts word s L r (2^n * r) v
      (grid T starts word r β (2 * (2^n * r)) v), 1 ≤ a.C₀ * e.boxes.price profile
  seed : ∃ e : Seed T s L (grid T starts word r β (4*r) v), a.c ≤ e.boxes.price profile

variable {Q : Tuning T profile a.δ}

/-- Realize the abstract grid constructor on the outward factor-four
schedule. The source is the full path event, with the same allowed starts
at all subsequent levels. -/
def outward (h : Range Q p s L r d) (g : Drawings S starts)
    (plans : Plans T starts word profile a s L r Q.η d v) :
    Pass T p (Index j Q.η) a .outer (fun z => box (T.pos z)) r d
      (source T starts word r (2^d*r)) (fixed T starts word r v d) := by
  refine Pass.ofGrid p (width_pos Q.pos) (good Q S) (land Q r d starts word)
    (fixed T starts word r v) (h.support S) (U T r d)
    (fun i => witness T starts word r Q.η (radius r d i))
    (h.located S) (fun i _ => h.good_dep S i) (fun _ hi => h.land_dep S hi)
    (fun _ hi => h.success S hi) (fun _ hi => h.separates g hi)
    (fun _ hi _ hω => witnesses (h.at_trial S hi).1 hω) ?_ ?_ ?_
  · intro i hi u
    unfold fixed
    rw [← (radius_eq (r := r) hi).2]
    exact grid_corridors (h.at_trial S hi).1 h.rsw plans.first (plans.rebox i hi u)
  · intro n hn hn'
    obtain ⟨e,he⟩ := plans.step n hn hn'
    unfold fixed
    rw [show 2^(n+1) * r = 2*(2^n*r) by rw [pow_succ]; ring]
    exact e.cost (by have := h.pos; positivity) h.rsw (zero_le_one.trans a.one_le) he
  · obtain ⟨e,he⟩ := plans.seed
    unfold fixed
    rw [show (2:ℝ)^2 = 4 by norm_num]
    exact e.cost h.rsw he

/-- The schedule and grid in the resulting pass are definitionally the
actual trials and the exact witnesses used above. -/
theorem outward_events (h : Range Q p s L r d) (g : Drawings S starts)
    (plans : Plans T starts word profile a s L r Q.η d v) (i : ℕ) (hi : i < count d) :
    let e := outward h g plans
    e.good i = ArmSweep.trial T (S.test i hi).F Q.m (outerRadius r d i) (S.test i hi).ε Q.η ∧
    e.free i = free T starts word r Q.η (2 * outerRadius r d i) ∧
    ∀ u, e.landing i u = grid T starts word r Q.η (2 * outerRadius r d i) u := by
  refine ⟨?_,rfl,fun _ => rfl⟩
  change good Q S i = _
  rw [good, dite_eq_left hi]
  rfl

/-- One-pass bound with the exact number of three-face grid sequences. -/
theorem comparison (h : Range Q p s L r d) (g : Drawings S starts)
    (plans : Plans T starts word profile a s L r Q.η d v) (hd : 2 ≤ d) :
    𝓟 (source T starts word r (2^d*r)) ≤
      a.bound ((3 * ArmSeparation.gridSize (width Q.η))^j) *
        𝓟 (fixed T starts word r v d) := by
  have he := (outward h g plans).prob_le h.pos hd
  rw [show Fintype.card (Index j Q.η) =
    (3 * ArmSeparation.gridSize (width Q.η))^j from ArmSeparation.card_grid _ _ _] at he
  exact he

/-! ## Choice of constants in induction order -/

/-- The cost of the ordinary step is known before the sweep parameter.
The free-grid price and ratio-four seed may be supplied later. -/
def budget (K : ℝ) := 1 / (4*K^2)

def prices {K H c : ℝ} (hK : 1 ≤ K) (hH : 1 ≤ H) (hc : 0 < c) : Costs where
  C₀ := K
  C₂ := H
  c := c
  δ := budget K
  one_le := hK
  first_nonneg := zero_le_one.trans hH
  seed_pos := hc
  failure_nonneg := by unfold budget; positivity
  small := by
    have hp : 0 < K := zero_lt_one.trans_le hK
    unfold budget
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith [sq_pos_of_pos hp])

theorem uniform_range (T : PeriodicTriangulation) {K : ℝ} (hK : 1 ≤ K)
    (hf : ∀ ρ, 0 < ρ → 0 < profile ρ ∧ profile ρ ≤ 1/2) :
    ∃ Q : Tuning T profile (budget K), ∀ s : ℝ, ∃ r₀ : ℝ, 1 ≤ r₀ ∧
      ∀ (p : unitInterval) (L r : ℝ) (d : ℕ),
        HasUniformEuclideanRSW T p s L profile → ReimerInequality T p →
        r₀ ≤ r → 2^d * r ≤ L → Range Q p s L r d := by
  have hp := zero_lt_one.trans_le hK
  obtain ⟨Q⟩ := uniform T (by unfold budget; positivity : 0 < budget K) hf
  refine ⟨Q, fun s => ⟨max 1 (max 1 (20*s) / (4*Q.η)), le_max_left _ _, ?_⟩⟩
  intro p L r d hR hrm hr hL
  refine ⟨hR,hrm,?_,hL⟩
  have hη := Q.pos
  have h := (div_le_iff₀ (by positivity : 0 < 4*Q.η)).mp ((max_le_iff.mp hr).2)
  linarith

/-- End-to-end outward pass. The constants of the trial are uniform in the
family, starting scale, word, landing grid, span and all local plans. -/
theorem uniform_pass (T : PeriodicTriangulation) {K : ℝ} (hK : 1 ≤ K)
    (hf : ∀ ρ, 0 < ρ → 0 < profile ρ ∧ profile ρ ≤ 1/2) :
    ∃ Q : Tuning T profile (budget K), ∀ s : ℝ, ∃ r₀ : ℝ, 1 ≤ r₀ ∧
      ∀ (p : unitInterval) (L r : ℝ) (d : ℕ),
        HasUniformEuclideanRSW T p s L profile → ReimerInequality T p →
        r₀ ≤ r → 2^d * r ≤ L →
        ∀ (j : ℕ) (starts : Set (Fin j → T.V)) (word : Fin j → Bool)
          (β : ℝ) (v : Index j β) (H c : ℝ) (hH : 1 ≤ H) (hc : 0 < c)
          (S : Schedule T r d), Drawings S starts →
          Plans T starts word profile (prices hK hH hc) s L r Q.η d v →
          ∃ e : Pass T p (Index j Q.η) (prices hK hH hc) .outer
            (fun z => box (T.pos z)) r d (source T starts word r (2^d*r))
            (fixed T starts word r v d),
            e.good = good Q S ∧ e.free = land Q r d starts word ∧
            ∀ i u, e.landing i u = grid T starts word r Q.η (radius r d i) u := by
  obtain ⟨Q,hq⟩ := uniform_range T hK hf
  refine ⟨Q, ?_⟩
  intro s
  obtain ⟨r₀,h₀,hr⟩ := hq s
  refine ⟨r₀,h₀,?_⟩
  intro p L r d hR hRe hs hL j starts word β v H c hH hc S g plans
  have h := hr p L r d hR hRe hs hL
  exact ⟨outward (a := prices hK hH hc) (Q := Q) h g plans, rfl, rfl, fun _ _ => rfl⟩

end

end PercolationRSW.SweepPass
