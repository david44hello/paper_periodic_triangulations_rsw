-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.HarrisFKG
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Proposition 2.16, Step 5c — factor-four separation

Trials are numbered from zero. Trial `i` here is trial `i+1` in the paper.
Its success produces *free* landings, which may be correlated with that
trial. Only the preceding failures are factored out. The long arm event
itself needs no support or independence hypothesis.
-/

namespace PercolationRSW.ArmSeparation

open MeasureTheory ProbabilityTheory

abbrev Event (T : PeriodicTriangulation) := Set (T.V → Bool)

variable {T : PeriodicTriangulation} (p : unitInterval)

local notation "𝓟" => Measure.real (PeriodicTriangulation.percMeasure T p)

local instance : IsProbabilityMeasure (T.percMeasure p) := by
  unfold PeriodicTriangulation.percMeasure
  infer_instance

section First

variable {G B : ℕ → Event T} {S U : ℕ → Finset T.V} {m : ℕ}

/-- All trials strictly before `i` failed. -/
def failed (G : ℕ → Event T) (i : ℕ) : Event T :=
  {ω | ∀ k < i, ω ∉ G k}

/-- A genuine first success at `i`. -/
def first (G : ℕ → Event T) (i : ℕ) : Event T := failed G i ∩ G i

theorem first_or_failed (G : ℕ → Event T) (m : ℕ) (ω : T.V → Bool) :
    (∃ i < m, ω ∈ first G i) ∨ ω ∈ failed G m := by
  classical
  by_cases h : ∃ i, i < m ∧ ω ∈ G i
  · obtain ⟨hi, hG⟩ := Nat.find_spec h
    exact Or.inl ⟨Nat.find h, hi, fun k hk hω =>
      Nat.find_min h hk ⟨hk.trans hi, hω⟩, hG⟩
  · exact Or.inr fun k hk hω => h ⟨k, hk, hω⟩

theorem pairwise_disjoint_first (G : ℕ → Event T) :
    Pairwise fun i j => Disjoint (first G i) (first G j) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun ω hi hj => ?_
  rcases lt_or_gt_of_ne hij with h | h
  · exact hj.1 i h hi.2
  · exact hi.1 j h hj.2

/-- The support of the entire failure history, including the empty history. -/
theorem failed_dep (hG : ∀ i < m, DependsOnFinset (G i) (S i)) :
    DependsOnFinset (failed G m) ((Finset.range m).biUnion S) := by
  intro ω ω' heq
  exact forall₂_congr fun i hi => not_congr (hG i hi ω ω' fun v hv =>
    heq v (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hv⟩))

theorem failed_inter (hG : ∀ i < m, DependsOnFinset (G i) (S i))
    {E : Event T} {V : Finset T.V} (hE : DependsOnFinset E V)
    (hd : ∀ i < m, Disjoint (S i) V) :
    𝓟 (failed G m ∩ E) = 𝓟 (failed G m) * 𝓟 E := by
  refine percMeasure_inter_eq_mul_of_disjoint T p ?_ (failed_dep hG) hE
  rw [Finset.disjoint_biUnion_left]
  exact fun i hi => hd i (Finset.mem_range.mp hi)

/-- Mutual independence on every subfamily of the trials. -/
theorem prob_trials_product (hG : ∀ i < m, DependsOnFinset (G i) (S i))
    (hd : ∀ i < m, ∀ k < i, Disjoint (S k) (S i))
    (I : Finset ℕ) (hI : I ⊆ Finset.range m) :
    𝓟 (⋂ i ∈ I, G i) = ∏ i ∈ I, 𝓟 (G i) := by
  induction I using Finset.induction_on with
  | empty => simp [probReal_univ]
  | @insert i I hi ih =>
    have him := Finset.mem_range.mp (hI (Finset.mem_insert_self i I))
    have hI' := (Finset.subset_insert i I).trans hI
    have hdep : DependsOnFinset (⋂ k ∈ I, G k) (I.biUnion S) := by
      intro ω ω' he
      simp only [Set.mem_iInter]
      exact forall₂_congr fun k hk => hG k (Finset.mem_range.mp (hI' hk)) ω ω'
        (fun v hv => he v (Finset.mem_biUnion.mpr ⟨k, hk, hv⟩))
    have hdisj : Disjoint (S i) (I.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      intro k hk
      rcases lt_or_gt_of_ne (show i ≠ k from fun h => hi (h.symm ▸ hk)) with h | h
      · exact hd k (Finset.mem_range.mp (hI' hk)) i h
      · exact (hd i him k h).symm
    have heq : (⋂ k ∈ insert i I, G k) = G i ∩ (⋂ k ∈ I, G k) := by ext; simp
    rw [heq, Finset.prod_insert hi,
      percMeasure_inter_eq_mul_of_disjoint T p hdisj (hG i him) hdep, ih hI']

/-- The product is exact, even when the failure probabilities differ. -/
theorem prob_failed (hG : ∀ i < m, DependsOnFinset (G i) (S i))
    (hd : ∀ i < m, ∀ k < i, Disjoint (S k) (S i)) :
    𝓟 (failed G m) = ∏ i ∈ Finset.range m, 𝓟 (G i)ᶜ := by
  have he : failed G m = ⋂ i ∈ Finset.range m, (G i)ᶜ := by ext; simp [failed]
  rw [he]
  exact prob_trials_product p (G := fun i => (G i)ᶜ)
    (fun i hi ω ω' heq => not_congr (hG i hi ω ω' heq)) hd _ (Finset.Subset.refl _)

theorem prob_failed_le {δ : ℝ}
    (hG : ∀ i < m, DependsOnFinset (G i) (S i))
    (hd : ∀ i < m, ∀ k < i, Disjoint (S k) (S i))
    (hf : ∀ i < m, 𝓟 (G i)ᶜ ≤ δ) : 𝓟 (failed G m) ≤ δ ^ m := by
  rw [prob_failed p hG hd]
  calc
    _ ≤ ∏ _i ∈ Finset.range m, δ :=
      Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg)
        (fun i hi => hf i (Finset.mem_range.mp hi))
    _ = _ := by simp

/-- Step 5c. Neither `B i` nor the first success must be
independent of `G i`. The deterministic implication is only needed on the
first-success stratum. -/
theorem prob_le_first_sum {A : Event T} {δ : ℝ}
    (hG : ∀ i < m, DependsOnFinset (G i) (S i))
    (hB : ∀ i < m, DependsOnFinset (B i) (U i))
    (hd : ∀ i < m, ∀ k < i, Disjoint (S k) (S i))
    (hb : ∀ i < m, ∀ k < i, Disjoint (S k) (U i))
    (hf : ∀ i < m, 𝓟 (G i)ᶜ ≤ δ)
    (hsep : ∀ i < m, A ∩ first G i ⊆ B i) :
    𝓟 A ≤ (∑ i ∈ Finset.range m, δ ^ i * 𝓟 (B i)) + δ ^ m := by
  let E : ℕ → Event T := fun i => failed G i ∩ B i
  have cover : A ⊆ (⋃ i ∈ Finset.range m, E i) ∪ failed G m := by
    intro ω hω
    rcases first_or_failed G m ω with ⟨i, hi, h⟩ | h
    · exact Or.inl (Set.mem_iUnion₂.mpr
        ⟨i, Finset.mem_range.mpr hi, h.1, hsep i hi ⟨hω, h⟩⟩)
    · exact Or.inr h
  refine (measureReal_mono (μ := T.percMeasure p) cover).trans ((measureReal_union_le _ _).trans
    (add_le_add ?_ (prob_failed_le p hG hd hf)))
  refine (measureReal_biUnion_finset_le _ E).trans (Finset.sum_le_sum ?_)
  intro i hi
  have h := Finset.mem_range.mp hi
  have h' : ∀ k < i, DependsOnFinset (G k) (S k) := fun k hk => hG k (hk.trans h)
  unfold E
  rw [failed_inter p h' (hB i h) (hb i h)]
  exact mul_le_mul_of_nonneg_right
    (prob_failed_le p h' (fun k hk => hd k (hk.trans h)) (fun k hk => hf k (hk.trans h)))
    measureReal_nonneg

end First

/-! ## The dyadic costs -/

/-- The number of trials for a logarithmic gap `d = K - k`. -/
def count (d : ℕ) : ℕ := (d - 1) / 2

theorem count_bounds {d : ℕ} (hd : 1 ≤ d) :
    2 * count d + 1 ≤ d ∧ d ≤ 2 * count d + 2 := by
  unfold count
  omega

/-- Before the exceptional first extension the remaining span is at least
two doublings. After it, exactly `2*i` ordinary steps remain. -/
theorem trial_span {i d : ℕ} (hi : i < count d) :
    2 ≤ d - (2 * i + 1) ∧ d - (2 * i + 1) + 1 = d - 2 * i ∧
      (d - 2 * i) + 2 * i = d := by
  unfold count at hi
  omega

section Costs

variable {C δ c D : ℝ} {d : ℕ}

/-- `L n` has a prescribed landing pattern and spans `n` dyadic steps.
The only probability comparisons needed are between consecutive spans. -/
theorem iterate_extension (L : ℕ → Event T) (hC : 0 ≤ C)
    (hstep : ∀ n, 2 ≤ n → n < d → 𝓟 (L n) ≤ C * 𝓟 (L (n + 1)))
    {n : ℕ} (hn : 2 ≤ n) (hnd : n ≤ d) :
    𝓟 (L n) ≤ C ^ (d - n) * 𝓟 (L d) := by
  induction d, hnd using Nat.le_induction with
  | base => simp
  | @succ k hnk ih =>
    calc
      _ ≤ C ^ (k - n) * 𝓟 (L k) := ih (fun a ha hak => hstep a ha (by omega))
      _ ≤ C ^ (k - n) * (C * 𝓟 (L (k + 1))) :=
        mul_le_mul_of_nonneg_left (hstep k (by omega) (by omega)) (pow_nonneg hC _)
      _ = _ := by rw [show k + 1 - n = k - n + 1 by omega, pow_succ, mul_assoc]

/-- A fixed-ratio seed at gap two supplies the a priori bound in Step 5a. -/
theorem prior_of_seed (L : ℕ → Event T) (hd : 2 ≤ d) (hC : 1 ≤ C)
    (hstep : ∀ n, 2 ≤ n → n < d → 𝓟 (L n) ≤ C * 𝓟 (L (n + 1)))
    (hseed : c ≤ 𝓟 (L 2)) : c ≤ C ^ d * 𝓟 (L d) := by
  refine hseed.trans ((iterate_extension p L (by linarith) hstep le_rfl hd).trans ?_)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (Nat.sub_le _ _)) measureReal_nonneg

/-- The finite geometric sum is uniformly bounded, with no limiting argument. -/
theorem geom_sum_lt_two {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1 / 2) (m : ℕ) :
    ∑ i ∈ Finset.range m, q ^ i < 2 := by
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1 - q by linarith)
  rw [geom_sum_mul_neg]
  linarith [pow_nonneg hq m]

/-- The floor in the trial count loses at most two powers of the extension cost. -/
theorem tail_cost (d : ℕ) (hC : 1 ≤ C) (hδ : 0 ≤ δ) (hq : δ * C ^ 2 < 1 / 2) :
    δ ^ count d * C ^ d ≤ C ^ 2 := by
  have hd : d ≤ 2 * count d + 2 := by unfold count; omega
  calc
    _ ≤ δ ^ count d * C ^ (2 * count d + 2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC hd) (pow_nonneg hδ _)
    _ = (δ * C ^ 2) ^ count d * C ^ 2 := by
      rw [pow_add, pow_mul, mul_pow, mul_assoc]
    _ ≤ 1 * C ^ 2 := mul_le_mul_of_nonneg_right
      (pow_le_one₀ (by positivity) (by linarith)) (sq_nonneg _)
    _ = _ := one_mul _

theorem absorb_tail (hC : 1 ≤ C) (hc : 0 < c) (hδ : 0 ≤ δ) (hq : δ * C ^ 2 < 1 / 2)
    {x : ℝ} (hx : 0 ≤ x) (hprior : c ≤ C ^ d * x) :
    δ ^ count d ≤ C ^ 2 / c * x := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  calc
    _ ≤ δ ^ count d * (C ^ d * x) :=
      mul_le_mul_of_nonneg_left hprior (pow_nonneg hδ _)
    _ ≤ C ^ 2 * x := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (tail_cost d hC hδ hq) hx

/-- After the first, possibly more expensive, extension, the landing event
has span `d - 2*i`. The normal extensions, geometric sum and entire all-fail
term are paid here. `D` includes both the cover and the first extension. -/
theorem sum_and_absorb (L B : ℕ → Event T)
    (hC : 1 ≤ C) (hc : 0 < c) (hD : 0 ≤ D)
    (hδ : 0 ≤ δ) (hq : δ * C ^ 2 < 1 / 2)
    (hstep : ∀ n, 2 ≤ n → n < d → 𝓟 (L n) ≤ C * 𝓟 (L (n + 1)))
    (hprior : c ≤ C ^ d * 𝓟 (L d))
    (hland : ∀ i < count d, 𝓟 (B i) ≤ D * 𝓟 (L (d - 2 * i))) :
    (∑ i ∈ Finset.range (count d), δ ^ i * 𝓟 (B i)) + δ ^ count d ≤
      (2 * D + C ^ 2 / c) * 𝓟 (L d) := by
  rw [add_mul]
  refine add_le_add ?_ (absorb_tail hC hc hδ hq measureReal_nonneg hprior)
  calc
    _ ≤ ∑ i ∈ Finset.range (count d), (δ * C ^ 2) ^ i * (D * 𝓟 (L d)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hs := trial_span hi'
      have he := iterate_extension p L (by linarith) hstep
        (show 2 ≤ d - 2 * i by omega) (Nat.sub_le _ _)
      rw [show d - (d - 2 * i) = 2 * i by omega, pow_mul] at he
      refine (mul_le_mul_of_nonneg_left ((hland i hi').trans
        (mul_le_mul_of_nonneg_left he hD)) (pow_nonneg hδ i)).trans_eq ?_
      rw [mul_pow]
      ring
    _ ≤ _ := by
      rw [← Finset.sum_mul, mul_assoc (2 : ℝ)]
      exact mul_le_mul_of_nonneg_right (geom_sum_lt_two (by positivity) hq _).le
        (mul_nonneg hD measureReal_nonneg)

end Costs

/-! ## Finite landing covers -/

section Cover

variable {ι : Type*} [Fintype ι] {A : Event T}

/-- Union bound for a family of landing events. The empty index type is
allowed, as are overlaps and empty events for inadmissible sequences. -/
theorem prob_le_card_mul (F : ι → Event T) (hcov : A ⊆ ⋃ t, F t)
    {x : ℝ} (hF : ∀ t, 𝓟 (F t) ≤ x) :
    𝓟 A ≤ (Fintype.card ι : ℝ) * x := by
  have hc : A ⊆ ⋃ t ∈ (Finset.univ : Finset ι), F t := by simpa using hcov
  calc
    _ ≤ 𝓟 (⋃ t ∈ (Finset.univ : Finset ι), F t) := measureReal_mono hc (measure_ne_top _ _)
    _ ≤ ∑ t : ι, 𝓟 (F t) := measureReal_biUnion_finset_le _ F
    _ ≤ ∑ _t : ι, x := Finset.sum_le_sum fun t _ => hF t
    _ = _ := by simp

/-- One may choose a single optimal sequence before using a corridor extension. -/
theorem exists_optimal_landing [Nonempty ι] (F : ι → Event T) (hcov : A ⊆ ⋃ t, F t) :
    ∃ t, (∀ u, 𝓟 (F u) ≤ 𝓟 (F t)) ∧ 𝓟 A ≤ (Fintype.card ι : ℝ) * 𝓟 (F t) := by
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image Finset.univ
    (fun u => 𝓟 (F u)) Finset.univ_nonempty
  have hmax : ∀ u, 𝓟 (F u) ≤ 𝓟 (F t) := fun u => ht u (Finset.mem_univ _)
  exact ⟨t, hmax, prob_le_card_mul p F hcov hmax⟩

/-- A side has length at most two in units of its square radius.
Take `w = η' ^ (3/4 : ℝ)` for the grid. -/
noncomputable def gridSize (w : ℝ) : ℕ := ⌊2 / (w / 2)⌋₊ + 1

noncomputable def center (w : ℝ) (a : Fin (gridSize w)) : ℝ :=
  min 2 (((a.val : ℝ) + 1 / 2) * (w / 2))

theorem gridSize_le {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1) :
    (gridSize w : ℝ) ≤ 5 / w := by
  unfold gridSize
  rw [Nat.cast_add, Nat.cast_one]
  refine (add_le_add_left (Nat.floor_le (by positivity : 0 ≤ 2 / (w / 2))) _).trans ?_
  field_simp
  linarith

/-- The last cell is clipped at the endpoint, so even a landing at the right
endpoint is covered by an interval of length `w/2` centered on the side. -/
theorem grid_covers {w x : ℝ} (hw : 0 < w) (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    ∃ a : Fin (gridSize w), center w a ∈ Set.Icc (0 : ℝ) 2 ∧ |x - center w a| ≤ w / 4 := by
  let a : Fin (gridSize w) := ⟨⌊x / (w / 2)⌋₊, Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right hx.2 (by positivity)))⟩
  have hp : 0 < w / 2 := by positivity
  have hlo : (a.val : ℝ) * (w / 2) ≤ x :=
    (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hx.1 hp.le))
  have hhi : x < ((a.val : ℝ) + 1) * (w / 2) :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  refine ⟨a, ⟨le_min (by norm_num) (by positivity), min_le_left _ _⟩, ?_⟩
  unfold center
  rw [abs_le]
  constructor
  · linarith [min_le_right (2 : ℝ) (((a.val : ℝ) + 1 / 2) * (w / 2))]
  · rw [sub_le_comm]
    exact le_min (by linarith [hx.2]) (by linarith)

/-- An old box of width `2*w` fits in a grid-centered box of width `3*w`.
The normal coordinate is unchanged. -/
theorem box_fits {w x y z : ℝ} (hx : |x - z| ≤ w / 4) (hy : |y - x| ≤ w) :
    |y - z| ≤ 3 * w / 2 := by
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

/-- `b` counts sides (three for the half-square and four for the square). -/
abbrev Grid (j b : ℕ) (w : ℝ) := Fin j → Fin b × Fin (gridSize w)

theorem card_grid (j b : ℕ) (w : ℝ) :
    Fintype.card (Grid j b w) = (b * gridSize w) ^ j := by
  simp [Grid]

/-- A witness retains the actual continuous side coordinates. In particular,
the input may enforce separation and exclusion of corners *before* rounding.
The predicate `W` specifies the arms and the landing-box crossings. -/
def gridLanding {j b : ℕ} {w : ℝ}
    (W : (T.V → Bool) → (Fin j → Fin b) → (Fin j → ℝ) → Prop)
    (u : Grid j b w) : Event T :=
  {ω | ∃ x : Fin j → ℝ, W ω (fun a => (u a).1) x ∧
    ∀ a, x a ∈ Set.Icc (0 : ℝ) 2 ∧ |x a - center w (u a).2| ≤ w / 4}

theorem grid_cover {j b : ℕ} {w : ℝ} (hw : 0 < w)
    (W : (T.V → Bool) → (Fin j → Fin b) → (Fin j → ℝ) → Prop)
    (hW : ∀ ω ∈ A, ∃ s x, W ω s x ∧ ∀ a, x a ∈ Set.Icc (0 : ℝ) 2) :
    A ⊆ ⋃ u : Grid j b w, gridLanding W u := by
  intro ω hω
  obtain ⟨s, x, h, hx⟩ := hW ω hω
  choose a ha using fun t => grid_covers hw (hx t)
  exact Set.mem_iUnion.mpr ⟨fun t => (s t, a t), x, h, fun t => ⟨hx t, (ha t).2⟩⟩

end Cover

/-! ## Location of the supports

Use a real base radius `r` and an integer span `d`, so the far radius is
`2^d * r`. This also covers dyadic radii below one. -/

/-- `N_{i+1}` on the external pass. Only `i < count d` is used. -/
noncomputable def outerRadius (r : ℝ) (d i : ℕ) : ℝ := 2 ^ (d - (2 * i + 2)) * r

/-- `N'_{i+1}` on the internal pass. -/
noncomputable def innerRadius (r : ℝ) (i : ℕ) : ℝ := 2 ^ (2 * i + 1) * r

section Radii

variable {d i k : ℕ} {r : ℝ}

/-- At a trial, the two free landing scales have the same logarithmic
span. The next outward doubling or inward halving leaves `2*i` steps. -/
theorem trial_radii (r : ℝ) (hi : i < count d) :
    2 * outerRadius r d i = 2 ^ (d - (2 * i + 1)) * r ∧
    2 * (2 * outerRadius r d i) = 2 ^ (d - 2 * i) * r ∧
    2 ^ (d - (2 * i + 1)) * innerRadius r i = 2 ^ d * r ∧
    2 ^ (d - 2 * i) * (innerRadius r i / 2) = 2 ^ d * r := by
  have hs := trial_span hi
  have h : 2 * outerRadius r d i = 2 ^ (d - (2 * i + 1)) * r := by
    unfold outerRadius
    rw [show d - (2 * i + 1) = (d - (2 * i + 2)) + 1 by omega, pow_succ]
    ring
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [h, ← hs.2.1, pow_succ]
    ring
  · unfold innerRadius
    rw [← mul_assoc, ← pow_add, show d - (2 * i + 1) + (2 * i + 1) = d by omega]
  · unfold innerRadius
    rw [pow_succ, mul_right_comm _ (2 : ℝ) r, mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      ← mul_assoc, ← pow_add, hs.2.2]

theorem outer_spacing (hr : 0 < r) (hi : i < count d) (hk : k < i) :
    4 * outerRadius r d i ≤ outerRadius r d k := by
  have hs := trial_span hi
  unfold outerRadius
  rw [← mul_assoc, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hr.le

theorem inner_spacing (hr : 0 < r) (hk : k < i) :
    4 * innerRadius r k ≤ innerRadius r i := by
  unfold innerRadius
  rw [← mul_assoc, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hr.le

/-- The trial annuli are contained between the initial radii, so no
single-annulus inputs at microscopic or oversized scales are needed. -/
theorem trial_range (hr : 0 < r) (hi : i < count d) :
    2 * r ≤ outerRadius r d i ∧ 4 * outerRadius r d i ≤ 2 ^ d * r ∧
    2 * r ≤ innerRadius r i ∧ 4 * innerRadius r i ≤ 2 ^ d * r := by
  have hs := trial_span hi
  have h : ∀ a : ℕ, 1 ≤ a → a + 2 ≤ d →
      2 * r ≤ 2 ^ a * r ∧ 4 * (2 ^ a * r) ≤ 2 ^ d * r := by
    intro a ha had
    constructor
    · exact mul_le_mul_of_nonneg_right
        (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ha) hr.le
    · rw [← mul_assoc, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hr.le
  exact ⟨(h (d - (2 * i + 2)) (by omega) (by omega)).1,
    (h (d - (2 * i + 2)) (by omega) (by omega)).2, h (2 * i + 1) (by omega) (by omega)⟩

end Radii

inductive Side where
  | outer
  | inner

/-- `ρ` may be the sup norm in any translated, rotated coordinate system.
The external landing support allows an overhang of one quarter of `2*N`,
and the internal support allows one quarter of `N`. These looser windows
include both landing supports. -/
def Localized {V : Type*} (side : Side) (ρ : V → ℝ) (r : ℝ) (d : ℕ)
    (S U : ℕ → Finset V) : Prop :=
  match side with
  | .outer => ∀ i < count d,
      (∀ v ∈ S i, outerRadius r d i ≤ ρ v ∧ ρ v ≤ 9 / 4 * outerRadius r d i) ∧
      (∀ v ∈ U i, ρ v ≤ 5 / 2 * outerRadius r d i)
  | .inner => ∀ i < count d,
      (∀ v ∈ S i, 3 / 4 * innerRadius r i ≤ ρ v ∧ ρ v ≤ 2 * innerRadius r i) ∧
      (∀ v ∈ U i, 3 / 4 * innerRadius r i ≤ ρ v)

/-- The same proof gives both the independence of successive trials and
the independence of each landing event from all earlier failures. -/
theorem Localized.disjoint {V : Type*} {side : Side} {ρ : V → ℝ} {r : ℝ} {d : ℕ}
    {S U : ℕ → Finset V} (h : Localized side ρ r d S U) (hr : 0 < r)
    (i : ℕ) (hi : i < count d) (k : ℕ) (hk : k < i) :
    Disjoint (S k) (S i) ∧ Disjoint (S k) (U i) := by
  cases side with
  | outer =>
    have hgap := outer_spacing hr hi hk
    have hp := (trial_range hr hi).1
    obtain ⟨hs, hu⟩ := h i hi
    have he := (h k (hk.trans hi)).1
    constructor
    · exact Finset.disjoint_left.mpr fun v hv hw => by
        linarith [(he v hv).1, (hs v hw).2]
    · exact Finset.disjoint_left.mpr fun v hv hw => by
        linarith [(he v hv).1, hu v hw]
  | inner =>
    have hgap := inner_spacing hr hk
    have hp := (trial_range hr hi).2.2.1
    obtain ⟨hs, hu⟩ := h i hi
    have he := (h k (hk.trans hi)).1
    constructor
    · exact Finset.disjoint_left.mpr fun v hv hw => by
        linarith [(he v hv).2, (hs v hw).1]
    · exact Finset.disjoint_left.mpr fun v hv hw => by
        linarith [(he v hv).2, hu v hw]

/-! ## One pass and two passes

The constants are separated from the event data. In particular, the bound
below is independent of the base radius, span, rotation and product parameter
once the four numerical inputs and the size of the landing grid are fixed. -/

structure Costs where
  /-- Ordinary dyadic extension cost. -/
  C₀ : ℝ
  /-- Cost of the first extension from one grid sequence. -/
  C₂ : ℝ
  /-- Lower bound for the seed at ratio four. -/
  c : ℝ
  /-- Failure probability budget for a single trial. -/
  δ : ℝ
  one_le : 1 ≤ C₀
  first_nonneg : 0 ≤ C₂
  seed_pos : 0 < c
  failure_nonneg : 0 ≤ δ
  small : δ < 1 / (2 * C₀ ^ 2)

theorem Costs.ratio (a : Costs) : a.δ * a.C₀ ^ 2 < 1 / 2 := by
  have h : 0 < a.C₀ := lt_of_lt_of_le zero_lt_one a.one_le
  have hs := (lt_div_iff₀ (by positivity : 0 < 2 * a.C₀ ^ 2)).mp a.small
  linarith

/-- `M` is the number of candidate landing sequences, including any unused ones. -/
noncomputable def Costs.bound (a : Costs) (M : ℕ) : ℝ :=
  2 * ((M : ℝ) * a.C₂) + a.C₀ ^ 2 / a.c

theorem Costs.bound_pos (a : Costs) (M : ℕ) : 0 < a.bound M := by
  have h : 0 < a.C₀ := lt_of_lt_of_le zero_lt_one a.one_le
  have := a.first_nonneg
  have := a.seed_pos
  unfold Costs.bound
  positivity

/-- Local inputs for one side. `A` is the long event before this pass,
`D` is its prescribed-landing target. `fixed n` spans `n` doublings with
the opposite endpoint held fixed. The internal pass can therefore keep the
prescribed outer landing throughout. No comparison of `A` and `D` is input.

The fields `separate` and `fail` are Step 5b inputs. The fields `seed`,
`rebox` and `extend` are fixed-ratio inputs from Step 5a. `cover` can be
constructed with `grid_cover`. -/
structure Pass (T : PeriodicTriangulation) (p : unitInterval) (ι : Type*) (a : Costs)
    (side : Side) (ρ : T.V → ℝ) (r : ℝ) (d : ℕ) (A D : Event T) where
  good : ℕ → Event T
  free : ℕ → Event T
  landing : ℕ → ι → Event T
  fixed : ℕ → Event T
  S : ℕ → Finset T.V
  U : ℕ → Finset T.V
  location : Localized side ρ r d S U
  good_dep : ∀ i < count d, DependsOnFinset (good i) (S i)
  free_dep : ∀ i < count d, DependsOnFinset (free i) (U i)
  fail : ∀ i < count d, (T.percMeasure p).real (good i)ᶜ ≤ a.δ
  separate : ∀ i < count d, A ∩ good i ⊆ free i
  cover : ∀ i < count d, free i ⊆ ⋃ t, landing i t
  rebox : ∀ i < count d, ∀ t, (T.percMeasure p).real (landing i t) ≤
    a.C₂ * (T.percMeasure p).real (fixed (d - 2 * i))
  extend : ∀ n, 2 ≤ n → n < d → (T.percMeasure p).real (fixed n) ≤
    a.C₀ * (T.percMeasure p).real (fixed (n + 1))
  seed : a.c ≤ (T.percMeasure p).real (fixed 2)
  target : fixed d = D

section Passes

variable {p} {ι κ : Type*} {a b : Costs} {side : Side}
  {ρ : T.V → ℝ} {r : ℝ} {d : ℕ} {A D F : Event T}

/-- Mutual independence on the relevant geometric schedule. -/
theorem Pass.trial_product (e : Pass T p ι a side ρ r d A D) (hr : 0 < r)
    (I : Finset ℕ) (hI : I ⊆ Finset.range (count d)) :
    𝓟 (⋂ i ∈ I, e.good i) = ∏ i ∈ I, 𝓟 (e.good i) :=
  prob_trials_product p e.good_dep
    (fun i hi k hk => (e.location.disjoint hr i hi k hk).1) I hI

/-- The precise first-success inequality on either of the two geometric schedules. -/
theorem Pass.first_sum (e : Pass T p ι a side ρ r d A D) (hr : 0 < r) :
    𝓟 A ≤ (∑ i ∈ Finset.range (count d), a.δ ^ i * 𝓟 (e.free i)) + a.δ ^ count d := by
  have h := e.location.disjoint hr
  exact prob_le_first_sum p e.good_dep e.free_dep
    (fun i hi k hk => (h i hi k hk).1) (fun i hi k hk => (h i hi k hk).2) e.fail
    (fun i hi _ hω => e.separate i hi ⟨hω.1, hω.2.2⟩)

/-- The comparison also applies to the inward schedule. -/
theorem Pass.prob_le [Fintype ι] (e : Pass T p ι a side ρ r d A D)
    (hr : 0 < r) (hd : 2 ≤ d) :
    𝓟 A ≤ a.bound (Fintype.card ι) * 𝓟 D := by
  have prior := prior_of_seed p e.fixed hd a.one_le e.extend e.seed
  rw [← e.target]
  refine (e.first_sum hr).trans (sum_and_absorb p e.fixed e.free a.one_le a.seed_pos
    (mul_nonneg (Nat.cast_nonneg _) a.first_nonneg) a.failure_nonneg a.ratio
    e.extend prior ?_)
  intro i hi
  rw [mul_assoc]
  exact prob_le_card_mul p (e.landing i) (e.cover i hi) (e.rebox i hi)

/-- Both passes on the same product space. No independence between the
external and internal passes is needed. -/
theorem two_pass [Fintype ι] [Fintype κ]
    (outward : Pass T p ι a .outer ρ r d A D) (inward : Pass T p κ b .inner ρ r d D F)
    (hr : 0 < r) (hd : 2 ≤ d) :
    𝓟 A ≤ a.bound (Fintype.card ι) * b.bound (Fintype.card κ) * 𝓟 F := by
  rw [mul_assoc]
  exact (outward.prob_le hr hd).trans
    (mul_le_mul_of_nonneg_left (inward.prob_le hr hd) (a.bound_pos _).le)

end Passes

/-! ## Obtaining the one-step inputs from local corridor events

A mixed-color arm event need not be the intersection of a globally increasing
and a globally decreasing event. Instead, freeze the sites outside the
corridor in question and apply Harris on each resulting section. -/

section Corridors

variable {A B D : Event T} {S P : Finset T.V}

/-- Freeze every site outside `P` to the corresponding value of `ξ`. -/
def sectionOn (P : Finset T.V) (ξ : T.V → Bool) (A : Event T) : Event T :=
  {ω | (fun v => if v ∈ P then ω v else ξ v) ∈ A}

theorem sectionOn_dep (P : Finset T.V) (ξ : T.V → Bool) (A : Event T) :
    DependsOnFinset (sectionOn P ξ A) P := by
  intro ω ω' h
  have heq : (fun v => if v ∈ P then ω v else ξ v) =
      (fun v => if v ∈ P then ω' v else ξ v) := by
    funext v
    by_cases hv : v ∈ P
    · simp [hv, h v hv]
    · simp [hv]
  simp only [sectionOn, Set.mem_ofPred_eq, heq]

private theorem support_measurable (hA : DependsOnFinset A S) : MeasurableSet A := by
  have heq : A = S.restrict ⁻¹' {f : S → Bool | extendFalse S f ∈ A} := by
    ext ω
    exact hA ω (extendFalse S (S.restrict ω))
      (fun v hv => by simp [extendFalse, Finset.restrict, hv])
  rw [heq]
  exact (Finset.measurable_restrict S) MeasurableSet.of_discrete

/-- Conditioning on finitely many sites by an exact disjoint partition.
No division by cylinder probabilities is needed, even for `p = 0, 1`. -/
theorem prob_sections (hSP : Disjoint S P) (hA : DependsOnFinset A (S ∪ P)) :
    𝓟 A = ∑ σ : S → Bool, 𝓟 {ω | S.restrict ω = σ} *
      𝓟 (sectionOn P (extendFalse S σ) A) := by
  let C : (S → Bool) → Event T := fun σ => {ω | S.restrict ω = σ}
  let E := fun σ => C σ ∩ A
  have hC : ∀ σ, DependsOnFinset (C σ) S := by
    intro σ ω ω' h
    have he : S.restrict ω = S.restrict ω' := funext fun v => h v v.property
    simp only [C, Set.mem_ofPred_eq, he]
  have hc : A = ⋃ σ, E σ := by
    ext ω
    exact ⟨fun h => Set.mem_iUnion.mpr ⟨S.restrict ω, rfl, h⟩,
      fun h => (Set.mem_iUnion.mp h).choose_spec.2⟩
  have hd : Pairwise fun σ τ => Disjoint (E σ) (E τ) := by
    intro σ τ h
    exact Set.disjoint_left.mpr fun ω hσ hτ =>
      h (Eq.trans (Eq.symm hσ.1) hτ.1)
  have hm : ∀ σ, MeasurableSet (E σ) :=
    fun σ => (support_measurable (hC σ)).inter (support_measurable hA)
  calc
    _ = 𝓟 (⋃ σ, E σ) := congrArg _ hc
    _ = ∑ σ, 𝓟 (E σ) := measureReal_iUnion_fintype hd hm
    _ = _ := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      have he : E σ = C σ ∩ sectionOn P (extendFalse S σ) A := by
        ext ω
        apply and_congr_right
        intro hw
        have hs : S.restrict ω = σ := hw
        apply hA
        intro v hv
        by_cases h : v ∈ P
        · simp [h]
        · have hvS := (Finset.mem_union.mp hv).resolve_right h
          simp [h, ← hs, extendFalse, hvS, Finset.restrict]
      rw [he]
      exact percMeasure_inter_eq_mul_of_disjoint T p hSP (hC σ) (sectionOn_dep _ _ _)

/-- `true` is black (increasing), `false` is white (decreasing). -/
def Monochrome (color : Bool) (A : Event T) : Prop :=
  if color then IsUpperSet A else IsLowerSet A

/-- Harris with only *local* monotonicity of the old arm event. -/
theorem local_harris {color : Bool} (hA : DependsOnFinset A S) (hB : DependsOnFinset B P)
    (hmono : ∀ ξ, Monochrome color (sectionOn P ξ A)) (hcross : Monochrome color B) :
    𝓟 A * 𝓟 B ≤ 𝓟 (A ∩ B) := by
  have hd : Disjoint (S \ P) P := Finset.sdiff_disjoint
  have ha : DependsOnFinset A (S \ P ∪ P) := by
    intro ω ω' h
    apply hA
    intro v hv
    by_cases h' : v ∈ P
    · exact h v (Finset.mem_union_right _ h')
    · exact h v (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, h'⟩))
  have hab : DependsOnFinset (A ∩ B) (S \ P ∪ P) :=
    fun ω ω' h => and_congr (ha ω ω' h) (hB ω ω' fun v hv => h v (Finset.mem_union_right _ hv))
  rw [prob_sections p hd ha, prob_sections p hd hab, Finset.sum_mul]
  refine Finset.sum_le_sum fun σ _ => ?_
  let ξ := extendFalse (S \ P) σ
  have he : sectionOn P ξ (A ∩ B) = sectionOn P ξ A ∩ B := by
    ext ω
    exact and_congr Iff.rfl (hB _ ω fun v hv => by simp [hv])
  rw [mul_assoc, he]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  have hm := hmono ξ
  cases color
  · exact harris_fkg_lower T p hm hcross (sectionOn_dep P ξ A) hB
  · exact harris_fkg_upper T p hm hcross (sectionOn_dep P ξ A) hB

/-- Corridor data for a single extension from `A` to `D`. The supports of
the two colors are disjoint but may overlap the arm event. -/
structure Corridors (T : PeriodicTriangulation) (A D : Event T) where
  black : Event T
  white : Event T
  oldSites : Finset T.V
  blackSites : Finset T.V
  whiteSites : Finset T.V
  old_dep : DependsOnFinset A oldSites
  black_dep : DependsOnFinset black blackSites
  white_dep : DependsOnFinset white whiteSites
  disjoint : Disjoint blackSites whiteSites
  upper : IsUpperSet black
  lower : IsLowerSet white
  locally_upper : ∀ ξ, IsUpperSet (sectionOn blackSites ξ A)
  locally_lower : ∀ ξ, IsLowerSet (sectionOn whiteSites ξ A)
  glue : (A ∩ black) ∩ white ⊆ D

theorem Corridors.prob (e : Corridors T A D) :
    𝓟 A * (𝓟 e.black * 𝓟 e.white) ≤ 𝓟 D := by
  have h₁ := local_harris p (color := true) e.old_dep e.black_dep e.locally_upper e.upper
  have hd : DependsOnFinset (A ∩ e.black) (e.oldSites ∪ e.blackSites) :=
    fun ω ω' h => and_congr
      (e.old_dep ω ω' fun v hv => h v (Finset.mem_union_left _ hv))
      (e.black_dep ω ω' fun v hv => h v (Finset.mem_union_right _ hv))
  have hmono : ∀ ξ, IsLowerSet (sectionOn e.whiteSites ξ (A ∩ e.black)) := by
    intro ξ ω ω' h hω'
    refine ⟨e.locally_lower ξ h hω'.1, ?_⟩
    refine (e.black_dep _ _ ?_).mp hω'.2
    intro v hv
    simp [Finset.disjoint_left.mp e.disjoint hv]
  have h₂ := local_harris p (color := false) hd e.white_dep hmono e.lower
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h₁ measureReal_nonneg).trans
    (h₂.trans (measureReal_mono e.glue))

/-- Discharges either `Pass.rebox` or `Pass.extend` from local gluing and
a lower bound on the product of the two corridor probabilities. -/
theorem Corridors.cost (e : Corridors T A D) {C : ℝ} (hC : 0 ≤ C)
    (hcross : 1 ≤ C * (𝓟 e.black * 𝓟 e.white)) : 𝓟 A ≤ C * 𝓟 D := by
  calc
    _ ≤ 𝓟 A * (C * (𝓟 e.black * 𝓟 e.white)) :=
      le_mul_of_one_le_right measureReal_nonneg hcross
    _ = C * (𝓟 A * (𝓟 e.black * 𝓟 e.white)) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (e.prob p) hC

/-- Build a pass using only local crossing estimates, deterministic witness
data and finite supports. The constructor forms the landing grid events
and derives the two extension bounds and the seed probability by Harris. -/
noncomputable def Pass.ofGrid {a : Costs} {side : Side} {ρ : T.V → ℝ} {r w : ℝ}
    {j b d : ℕ} (hw : 0 < w) (G B L : ℕ → Event T) (S U : ℕ → Finset T.V)
    (W : ℕ → (T.V → Bool) → (Fin j → Fin b) → (Fin j → ℝ) → Prop)
    (hloc : Localized side ρ r d S U)
    (hG : ∀ i < count d, DependsOnFinset (G i) (S i))
    (hB : ∀ i < count d, DependsOnFinset (B i) (U i))
    (hprob : ∀ i < count d, 1 - a.δ ≤ 𝓟 (G i))
    (hsep : ∀ i < count d, A ∩ G i ⊆ B i)
    (hwit : ∀ i < count d, ∀ ω ∈ B i, ∃ s x,
      W i ω s x ∧ ∀ t, x t ∈ Set.Icc (0 : ℝ) 2)
    (hgrid : ∀ i < count d, ∀ t : Grid j b w,
      ∃ e : Corridors T (gridLanding (W i) t) (L (d - 2 * i)),
        1 ≤ a.C₂ * (𝓟 e.black * 𝓟 e.white))
    (hstep : ∀ n, 2 ≤ n → n < d → ∃ e : Corridors T (L n) (L (n + 1)),
      1 ≤ a.C₀ * (𝓟 e.black * 𝓟 e.white))
    (hbase : ∃ e : Corridors T Set.univ (L 2), a.c ≤ 𝓟 e.black * 𝓟 e.white) :
    Pass T p (Grid j b w) a side ρ r d A (L d) where
  good := G
  free := B
  fixed := L
  landing := fun i => gridLanding (W i)
  S := S
  U := U
  location := hloc
  good_dep := hG
  free_dep := hB
  fail := by
    intro i hi
    rw [measureReal_compl (support_measurable (hG i hi)), probReal_univ]
    linarith [hprob i hi]
  separate := hsep
  cover := fun i hi => grid_cover hw (W i) (hwit i hi)
  rebox := by
    intro i hi t
    obtain ⟨e, h⟩ := hgrid i hi t
    exact e.cost p a.first_nonneg h
  extend := by
    intro n hn hn'
    obtain ⟨e, h⟩ := hstep n hn hn'
    exact e.cost p (zero_le_one.trans a.one_le) h
  seed := by
    obtain ⟨e, h⟩ := hbase
    have he := e.prob p
    rw [probReal_univ, one_mul] at he
    exact h.trans he
  target := rfl

end Corridors

/-! ## Passage to the circular events

The angular order in the definitions is part of the geometry to be
proved in the cutting and gluing steps. We do not infer order of truncated
arms from their endpoint radii. -/

/-- The dyadic window has base radius `2^k` and
its span is `d`, so its outer radius is `2^(k+d)`. -/
structure Window (r R : ℝ) (k d : ℕ) : Prop where
  large : 256 * r ≤ R
  near : 2 * r ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k < 4 * r
  far : R / 4 < (2 : ℝ) ^ d * 2 ^ k ∧ (2 : ℝ) ^ d * 2 ^ k ≤ R / 2
  gap : 4 < d

theorem exists_window {r R : ℝ} (hr : 1 ≤ r) (hR : 256 * r ≤ R) :
    ∃ k d, Window r R k d := by
  have hnear : ∃ k : ℕ, 2 * r ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k < 4 * r := by
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near
      (by linarith : 1 ≤ 2 * r) (by norm_num : (1 : ℝ) < 2)
    rcases hn.eq_or_lt with h | h
    · exact ⟨n, h.ge, by linarith⟩
    · exact ⟨n + 1, hn'.le, by rw [pow_succ]; linarith⟩
  obtain ⟨k, hk, hk'⟩ := hnear
  obtain ⟨K, hK, hK'⟩ := exists_nat_pow_near
    (by linarith : 1 ≤ R / 2) (by norm_num : (1 : ℝ) < 2)
  rw [pow_succ] at hK'
  have hgap : k + 4 < K := by
    by_contra! h
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h
    rw [pow_add] at hpow
    linarith
  refine ⟨k, K - k, hR, ⟨hk, hk'⟩, ?_, by omega⟩
  rw [← pow_add, Nat.sub_add_cancel (by omega : k ≤ K)]
  exact ⟨by linarith, hK⟩

/-- Local geometric data for the long case. `cut` concerns configurations,
and `mass` concerns only the extra crossing events. `finish.glue` must
supply paths with the actual prescribed inner and outer landings. -/
structure LongData (T : PeriodicTriangulation) (p : unitInterval) (ι κ : Type*)
    (a b : Costs) (q : ℝ) (k d : ℕ) (A E : Event T) where
  radius : T.V → ℝ
  square : Event T
  outerFixed : Event T
  bothFixed : Event T
  cut : A ⊆ square
  outPass : Pass T p ι a .outer radius (2 ^ k) d square outerFixed
  inPass : Pass T p κ b .inner radius (2 ^ k) d outerFixed bothFixed
  finish : Corridors T bothFixed E
  mass : q ≤ (T.percMeasure p).real finish.black * (T.percMeasure p).real finish.white

/-- Uniform separation factor, allowing the short case to bypass both passes. -/
noncomputable def factor (a b : Costs) (M N : ℕ) (q : ℝ) : ℝ :=
  q / max 1 (a.bound M * b.bound N)

theorem factor_pos (a b : Costs) (M N : ℕ) {q : ℝ} (hq : 0 < q) :
    0 < factor a b M N q :=
  div_pos hq (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

section Circular

variable {p} {ι κ : Type*} [Fintype ι] [Fintype κ] {a b : Costs}
  {q r R : ℝ} {A E : Event T}

/-- Reduction to fixed-ratio crossings for short annuli and two local passes
plus the final corridors for long annuli. -/
theorem circular_comparison (hr : 1 ≤ r) (hq : 0 < q)
    (hshort : R < 256 * r → ∃ e : Corridors T Set.univ E,
      q ≤ 𝓟 e.black * 𝓟 e.white)
    (hlong : ∀ k d, Window r R k d → Nonempty (LongData T p ι κ a b q k d A E)) :
    factor a b (Fintype.card ι) (Fintype.card κ) q * 𝓟 A ≤ 𝓟 E := by
  let C := a.bound (Fintype.card ι) * b.bound (Fintype.card κ)
  have hd : 0 < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h : ∃ F : Event T, 𝓟 A ≤ max 1 C * 𝓟 F ∧
      ∃ e : Corridors T F E, q ≤ 𝓟 e.black * 𝓟 e.white := by
    rcases lt_or_ge R (256 * r) with hR | hR
    · refine ⟨Set.univ, ?_, hshort hR⟩
      exact (measureReal_mono (μ := T.percMeasure p) (Set.subset_univ A)).trans
        (le_mul_of_one_le_left measureReal_nonneg (le_max_left _ _))
    · obtain ⟨k, d, hw⟩ := exists_window hr hR
      obtain ⟨e⟩ := hlong k d hw
      have hg := hw.gap
      have hs := two_pass e.outPass e.inPass (by positivity) (by omega)
      exact ⟨e.bothFixed, (measureReal_mono e.cut).trans (hs.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) measureReal_nonneg)),
        e.finish, e.mass⟩
  obtain ⟨F, hF, e, he⟩ := h
  calc
    _ = q * (𝓟 A / max 1 C) := by unfold factor; rw [div_mul_eq_mul_div, mul_div_assoc]
    _ ≤ q * 𝓟 F := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hd).mpr (by rw [mul_comm]; exact hF)) hq.le
    _ ≤ 𝓟 F * (𝓟 e.black * 𝓟 e.white) := by
      rw [mul_comm q]
      exact mul_le_mul_of_nonneg_left he measureReal_nonneg
    _ ≤ _ := e.prob p

end Circular

section Arms

variable {p} {a b : Costs} {q r R w w' : ℝ} {j : ℕ} {word : Fin j → Bool}
  {x : ℂ} {arcsIn arcsOut : Fin j → AngleArc}

/-- Proposition 2.16(5), separation reduction for the rotated
half-plane events, with three-sided landing grids. -/
theorem halfPlane_separation_of_local_data {φ : ℝ} (hr : 1 ≤ r) (hq : 0 < q)
    (hshort : R < 256 * r → ∃ e : Corridors T Set.univ
      (halfPlaneArmEventSeparated T φ word arcsIn arcsOut x r R),
      q ≤ 𝓟 e.black * 𝓟 e.white)
    (hlong : ∀ k d, Window r R k d → Nonempty
      (LongData T p (Grid j 3 w) (Grid j 3 w') a b q k d
        (halfPlaneArmEvent T φ word x r R)
        (halfPlaneArmEventSeparated T φ word arcsIn arcsOut x r R))) :
    factor a b ((3 * gridSize w) ^ j) ((3 * gridSize w') ^ j) q *
        𝓟 (halfPlaneArmEvent T φ word x r R) ≤
      𝓟 (halfPlaneArmEventSeparated T φ word arcsIn arcsOut x r R) := by
  simpa only [card_grid] using circular_comparison hr hq hshort hlong

/-- The same reduction for bulk arms with four-sided grids. In particular,
the cyclic shift of the original event must be handled in the geometric data. -/
theorem bulk_separation_of_local_data (hr : 1 ≤ r) (hq : 0 < q)
    (hshort : R < 256 * r → ∃ e : Corridors T Set.univ
      (armEventSeparated T word arcsIn arcsOut x r R),
      q ≤ 𝓟 e.black * 𝓟 e.white)
    (hlong : ∀ k d, Window r R k d → Nonempty
      (LongData T p (Grid j 4 w) (Grid j 4 w') a b q k d
        (armEvent T word x r R)
        (armEventSeparated T word arcsIn arcsOut x r R))) :
    factor a b ((4 * gridSize w) ^ j) ((4 * gridSize w') ^ j) q *
        𝓟 (armEvent T word x r R) ≤
      𝓟 (armEventSeparated T word arcsIn arcsOut x r R) := by
  simpa only [card_grid] using circular_comparison hr hq hshort hlong

end Arms

end PercolationRSW.ArmSeparation
