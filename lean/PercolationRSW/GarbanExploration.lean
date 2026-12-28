-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ArmsAndPlugs
public import PercolationRSW.PlanarGeometry

@[expose] public section

/-!
# Proposition 2.18, Step 2. Adaptive exploration and the four-arm estimate

All expectations below are the finite Bernoulli sums of `HarrisFKG` on the disk `D`.
The blocks `S j` can be the circuit annuli or the larger protected inner squares.
A trace records which boxes the interface visits at each step. The only stopping
property needed is invariance of the trace through the first visit to a box when
the colors of its protected block are changed. We prove it for adaptive queries.

On the event that both boxes are visited, split according to the order of the
first visits. Each piece is determined off the *last* block, including a
simultaneous visit with the tie broken by index. This allows ordinary product
factorization on each piece, even though the two hit indicators together need
not be independent of either block.

The general result is `Trace.Stopped.four_arm_bound`. For a concrete disk
crossing, `Cluster.four_arm_bound` uses the search from the left arc and
`Grid.four_arm_bound` also supplies the square packing and circuit scores.
-/

namespace PercolationRSW.Garban

open PeriodicTriangulation
open scoped Classical

variable {V : Type*} {M : ℕ}

/-- Agreement of two colorings on a finite set of vertices. -/
def Agree (D : Finset V) (ω ω' : V → Bool) : Prop :=
  ∀ v ∈ D, ω v = ω' v

/-- Finite dependence for an observable. -/
def Supported (D : Finset V) (f : (V → Bool) → ℝ) : Prop :=
  ∀ ω ω', Agree D ω ω' → f ω = f ω'

/-- `visit j n` is the event that the triangle at step `n` triggers box `j`.
A terminated exploration can have no visits at all subsequent steps. -/
structure Trace (V : Type*) (M : ℕ) where
  visit : Fin M → ℕ → Set (V → Bool)

namespace Trace

variable (t : Trace V M)

/-- Event whose indicator is the variable `Y j` in the paper. -/
def hit (j : Fin M) : Set (V → Bool) := {ω | ∃ n, ω ∈ t.visit j n}

/-- First visit to a given box. -/
def First (j : Fin M) (ω : V → Bool) (n : ℕ) : Prop :=
  ω ∈ t.visit j n ∧ ∀ k < n, ω ∉ t.visit j k

theorem exists_first {j : Fin M} {ω : V → Bool} (h : ω ∈ t.hit j) :
    ∃ n, t.First j ω n := by
  change ∃ n, ω ∈ t.visit j n at h
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hk => Nat.find_min h hk⟩

theorem first_unique {j : Fin M} {ω : V → Bool} {m n : ℕ}
    (hm : t.First j ω m) (hn : t.First j ω n) : m = n := by
  exact le_antisymm (le_of_not_gt fun h => hm.2 n h hn.1)
    (le_of_not_gt fun h => hn.2 m h hm.1)

/-- Both boxes reached, with `i` first in lexicographic order of (time, index). -/
def before (i j : Fin M) : Set (V → Bool) :=
  {ω | ∃ m n, t.First i ω m ∧ t.First j ω n ∧ (m < n ∨ m = n ∧ i < j)}

theorem before_hits {i j : Fin M} {ω : V → Bool} (h : ω ∈ t.before i j) :
    ω ∈ t.hit i ∧ ω ∈ t.hit j := by
  obtain ⟨m, n, hi, hj, _⟩ := h
  exact ⟨⟨m, hi.1⟩, ⟨n, hj.1⟩⟩

theorem before_asymm {i j : Fin M} {ω : V → Bool} (h : ω ∈ t.before i j) :
    ω ∉ t.before j i := by
  obtain ⟨m, n, hi, hj, hmn⟩ := h
  rintro ⟨n', m', hj', hi', hnm⟩
  rw [t.first_unique hi' hi, t.first_unique hj' hj] at hnm
  omega

theorem before_or_before {i j : Fin M} {ω : V → Bool} (hij : i ≠ j)
    (hi : ω ∈ t.hit i) (hj : ω ∈ t.hit j) : ω ∈ t.before i j ∨ ω ∈ t.before j i := by
  obtain ⟨m, hm⟩ := t.exists_first hi
  obtain ⟨n, hn⟩ := t.exists_first hj
  by_cases h : m < n ∨ m = n ∧ i < j
  · exact Or.inl ⟨m, n, hm, hn, h⟩
  · exact Or.inr ⟨n, m, hn, hm, by omega⟩

variable [DecidableEq V] {D : Finset V} {S : Fin M → Finset V}

/-- Recoloring the protected block of `j` preserves every visit through the
first trigger of `j`, inclusive. No restriction on what happens afterwards. -/
def Stopped (D : Finset V) (S : Fin M → Finset V) : Prop :=
  ∀ j ω ω' n, Agree (D \ S j) ω ω' → t.First j ω n →
    ∀ i k, k ≤ n → (ω ∈ t.visit i k ↔ ω' ∈ t.visit i k)

variable {t} (hs : t.Stopped D S)

include hs in
theorem Stopped.first_of_le {i j : Fin M} {ω ω' : V → Bool} {m n : ℕ}
    (heq : Agree (D \ S j) ω ω') (hj : t.First j ω n)
    (hi : t.First i ω m) (hmn : m ≤ n) : t.First i ω' m :=
  ⟨(hs j ω ω' n heq hj i m hmn).mp hi.1, fun k hk h =>
    hi.2 k hk ((hs j ω ω' n heq hj i k (hk.le.trans hmn)).mpr h)⟩

include hs in
theorem Stopped.hit_depends (j : Fin M) : DependsOnFinset (t.hit j) (D \ S j) := by
  have aux : ∀ ω ω', Agree (D \ S j) ω ω' → ω ∈ t.hit j → ω' ∈ t.hit j := by
    intro ω ω' heq h
    obtain ⟨n, hn⟩ := t.exists_first h
    exact ⟨n, (hs.first_of_le heq hn hn le_rfl).1⟩
  intro ω ω' heq
  exact ⟨aux ω ω' heq, aux ω' ω fun v hv => (heq v hv).symm⟩

include hs in
theorem Stopped.before_depends (i j : Fin M) : DependsOnFinset (t.before i j) (D \ S j) := by
  have aux : ∀ ω ω', Agree (D \ S j) ω ω' → ω ∈ t.before i j → ω' ∈ t.before i j := by
    rintro ω ω' heq ⟨m, n, hi, hj, hmn⟩
    exact ⟨m, n, hs.first_of_le heq hj hi (by omega), hs.first_of_le heq hj hj le_rfl, hmn⟩
  intro ω ω' heq
  exact ⟨aux ω ω' heq, aux ω' ω fun v hv => (heq v hv).symm⟩

end Trace

/-- An adaptive exploration. Its state can include the current triangle and
entry edge, the entire revealed history, or a terminal state. The next state
only receives the colors of the queried vertices. Triggers are tested on entry,
before querying the current triangle. -/
structure Algorithm (V : Type*) (M : ℕ) (σ : Type*) where
  start : σ
  query : σ → Finset V
  advance : (s : σ) → (↥(query s) → Bool) → σ
  trigger : Fin M → σ → Prop

namespace Algorithm

variable {σ : Type*} (a : Algorithm V M σ)

def run (ω : V → Bool) : ℕ → σ
  | 0 => a.start
  | n + 1 =>
    let s := run ω n
    a.advance s (fun v => ω v.val)

def trace : Trace V M where
  visit j n := {ω | a.trigger j (a.run ω n)}

/-- Replay a run as long as a block has not yet been triggered. -/
theorem run_eq [DecidableEq V] {D : Finset V} {S : Fin M → Finset V}
    (hquery : ∀ s, a.query s ⊆ D)
    (havoid : ∀ j s, ¬a.trigger j s → Disjoint (a.query s) (S j))
    {j : Fin M} {ω ω' : V → Bool} (heq : Agree (D \ S j) ω ω') (n : ℕ)
    (hn : ∀ k < n, ¬a.trigger j (a.run ω k)) : a.run ω n = a.run ω' n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hdis := havoid j (a.run ω k) (hn k (Nat.lt_succ_self k))
    rw [run, run, ← ih (fun m hm => hn m (Nat.lt_succ_of_lt hm))]
    apply congrArg (a.advance (a.run ω k))
    funext v
    exact heq v.val (Finset.mem_sdiff.mpr
      ⟨hquery _ v.property, Finset.disjoint_left.mp hdis v.property⟩)

/-- The local geometric check is only needed for queries before a trigger.
The query at a triggering step may even reveal the entire block. -/
theorem stopped [DecidableEq V] {D : Finset V} {S : Fin M → Finset V}
    (hquery : ∀ s, a.query s ⊆ D)
    (havoid : ∀ j s, ¬a.trigger j s → Disjoint (a.query s) (S j)) :
    a.trace.Stopped D S := by
  intro j ω ω' n heq hn i k hk
  change a.trigger i (a.run ω k) ↔ a.trigger i (a.run ω' k)
  rw [a.run_eq hquery havoid heq k (fun m hm => hn.2 m (hm.trans_le hk))]

end Algorithm

/-! ## Finite Bernoulli expectations -/

variable [DecidableEq V] {D B : Finset V} {S : Fin M → Finset V}
  {t : Trace V M} {C : Fin M → (V → Bool) → ℝ} {X : (V → Bool) → ℝ}

/-- Product factorization on one protected block and its complement in `D`.
Both factors on the right are expectations on the original probability space. -/
theorem block_factor (p : unitInterval) (hB : B ⊆ D)
    {f g : (V → Bool) → ℝ} (hf : Supported B f) (hg : Supported (D \ B) g) :
    finBoolExp p D (fun ω => f ω * g ω) = finBoolExp p D f * finBoolExp p D g := by
  have h := finBoolExp_mul_of_disjoint p Finset.sdiff_disjoint.symm f g hf hg
  rw [Finset.union_sdiff_of_subset hB] at h
  rw [finBoolExp_subset p hB f hf, finBoolExp_subset p Finset.sdiff_subset g hg]
  exact h

/-- Fair bits center every local observable odd under color exchange. The
extension by white off `D` need not commute with the global flip. -/
theorem fair_centered {f : (V → Bool) → ℝ} (hB : B ⊆ D)
    (hf : Supported B f) (hodd : ∀ ω, f (flipConfig ω) = -f ω) :
    finBoolExp halfParam D f = 0 := by
  rw [finBoolExp_subset halfParam hB f hf]
  let e : (B → Bool) ≃ (B → Bool) :=
    { toFun := fun b v => !b v
      invFun := fun b v => !b v
      left_inv := fun b => by ext v; simp
      right_inv := fun b => by ext v; simp }
  have h : finBoolExp halfParam B f = -(finBoolExp halfParam B f) := by
    unfold finBoolExp
    conv_lhs => rw [← Equiv.sum_comp e]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hw : (∏ v : B, bitWeight halfParam (e b v)) = ∏ v : B, bitWeight halfParam (b v) := by
      refine Finset.prod_congr rfl fun v _ => ?_
      cases b v <;> simp [e, bitWeight, halfParam] <;> norm_num
    have he : f (extendFalse B (e b)) = f (flipConfig (extendFalse B b)) := by
      apply hf
      intro v hv
      simp [e, extendFalse, flipConfig, hv]
    rw [hw, he, hodd, mul_neg]
  linarith

/-- Finite linearity across a family of observables. -/
theorem exp_sum (p : unitInterval) (D : Finset V) {ι : Type*} [Fintype ι]
    (f : ι → (V → Bool) → ℝ) :
    finBoolExp p D (fun ω => ∑ i, f i ω) = ∑ i, finBoolExp p D (f i) := by
  simp only [finBoolExp, Finset.mul_sum]
  exact Finset.sum_comm

/-- Cauchy–Schwarz for a sign against any observable, by expanding a
nonnegative square. No independence involving `X` is used. -/
theorem sign_cauchy_schwarz (p : unitInterval) (D : Finset V)
    (hX : ∀ ω, X ω ^ 2 = 1) (W : (V → Bool) → ℝ) :
    finBoolExp p D (fun ω => X ω * W ω) ^ 2 ≤ finBoolExp p D (fun ω => W ω ^ 2) := by
  let m := finBoolExp p D (fun ω => X ω * W ω)
  have h : 0 ≤ finBoolExp p D (fun ω => W ω ^ 2 + (-2 * m) * (X ω * W ω) + m ^ 2) := by
    apply finBoolExp_nonneg
    intro ω
    have hs := sq_nonneg (W ω - m * X ω)
    rw [sub_sq, mul_pow, hX, mul_one] at hs
    linarith
  rw [finBoolExp_add, finBoolExp_add, finBoolExp_mul_const, finBoolExp_const] at h
  dsimp [m] at h
  linarith

namespace Trace

/-- Indicator of a visit. -/
noncomputable def Y (t : Trace V M) (j : Fin M) (ω : V → Bool) : ℝ :=
  if ω ∈ t.hit j then 1 else 0

/-- The explored observable `C j * Y j`. -/
noncomputable def Z (t : Trace V M) (C : Fin M → (V → Bool) → ℝ) (j : Fin M)
    (ω : V → Bool) : ℝ := C j ω * t.Y j ω

/-- On a miss, the exterior colors already determine the crossing sign. -/
def NoHit (t : Trace V M) (D : Finset V) (S : Fin M → Finset V)
    (X : (V → Bool) → ℝ) : Prop :=
  ∀ j ω ω', Agree (D \ S j) ω ω' → ω ∉ t.hit j → X ω = X ω'

theorem Stopped.Y_supported (hs : t.Stopped D S) (j : Fin M) :
    Supported (D \ S j) (t.Y j) := by
  intro ω ω' heq
  simp only [Y, hs.hit_depends j ω ω' heq]

theorem Stopped.miss_supported (hs : t.Stopped D S) (hx : t.NoHit D S X) (j : Fin M) :
    Supported (D \ S j) (fun ω => X ω * (1 - t.Y j ω)) := by
  intro ω ω' heq
  dsimp only
  rw [← hs.Y_supported j ω ω' heq]
  by_cases h : ω ∈ t.hit j
  · simp [Y, h]
  · rw [hx j ω ω' heq h]

/-- Vanishing contribution from the event that the interface misses `j`. -/
theorem Stopped.miss_zero (hs : t.Stopped D S) (hx : t.NoHit D S X)
    {j : Fin M} (hj : S j ⊆ D) (hc : Supported (S j) (C j))
    (hzero : finBoolExp halfParam D (C j) = 0) :
    finBoolExp halfParam D (fun ω => X ω * C j ω * (1 - t.Y j ω)) = 0 := by
  have h := block_factor halfParam hj hc (hs.miss_supported hx j)
  rw [hzero, zero_mul] at h
  convert h using 2
  funext ω
  ring

/-- Transfer the raw mixed moment from the circuit sign to the explored sign. -/
theorem Stopped.transfer (hs : t.Stopped D S) (hx : t.NoHit D S X)
    {j : Fin M} (hj : S j ⊆ D) (hc : Supported (S j) (C j))
    (hzero : finBoolExp halfParam D (C j) = 0) :
    finBoolExp halfParam D (fun ω => X ω * C j ω) =
      finBoolExp halfParam D (fun ω => X ω * t.Z C j ω) := by
  have hfun : (fun ω => X ω * C j ω) = (fun ω =>
      X ω * t.Z C j ω + X ω * C j ω * (1 - t.Y j ω)) := by
    funext ω
    unfold Z
    ring
  rw [hfun, finBoolExp_add, hs.miss_zero hx hj hc hzero, add_zero]

theorem Stopped.Z_centered (hs : t.Stopped D S) {j : Fin M}
    (hj : S j ⊆ D) (hc : Supported (S j) (C j))
    (hzero : finBoolExp halfParam D (C j) = 0) : finBoolExp halfParam D (t.Z C j) = 0 := by
  unfold Z
  rw [block_factor halfParam hj hc (hs.Y_supported j), hzero, zero_mul]

/-- The genuine covariance identity as well, since both observables are centered. -/
theorem Stopped.covariance_transfer (hs : t.Stopped D S) (hx : t.NoHit D S X)
    {j : Fin M} (hj : S j ⊆ D) (hc : Supported (S j) (C j))
    (hzero : finBoolExp halfParam D (C j) = 0) :
    finBoolExp halfParam D (fun ω => X ω * C j ω) -
        finBoolExp halfParam D X * finBoolExp halfParam D (C j) =
      finBoolExp halfParam D (fun ω => X ω * t.Z C j ω) -
        finBoolExp halfParam D X * finBoolExp halfParam D (t.Z C j) := by
  rw [hs.transfer hx hj hc hzero, hs.Z_centered hj hc hzero, hzero]

/-- On the piece where `i` is first, its sign together with the order event
is determined by the colors outside `S j`. -/
theorem Stopped.earlier_supported (hs : t.Stopped D S) {i j : Fin M}
    (hi : S i ⊆ D) (hdis : Disjoint (S i) (S j)) (hc : Supported (S i) (C i)) :
    Supported (D \ S j) (fun ω => if ω ∈ t.before i j then C i ω else 0) := by
  intro ω ω' heq
  have he := hc ω ω' fun v hv =>
    heq v (Finset.mem_sdiff.mpr ⟨hi hv, Finset.disjoint_left.mp hdis hv⟩)
  simp only [hs.before_depends i j ω ω' heq, he]

theorem Stopped.ordered_zero (hs : t.Stopped D S) {i j : Fin M}
    (hi : S i ⊆ D) (hj : S j ⊆ D) (hdis : Disjoint (S i) (S j))
    (hci : Supported (S i) (C i)) (hcj : Supported (S j) (C j))
    (hzero : finBoolExp halfParam D (C j) = 0) :
    finBoolExp halfParam D
      (fun ω => C j ω * (if ω ∈ t.before i j then C i ω else 0)) = 0 := by
  rw [block_factor halfParam hj hcj (hs.earlier_supported hi hdis hci), hzero, zero_mul]

omit [DecidableEq V] in
theorem pair_split (t : Trace V M) (C : Fin M → (V → Bool) → ℝ)
    {i j : Fin M} (hij : i ≠ j) (ω : V → Bool) :
    t.Z C i ω * t.Z C j ω =
      C j ω * (if ω ∈ t.before i j then C i ω else 0) +
      C i ω * (if ω ∈ t.before j i then C j ω else 0) := by
  by_cases h : ω ∈ t.before i j
  · obtain ⟨hi, hj⟩ := t.before_hits h
    simp [Z, Y, hi, hj, h, t.before_asymm h, mul_comm]
  by_cases h' : ω ∈ t.before j i
  · obtain ⟨hj, hi⟩ := t.before_hits h'
    simp [Z, Y, hi, hj, h, h']
  by_cases hi : ω ∈ t.hit i
  · have hj : ω ∉ t.hit j := fun hj => (t.before_or_before hij hi hj).elim h h'
    simp [Z, Y, hj, h, h']
  · simp [Z, Y, hi, h, h']

/-- Adaptive orthogonality. In the two pieces the independent factor is
different. Neither `Y i` nor `Y j` is required to ignore the other's block. -/
theorem Stopped.orthogonal (hs : t.Stopped D S)
    (hsub : ∀ j, S j ⊆ D) (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hc : ∀ j, Supported (S j) (C j)) (hzero : ∀ j, finBoolExp halfParam D (C j) = 0)
    {i j : Fin M} (hij : i ≠ j) :
    finBoolExp halfParam D (fun ω => t.Z C i ω * t.Z C j ω) = 0 := by
  simp_rw [t.pair_split C hij]
  rw [finBoolExp_add,
    hs.ordered_zero (hsub i) (hsub j) (hdis hij) (hc i) (hc j) (hzero j),
    hs.ordered_zero (hsub j) (hsub i) (hdis hij).symm (hc j) (hc i) (hzero i), zero_add]

/-- Exact diagonal term, using that the hit itself is determined outside the block. -/
theorem Stopped.Z_square (hs : t.Stopped D S) {j : Fin M}
    (hj : S j ⊆ D) (hc : Supported (S j) (C j)) :
    finBoolExp halfParam D (fun ω => t.Z C j ω ^ 2) =
      finBoolExp halfParam D (fun ω => C j ω ^ 2) * finBoolExp halfParam D (t.Y j) := by
  have hsq : Supported (S j) (fun ω => C j ω ^ 2) := by
    intro ω ω' heq
    exact congrArg (· ^ 2) (hc ω ω' heq)
  have hy : ∀ ω, t.Y j ω ^ 2 = t.Y j ω := by
    intro ω
    unfold Y
    split <;> simp
  simp_rw [Z, mul_pow, hy]
  exact block_factor halfParam hj hsq (hs.Y_supported j)

theorem Z_square_le (t : Trace V M) (D : Finset V) {j : Fin M}
    (hb : ∀ ω, |C j ω| ≤ 1) :
    finBoolExp halfParam D (fun ω => t.Z C j ω ^ 2) ≤ finBoolExp halfParam D (t.Y j) := by
  apply finBoolExp_mono
  intro ω
  by_cases h : ω ∈ t.hit j
  · simp only [Z, Y, h, ↓reduceIte, mul_one]
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb ω) 2
  · simp [Z, Y, h]

/-- The square of the sum has precisely the sum of the diagonal moments. -/
theorem Stopped.second_moment (hs : t.Stopped D S)
    (hsub : ∀ j, S j ⊆ D) (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hc : ∀ j, Supported (S j) (C j)) (hzero : ∀ j, finBoolExp halfParam D (C j) = 0) :
    finBoolExp halfParam D (fun ω => (∑ j, t.Z C j ω) ^ 2) =
      ∑ j, finBoolExp halfParam D (fun ω => t.Z C j ω ^ 2) := by
  simp only [sq, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [exp_sum halfParam D (fun i ω => ∑ j, t.Z C i ω * t.Z C j ω)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [exp_sum halfParam D (fun j ω => t.Z C i ω * t.Z C j ω)]
  exact Fintype.sum_eq_single i (fun j hji => hs.orthogonal hsub hdis hc hzero hji.symm)

/-- Step 2 in its unscaled form. Step 1 can be inserted on the left and
arbitrary per-box hit bounds on the right. -/
theorem Stopped.sum_bound (hs : t.Stopped D S) (hx : t.NoHit D S X)
    (hX : ∀ ω, X ω ^ 2 = 1)
    (hsub : ∀ j, S j ⊆ D) (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hc : ∀ j, Supported (S j) (C j)) (hzero : ∀ j, finBoolExp halfParam D (C j) = 0)
    (hb : ∀ j ω, |C j ω| ≤ 1) :
    (∑ j, finBoolExp halfParam D (fun ω => X ω * C j ω)) ^ 2 ≤
      ∑ j, finBoolExp halfParam D (t.Y j) := by
  have hsum : (∑ j, finBoolExp halfParam D (fun ω => X ω * C j ω)) =
      finBoolExp halfParam D (fun ω => X ω * ∑ j, t.Z C j ω) := by
    simp only [Finset.mul_sum]
    rw [exp_sum halfParam D (fun j ω => X ω * t.Z C j ω)]
    exact Finset.sum_congr rfl fun j _ => hs.transfer hx (hsub j) (hc j) (hzero j)
  rw [hsum]
  apply (sign_cauchy_schwarz halfParam D hX (fun ω => ∑ j, t.Z C j ω)).trans
  rw [hs.second_moment hsub hdis hc hzero]
  exact Finset.sum_le_sum fun j _ => t.Z_square_le D (C := C) (hb j)

/-- Step 2 with the constants of `garban_cauchy_schwarz_bound`. All inputs
concerning dependence are deterministic. The only probabilistic inputs are
the individual Step 1 lower bounds and the individual hit bounds. -/
theorem Stopped.four_arm_bound (hs : t.Stopped D S) (hx : t.NoHit D S X)
    (hX : ∀ ω, X ω ^ 2 = 1)
    (hsub : ∀ j, S j ⊆ D) (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hc : ∀ j, Supported (S j) (C j)) (hzero : ∀ j, finBoolExp halfParam D (C j) = 0)
    (hb : ∀ j ω, |C j ω| ≤ 1)
    {α c C₁ cM r R c₁ : ℝ} (hcpos : 0 < c) (hC₁ : 0 < C₁) (hcM : 0 < cM)
    (hr : 0 < r) (hR : 0 < R) (hα : 0 ≤ α)
    (hpack : cM * (R / r) ^ 2 ≤ (M : ℝ))
    (hstep1 : ∀ j, c * α ≤ finBoolExp halfParam D (fun ω => X ω * C j ω))
    (hhit : ∀ j, finBoolExp halfParam D (t.Y j) ≤ C₁ * (r / R) ^ c₁) :
    α ≤ (Real.sqrt C₁ / (c * Real.sqrt cM)) * (r / R) ^ (1 + c₁ / 2) := by
  have hM : 0 < M := Nat.cast_pos.mp ((show 0 < cM * (R / r) ^ 2 by positivity).trans_le hpack)
  refine garban_cauchy_schwarz_bound hM hcpos hC₁ hcM hr hR hα hpack ?_
    (hs.sum_bound hx hX hsub hdis hc hzero hb) ?_
  · simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => hstep1 j
  · simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => hhit j

/-- Identify the finite hit expectation with its probability under the
original infinite product measure. -/
theorem Stopped.hit_probability {T : PeriodicTriangulation} {t : Trace T.V M}
    {D : Finset T.V} {S : Fin M → Finset T.V} (hs : t.Stopped D S) (j : Fin M) :
    finBoolExp halfParam D (t.Y j) = T.critMeasure.real (t.hit j) := by
  have hd : DependsOnFinset (t.hit j) D := fun ω ω' heq =>
    hs.hit_depends j ω ω' fun v hv => heq v (Finset.mem_sdiff.mp hv).1
  rw [critMeasure, percMeasure, infinitePi_bernoulli_real_eq_finBoolProb _ D _ hd,
    finBoolProb_eq_finBoolExp]
  rfl

end Trace

/-! ## The paper's crossing and circuit signs -/

/-- Keep the indicator abstract in the event. This gives the same finite
summands as the exclusive circuit indicators in Step 1. -/
noncomputable def eventValue (A : Set (V → Bool)) (ω : V → Bool) : ℝ :=
  if ω ∈ A then 1 else 0

/-- The crossing sign `2 𝟙_H - 1`. -/
noncomputable def crossingScore (H : Set (V → Bool)) (ω : V → Bool) : ℝ :=
  2 * eventValue H ω - 1

omit [DecidableEq V] in
theorem crossingScore_sq (H : Set (V → Bool)) (ω : V → Bool) : crossingScore H ω ^ 2 = 1 := by
  by_cases h : ω ∈ H <;> norm_num [crossingScore, eventValue, h]

/-- The black-only minus white-only sign, with both and neither contributing
zero. `A` is the black circuit event, so its color flip is the white event. -/
noncomputable def circuitScore (A : Set (V → Bool)) (ω : V → Bool) : ℝ :=
  eventValue (A \ (flipConfig ⁻¹' A)) ω - eventValue ((flipConfig ⁻¹' A) \ A) ω

omit [DecidableEq V] in
theorem circuitScore_supported {A : Set (V → Bool)} (hA : DependsOnFinset A B) :
    Supported B (circuitScore A) := by
  intro ω ω' heq
  have hflip := hA (flipConfig ω) (flipConfig ω') fun v hv => by simp [flipConfig, heq v hv]
  simp only [circuitScore, eventValue, Set.mem_sdiff, Set.mem_preimage, hA ω ω' heq, hflip]

omit [DecidableEq V] in
theorem circuitScore_odd (A : Set (V → Bool)) (ω : V → Bool) :
    circuitScore A (flipConfig ω) = -circuitScore A ω := by
  have hinv : flipConfig (flipConfig ω) = ω := by funext v; simp [flipConfig]
  simp only [circuitScore, eventValue, Set.mem_sdiff, Set.mem_preimage, hinv, neg_sub]

omit [DecidableEq V] in
theorem circuitScore_abs (A : Set (V → Bool)) (ω : V → Bool) :
    |circuitScore A ω| ≤ 1 := by
  unfold circuitScore eventValue
  split_ifs <;> norm_num

/-- Recolor a whole box while preserving its exterior. -/
def paint (Q : Finset V) (b : Bool) (ω : V → Bool) : V → Bool :=
  fun v => if v ∈ Q then b else ω v

/-- Full box pivotality as defined in Proposition 2.18. -/
def boxPivotal (Q : Finset V) (H : Set (V → Bool)) : Set (V → Bool) :=
  {ω | paint Q true ω ∈ H ∧ paint Q false ω ∉ H}

/-- The deterministic implication `Piv j → Y j = 1` suffices for the
no-hit condition, for any increasing crossing event on the disk. -/
theorem Trace.noHit_of_pivotal {H : Set (V → Bool)} {Q : Fin M → Finset V}
    (hmono : ∀ ω ω' : V → Bool, (∀ v ∈ D, ω v ≤ ω' v) → ω ∈ H → ω' ∈ H)
    (hsq : ∀ j, S j ⊆ Q j) (hpiv : ∀ j, boxPivotal (Q j) H ⊆ t.hit j) :
    t.NoHit D S (crossingScore H) := by
  intro j ω ω' heq hmiss
  have hnp : paint (Q j) true ω ∈ H → paint (Q j) false ω ∈ H := by
    intro h
    by_contra hn
    exact hmiss (hpiv j ⟨h, hn⟩)
  have aux : ∀ η : V → Bool, Agree (D \ Q j) ω η → (η ∈ H ↔ paint (Q j) true ω ∈ H) := by
    intro η hag
    constructor
    · apply hmono
      intro v hv
      by_cases h : v ∈ Q j
      · simp [paint, h]
      · simp [paint, h, hag v (Finset.mem_sdiff.mpr ⟨hv, h⟩)]
    · intro h
      apply hmono _ _ _ (hnp h)
      intro v hv
      by_cases h : v ∈ Q j
      · simp [paint, h]
      · simp [paint, h, hag v (Finset.mem_sdiff.mpr ⟨hv, h⟩)]
  have hiff : ω ∈ H ↔ ω' ∈ H :=
    (aux ω (fun _ _ => rfl)).trans (aux ω' fun v hv => by
      obtain ⟨hd, hn⟩ := Finset.mem_sdiff.mp hv
      exact heq v (Finset.mem_sdiff.mpr ⟨hd, fun h => hn (hsq j h)⟩)).symm
  simp only [crossingScore, eventValue, hiff]

/-! ## A concrete exploration of the left black cluster

The abstract result applies to the paper's interface once its local query,
pivotality and arm properties are supplied. Here is a second realization that
proves the stopping, no-hit and hit-to-arm properties for a disk crossing directly.
At round zero test the left arc. At round `n+1` test all neighbors in the
disk of vertices tested and black at round `n`. A trigger occurs on *arrival*
at a protected block, before testing the batch. We allow repeated queries
and use only rounds strictly below the number of vertices of the disk.
-/

namespace Cluster

open SimpleGraph

/-- Black connection inside a disk from `v` to the source arc `L`. -/
def Connected (G : SimpleGraph V) (D L : Finset V) (ω : V → Bool) (v : V) : Prop :=
  ∃ u ∈ L, ∃ w : G.Walk v u, ∀ z ∈ w.support, z ∈ D ∧ ω z = true

/-- The black crossing between the source and target arcs, restricted to `D`. -/
def crossing (G : SimpleGraph V) (D L U : Finset V) : Set (V → Bool) :=
  {ω | ∃ v ∈ U, Connected G D L ω v}

omit [DecidableEq V] in
theorem crossing_mono {G : SimpleGraph V} {L U : Finset V} {ω ω' : V → Bool}
    (hle : ∀ v ∈ D, ω v ≤ ω' v) (h : ω ∈ crossing G D L U) :
    ω' ∈ crossing G D L U := by
  obtain ⟨v, hv, u, hu, w, hw⟩ := h
  refine ⟨v, hv, u, hu, w, fun z hz => ?_⟩
  obtain ⟨hd, hc⟩ := hw z hz
  have h' := hle z hd
  rw [hc] at h'
  exact ⟨hd, le_antisymm (by cases ω' z <;> decide) h'⟩

omit [DecidableEq V] in
theorem crossing_depends (G : SimpleGraph V) (D L U : Finset V) :
    DependsOnFinset (crossing G D L U) D := by
  intro ω ω' heq
  exact ⟨crossing_mono (fun v hv => (heq v hv).le), crossing_mono (fun v hv => (heq v hv).ge)⟩

omit [DecidableEq V] in
theorem crossing_isUpperSet (G : SimpleGraph V) (D L U : Finset V) :
    IsUpperSet (crossing G D L U) :=
  fun _ _ h => crossing_mono fun v _ => h v

/-- The state is the current batch. Query only vertices of the disk. -/
noncomputable def search (G : SimpleGraph V) (D L : Finset V) (S : Fin M → Finset V) :
    Algorithm V M (Finset V) where
  start := D ∩ L
  query s := s ∩ D
  advance s b := D.filter fun v => ∃ u : ↥(s ∩ D), G.Adj v u.val ∧ b u = true
  trigger j s := ∃ v ∈ s, v ∈ S j

/-- Truncate after `D.card` batches. -/
noncomputable def trace (G : SimpleGraph V) (D L : Finset V) (S : Fin M → Finset V) :
    Trace V M where
  visit j n := {ω | n < D.card ∧ ω ∈ (search G D L S).trace.visit j n}

variable {G : SimpleGraph V} {L U : Finset V} {ω ω' : V → Bool} {v u : V}

theorem run_eq {j : Fin M} (heq : Agree (D \ S j) ω ω')
    {n : ℕ} (hn : n < D.card) (h : ∀ k < n, ω ∉ (trace G D L S).visit j k) :
    (search G D L S).run ω n = (search G D L S).run ω' n := by
  refine (search G D L S).run_eq (fun _ => Finset.inter_subset_right) ?_ heq n ?_
  · intro i s hi
    exact Finset.disjoint_left.mpr fun v hv hvS => hi ⟨v, (Finset.mem_inter.mp hv).1, hvS⟩
  · exact fun k hk ht => h k hk ⟨hk.trans hn, ht⟩

theorem stopped (G : SimpleGraph V) (D L : Finset V) (S : Fin M → Finset V) :
    (trace G D L S).Stopped D S := by
  intro j ω ω' n heq hn i k hk
  have he := run_eq (G := G) (L := L) heq (hk.trans_lt hn.1.1)
    (fun m hm => hn.2 m (hm.trans_le hk))
  change (k < D.card ∧ (search G D L S).trigger i ((search G D L S).run ω k)) ↔
    (k < D.card ∧ (search G D L S).trigger i ((search G D L S).run ω' k))
  rw [he]

theorem mem_succ {n : ℕ} :
    v ∈ (search G D L S).run ω (n + 1) ↔
      v ∈ D ∧ ∃ u ∈ (search G D L S).run ω n, u ∈ D ∧ G.Adj v u ∧ ω u = true := by
  rw [Algorithm.run]
  simp only [search, Finset.mem_filter, Subtype.exists, Finset.mem_inter]
  constructor
  · rintro ⟨hd, z, ⟨hz, hzd⟩, ha, hc⟩
    exact ⟨hd, z, hz, hzd, ha, hc⟩
  · rintro ⟨hd, z, hz, hzd, ha, hc⟩
    exact ⟨hd, z, ⟨hz, hzd⟩, ha, hc⟩

/-- A black vertex in a queried batch has a black walk back to the left arc. -/
theorem connected_of_mem {n : ℕ} (hv : v ∈ (search G D L S).run ω n)
    (hb : ω v = true) : Connected G D L ω v := by
  induction n generalizing v with
  | zero =>
    obtain ⟨hd, hl⟩ := Finset.mem_inter.mp hv
    exact ⟨v, hl, Walk.nil, by simpa using And.intro hd hb⟩
  | succ n ih =>
    obtain ⟨hd, z, hz, _, ha, hc⟩ := mem_succ.mp hv
    obtain ⟨u, hu, w, hw⟩ := ih hz hc
    refine ⟨u, hu, w.cons ha, fun y hy => ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨hd, hb⟩
    · exact hw y hy

/-- Every black walk from the source is followed, in parallel with the others. -/
theorem mem_of_walk (S : Fin M → Finset V) (w : G.Walk v u) (hu : u ∈ L)
    (hw : ∀ z ∈ w.support, z ∈ D ∧ ω z = true) :
    v ∈ (search G D L S).run ω w.length := by
  induction w with
  | nil =>
    exact Finset.mem_inter.mpr ⟨(hw _ (by simp)).1, hu⟩
  | @cons a b c hab w ih =>
    have hwb : ∀ z ∈ w.support, z ∈ D ∧ ω z = true :=
      fun z hz => hw z (by simp [hz])
    obtain ⟨hd, hc⟩ := hwb b (by simp)
    rw [Walk.length_cons, mem_succ]
    exact ⟨(hw a (by simp)).1, b, ih hu hwb, hd, hab, hc⟩

/-- Loop erasure shows that the finite time cutoff suffices to decide connectivity. -/
theorem connected_iff (S : Fin M → Finset V) :
    Connected G D L ω v ↔
      ∃ n < D.card, v ∈ (search G D L S).run ω n ∧ ω v = true := by
  constructor
  · rintro ⟨u, hu, w, hw⟩
    have hw' : ∀ z ∈ w.bypass.support, z ∈ D ∧ ω z = true :=
      fun z hz => hw z (w.support_bypass_subset_support hz)
    have hsub : w.bypass.support.toFinset ⊆ D :=
      fun z hz => (hw' z (List.mem_toFinset.mp hz)).1
    have hlen := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup w.bypass_isPath.support_nodup, Walk.length_support] at hlen
    exact ⟨w.bypass.length, hlen, mem_of_walk S w.bypass hu hw', (hw v (by simp)).2⟩
  · rintro ⟨_, _, hv, hc⟩
    exact connected_of_mem hv hc

/-- A miss leaves the crossing determined, with no topological assumption. -/
theorem noHit (G : SimpleGraph V) (D L U : Finset V) (S : Fin M → Finset V) :
    (trace G D L S).NoHit D S (crossingScore (crossing G D L U)) := by
  intro j ω ω' heq hmiss
  have he : ∀ n < D.card, (search G D L S).run ω n = (search G D L S).run ω' n :=
    fun _ hn => run_eq heq hn fun k _ hk => hmiss ⟨k, hk⟩
  have hcon : ∀ v, Connected G D L ω v ↔ Connected G D L ω' v := by
    intro v
    rw [connected_iff S, connected_iff S]
    refine exists_congr fun n => and_congr_right fun hn => ?_
    rw [← he n hn]
    refine and_congr_right fun hv => ?_
    have hd : v ∈ D := by
      cases n with
      | zero => exact (Finset.mem_inter.mp hv).1
      | succ n => exact (mem_succ.mp hv).1
    have hns : v ∉ S j := fun h => hmiss ⟨n, hn, v, hv, h⟩
    rw [heq v (Finset.mem_sdiff.mpr ⟨hd, hns⟩)]
  have hiff : ω ∈ crossing G D L U ↔ ω' ∈ crossing G D L U :=
    exists_congr fun v => and_congr_right fun _ => hcon v
  simp only [crossingScore, eventValue, hiff]

/-- The queried vertex need not be black. Its predecessor is black, is within
one edge of the protected block, and is joined to the source by a black walk. -/
theorem hit_neighbor {j : Fin M} (hsep : Disjoint L (S j))
    (h : ω ∈ (trace G D L S).hit j) :
    ∃ z ∈ S j, ∃ v, G.Adj v z ∧ Connected G D L ω v := by
  obtain ⟨n, _, z, hz, hs⟩ := h
  cases n with
  | zero => exact False.elim (Finset.disjoint_left.mp hsep (Finset.mem_inter.mp hz).2 hs)
  | succ n =>
    obtain ⟨_, v, hv, _, ha, hc⟩ := mem_succ.mp hz
    exact ⟨z, hs, v, ha.symm, connected_of_mem hv hc⟩

end Cluster

open MeasureTheory

section Periodic

variable {T : PeriodicTriangulation} {D L U : Finset T.V} {S : Fin M → Finset T.V}
  {r R : ℝ}

/-- At any center, the measure in the definition of `alphaArm` is bounded
by the supremum, using the probability bound for boundedness. -/
theorem arm_le_alpha {k : ℕ} (word : Fin k → Bool) (x : ℂ) (hrR : r < R) :
    T.critMeasure.real (armEvent T word x r R) ≤ alphaArm T halfParam word r R := by
  have : IsProbabilityMeasure (T.percMeasure halfParam) := by
    unfold percMeasure
    infer_instance
  have hb : BddAbove (Set.range fun y : ℂ =>
      (T.percMeasure halfParam).real (armEvent T word y r R)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  simp only [alphaArm, not_le.mpr hrR, ↓reduceIte]
  exact le_ciSup hb x

/-- Apply this also to any interface with the paper's hit-to-arm inclusion. -/
theorem Trace.Stopped.Y_le_one_arm {t : Trace T.V M} (hs : t.Stopped D S)
    {j : Fin M} {x : ℂ} (hrR : r < R)
    (harm : t.hit j ⊆ armEvent T (fun _ : Fin 1 => true) x r R) :
    finBoolExp halfParam D (t.Y j) ≤ alphaArm T halfParam (fun _ : Fin 1 => true) r R := by
  have : IsProbabilityMeasure T.critMeasure := by
    unfold critMeasure percMeasure
    infer_instance
  rw [hs.hit_probability (T := T)]
  exact (measureReal_mono harm).trans (arm_le_alpha _ x hrR)

namespace Cluster

/-- Trim the discovered black walk to the one-arm event. The only
geometric checks are the distances of the block and the source to the center. -/
theorem hit_subset_arm {j : Fin M} {x : ℂ} (hrR : r < R)
    (hnear : ∀ z ∈ S j, ‖T.pos z - x‖ + T.dMax < r)
    (hfar : ∀ u ∈ L, R ≤ ‖T.pos u - x‖) :
    (trace T.G D L S).hit j ⊆ armEvent T (fun _ : Fin 1 => true) x r R := by
  have hsep : Disjoint L (S j) := by
    refine Finset.disjoint_left.mpr fun z hl hs => ?_
    linarith [hnear z hs, hfar z hl, T.dMax_nonneg]
  intro ω h
  obtain ⟨z, hz, v, ha, u, hu, w, hw⟩ := hit_neighbor hsep h
  have hv : ‖T.pos v - x‖ < r := by
    have htri := norm_add_le (T.pos v - T.pos z) (T.pos z - x)
    rw [sub_add_sub_cancel] at htri
    linarith [T.edge_dist_le_dMax ha, hnear z hz]
  obtain ⟨l, hl⟩ := exists_arm_of_monochromatic_walk T Set.univ true x hrR ω w
    (fun y hy => ⟨(hw y hy).2, Set.mem_univ _⟩) hv (hfar u hu)
  refine ⟨fun _ => l, 0, fun _ => hl, ?_, ?_⟩
  · exact fun i j hne => False.elim (hne (Subsingleton.elim i j))
  · intro i j hlt
    exact False.elim (by omega)

/-- Proposition 2.14(1) at scales `r, R/4` gives the required bound for
each hit. The factor `4 ^ c₁` is included explicitly. -/
theorem hit_bound {j : Fin M} {x : ℂ} {C₁ c₁ : ℝ} (hr : 0 < r) (hrR : r < R / 4)
    (hnear : ∀ z ∈ S j, ‖T.pos z - x‖ + T.dMax < r)
    (hfar : ∀ u ∈ L, R / 4 ≤ ‖T.pos u - x‖)
    (hone : alphaArm T halfParam (fun _ : Fin 1 => true) r (R / 4) ≤ C₁ * (r / (R / 4)) ^ c₁) :
    finBoolExp halfParam D ((trace T.G D L S).Y j) ≤
      (C₁ * 4 ^ c₁) * (r / R) ^ c₁ := by
  have hR : 0 < R := by linarith
  have hratio : r / (R / 4) = 4 * (r / R) := by ring
  rw [hratio, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity), ← mul_assoc] at hone
  exact ((stopped T.G D L S).Y_le_one_arm hrR (hit_subset_arm hrR hnear hfar)).trans hone

/-- The resulting estimate for the actual alternating four-arm probability.
No stochastic input concerning the exploration, pairwise correlations, or
Cauchy–Schwarz is assumed. The crossing is in the finite induced disk `D`,
from `L` to `U`. `hstep1` is exactly the per-box Step 1 lower bound.
The local scores may be any bounded color-antisymmetric observables. -/
theorem four_arm_bound {C : Fin M → (T.V → Bool) → ℝ}
    {x : Fin M → ℂ} {c C₁ cM c₁ : ℝ}
    (hcpos : 0 < c) (hC₁ : 0 < C₁) (hcM : 0 < cM)
    (hr : 0 < r) (hrR : r < R / 4) (hpack : cM * (R / r) ^ 2 ≤ (M : ℝ))
    (hsub : ∀ j, S j ⊆ D) (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hnear : ∀ j, ∀ z ∈ S j, ‖T.pos z - x j‖ + T.dMax < r)
    (hfar : ∀ j, ∀ u ∈ L, R / 4 ≤ ‖T.pos u - x j‖)
    (hc : ∀ j, Supported (S j) (C j)) (hodd : ∀ j ω, C j (flipConfig ω) = -C j ω)
    (hb : ∀ j ω, |C j ω| ≤ 1)
    (hstep1 : ∀ j, c * alphaArm T halfParam word4Alt r R ≤
      finBoolExp halfParam D (fun ω => crossingScore (crossing T.G D L U) ω * C j ω))
    (hone : alphaArm T halfParam (fun _ : Fin 1 => true) r (R / 4) ≤ C₁ * (r / (R / 4)) ^ c₁) :
    alphaArm T halfParam word4Alt r R ≤
      (Real.sqrt (C₁ * 4 ^ c₁) / (c * Real.sqrt cM)) * (r / R) ^ (1 + c₁ / 2) := by
  have hα : 0 ≤ alphaArm T halfParam word4Alt r R :=
    measureReal_nonneg.trans (arm_le_alpha word4Alt 0 (by linarith : r < R))
  exact (stopped T.G D L S).four_arm_bound (noHit T.G D L U S) (crossingScore_sq _)
    hsub hdis hc (fun j => fair_centered (hsub j) (hc j) (hodd j)) hb hcpos
    (by positivity : 0 < C₁ * 4 ^ c₁) hcM hr (by linarith) hα hpack hstep1
    (fun j => hit_bound hr hrR (hnear j) (hfar j) hone)

end Cluster

/-! ## The square packing at one scale

Use the grid from the lower left corner of the central third. Restrict the
protected squares to the finite disk. Neither the disk nor its boundary arcs
are assumed to be a particular combinatorial completion.
-/

namespace Grid

/-- Number of squares along one side. -/
noncomputable def width (r R : ℝ) : ℕ := ⌊R / (3 * r)⌋₊

/-- Number of boxes in the packing. -/
noncomputable def size (r R : ℝ) : ℕ := width r R * width r R

noncomputable def coord (r R : ℝ) (i : ℕ) : ℝ :=
  -R / 6 + (i + 1 / 2 : ℝ) * r

noncomputable def center (r R : ℝ) (j : Fin (size r R)) : ℂ :=
  let ij : Fin (width r R) × Fin (width r R) := finProdFinEquiv.symm j
  ⟨coord r R ij.1.val, coord r R ij.2.val⟩

/-- Vertices of the protected square of side `(1-δ)r` in the disk. -/
noncomputable def block (T : PeriodicTriangulation) (D : Finset T.V)
    (r R δ : ℝ) (j : Fin (size r R)) : Finset T.V :=
  D.filter fun z => |(T.pos z - center r R j).re| ≤ (1 - δ) * r / 2 ∧
    |(T.pos z - center r R j).im| ≤ (1 - δ) * r / 2

theorem packing (hr : 0 < r) (hR : 6 * r ≤ R) :
    1 / 36 * (R / r) ^ 2 ≤ (size r R : ℝ) := by
  have hrat : R / (3 * r) = R / r / 3 := by ring
  have hge : 6 ≤ R / r := (le_div_iff₀ hr).mpr hR
  have hfloor : R / (3 * r) < (width r R : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  rw [hrat] at hfloor
  have hle : R / r / 6 ≤ (width r R : ℝ) := by linarith
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ R / r / 6) hle 2
  rw [size, Nat.cast_mul]
  linarith

variable {δ : ℝ}

private theorem coord_unique (hr : 0 < r) (hδ : 0 < δ) {a b : ℕ} {y : ℝ}
    (ha : |y - coord r R a| ≤ (1 - δ) * r / 2)
    (hb : |y - coord r R b| ≤ (1 - δ) * r / 2) : a = b := by
  have sep : ∀ i k : ℕ, i < k → coord r R i + r ≤ coord r R k := by
    intro i k hik
    have hik' : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hik
    unfold coord
    linarith [mul_le_mul_of_nonneg_right hik' hr.le]
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  rcases lt_trichotomy a b with h | h | h
  · linarith [sep a b h, mul_pos hδ hr]
  · exact h
  · linarith [sep b a h, mul_pos hδ hr]

theorem disjoint (T : PeriodicTriangulation) (D : Finset T.V)
    (hr : 0 < r) (hδ : 0 < δ) :
    Pairwise fun i j => Disjoint (block T D r R δ i) (block T D r R δ j) := by
  intro i j hij
  refine Finset.disjoint_left.mpr fun z hi hj => hij ?_
  let e : Fin (size r R) ≃ Fin (width r R) × Fin (width r R) := finProdFinEquiv.symm
  apply e.injective
  obtain ⟨hi₁, hi₂⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨hj₁, hj₂⟩ := (Finset.mem_filter.mp hj).2
  simp only [Complex.sub_re, Complex.sub_im, center] at hi₁ hi₂ hj₁ hj₂
  exact Prod.ext (Fin.ext (coord_unique hr hδ hi₁ hj₁)) (Fin.ext (coord_unique hr hδ hi₂ hj₂))

theorem near (hr : 0 < r) (hδ : 0 < δ) (hmesh : 20 * T.dMax ≤ r)
    (j : Fin (size r R)) (z : T.V) (hz : z ∈ block T D r R δ j) :
    ‖T.pos z - center r R j‖ + T.dMax < r := by
  obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hz).2
  have hhalf : (1 - δ) * r / 2 ≤ r / 2 := by linarith [mul_pos hδ hr]
  have ha' := pow_le_pow_left₀ (abs_nonneg _) (ha.trans hhalf) 2
  have hb' := pow_le_pow_left₀ (abs_nonneg _) (hb.trans hhalf) 2
  rw [sq_abs] at ha' hb'
  have hsq : ‖T.pos z - center r R j‖ ^ 2 ≤ r ^ 2 / 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    linarith
  have hlt : ‖T.pos z - center r R j‖ < 3 * r / 4 := by
    by_contra! h
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 3 * r / 4) h 2]
  linarith

/-- Only the horizontal location of the left arc is needed. -/
theorem far (hr : 0 < r) (hR : 6 * r ≤ R) (hmesh : 20 * T.dMax ≤ r)
    (hleft : ∀ u ∈ L, (T.pos u).re ≤ -R / 2 + 2 * T.dMax)
    (j : Fin (size r R)) (u : T.V) (hu : u ∈ L) :
    R / 4 ≤ ‖T.pos u - center r R j‖ := by
  have hc : -R / 6 ≤ (center r R j).re := by
    change -R / 6 ≤ coord r R _
    unfold coord
    exact le_add_of_nonneg_right (by positivity)
  apply le_trans _ (Complex.abs_re_le_norm _)
  rw [Complex.sub_re]
  exact le_trans (by linarith [hleft u hu]) (neg_le_abs _)

/-- Proposition 2.18, Step 2 on the grid of the central third. The two
probability estimates to supply are Step 1 for each black circuit event
`A j` and Proposition 2.14(1) for one black arm at scales `r` and `R / 4`.
The exponent gain is half the one-arm exponent. -/
theorem four_arm_bound {A : Fin (size r R) → Set (T.V → Bool)} {c C₁ c₁ : ℝ}
    (hc : 0 < c) (hC₁ : 0 < C₁)
    (hr : 0 < r) (hR : 6 * r ≤ R) (hδ : 0 < δ) (hmesh : 20 * T.dMax ≤ r)
    (hleft : ∀ u ∈ L, (T.pos u).re ≤ -R / 2 + 2 * T.dMax)
    (hA : ∀ j, DependsOnFinset (A j) (block T D r R δ j))
    (hstep1 : ∀ j, c * alphaArm T halfParam word4Alt r R ≤
      finBoolExp halfParam D (fun ω =>
        crossingScore (Cluster.crossing T.G D L U) ω * circuitScore (A j) ω))
    (hone : alphaArm T halfParam (fun _ : Fin 1 => true) r (R / 4) ≤ C₁ * (r / (R / 4)) ^ c₁) :
    alphaArm T halfParam word4Alt r R ≤
      (Real.sqrt (C₁ * 4 ^ c₁) / (c * Real.sqrt (1 / 36))) * (r / R) ^ (1 + c₁ / 2) := by
  exact Cluster.four_arm_bound (C := fun j => circuitScore (A j)) (x := center r R)
    (S := block T D r R δ) hc hC₁ (by norm_num : (0 : ℝ) < 1 / 36)
    hr (by linarith) (packing hr hR) (fun _ => Finset.filter_subset _ _)
    (disjoint T D hr hδ) (near hr hδ hmesh) (far hr hR hmesh hleft)
    (fun j => circuitScore_supported (hA j)) (fun j => circuitScore_odd (A j))
    (fun j => circuitScore_abs (A j)) hstep1 hone

end Grid

end Periodic

end PercolationRSW.Garban
