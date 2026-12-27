-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ArmCorridors
public import PercolationRSW.HalfBarrierBuild
public import PercolationRSW.HalfBarrierHit
public import PercolationRSW.OneArmJoin
public import Mathlib.Topology.Connected.PathConnected

@[expose] public section

/-!
# Many disjoint crossings (Proposition 2.16, Step 5b)

A path certifies a one-crossing event on its own vertices. Iterating Reimer
gives a product for prescribed colors. For a free choice of colors, select
a monochromatic subfamily before taking the union over the two colors.
-/

namespace PercolationRSW.ReimerArms

open MeasureTheory ProbabilityTheory PeriodicTriangulation Annular

variable {T : PeriodicTriangulation} {p : unitInterval} {j : ℕ}

local instance (T : PeriodicTriangulation) (p : unitInterval) :
    IsProbabilityMeasure (T.percMeasure p) := by
  unfold percMeasure
  infer_instance

section Iteration

variable {V : Type*}

/-- Right-associated disjoint occurrence, with the sure event at length zero. -/
def iter : {n : ℕ} → (Fin n → Set (V → Bool)) → Set (V → Bool)
  | 0, _ => Set.univ
  | _ + 1, E => disjointOccur (E 0) (iter fun i => E i.succ)

theorem depends_iter {E : Fin j → Set (V → Bool)} {S : Finset V}
    (h : ∀ i, DependsOnFinset (E i) S) :
    DependsOnFinset (iter E) S := by
  classical
  induction j with
  | zero => simp [iter, DependsOnFinset]
  | succ j ih =>
    rw [iter]
    exact dependsOnFinset_disjointOccur (h 0) (ih fun i => h i.succ)

/-- The union of the remaining certificates witnesses the entire remaining
iteration, including after arbitrary recolorings outside that union. -/
theorem mem_iter {E : Fin j → Set (V → Bool)} {ω : V → Bool}
    (K : Fin j → Finset V) (hd : Pairwise (fun i k => Disjoint (K i) (K k)))
    (hc : ∀ i σ, (∀ v ∈ K i, σ v = ω v) → σ ∈ E i) :
    ω ∈ iter E := by
  classical
  induction j generalizing ω with
  | zero => exact Set.mem_univ _
  | succ j ih =>
    rw [iter]
    refine ⟨K 0, Finset.univ.biUnion (fun i : Fin j => K i.succ), ?_, hc 0, ?_⟩
    · refine Finset.disjoint_left.mpr ?_
      intro v h0 hv
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hv
      exact Finset.disjoint_left.mp (hd (Fin.succ_ne_zero i).symm) h0 hi
    · intro σ he
      refine ih (fun i => K i.succ) (fun i k h => hd (Fin.succ_injective _ |>.ne h)) ?_
      intro i τ ht
      exact hc i.succ τ fun v hv =>
        (ht v hv).trans (he v (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩))

theorem iter_le (hReimer : ReimerInequality T p) {E : Fin j → Event T} {S : Finset T.V}
    (h : ∀ i, DependsOnFinset (E i) S) :
    (T.percMeasure p).real (iter E) ≤ ∏ i, (T.percMeasure p).real (E i) := by
  induction j with
  | zero => simp [iter, probReal_univ]
  | succ j ih =>
    rw [iter, Fin.prod_univ_succ]
    have ht : ∀ i : Fin j, DependsOnFinset (E i.succ) S := fun i => h i.succ
    exact (hReimer _ _ S (h 0) (depends_iter ht)).trans
      (mul_le_mul_of_nonneg_left (ih ht) measureReal_nonneg)

/-- At least j disjoint paths. The colors and lists may depend on the configuration. -/
def manyPaths (P : Bool → (V → Bool) → List V → Prop) (j : ℕ) : Set (V → Bool) :=
  {ω | ∃ (word : Fin j → Bool) (a : Fin j → List V),
    (∀ i, P (word i) ω (a i)) ∧ (∀ i k, i ≠ k → ∀ v ∈ a i, v ∉ a k)}

theorem depends_manyPaths {P : Bool → (V → Bool) → List V → Prop} {S : Finset V}
    (h : ∀ c ω l, P c ω l → ∀ σ, (∀ v ∈ S, σ v = ω v) → P c σ l) :
    DependsOnFinset (manyPaths P j) S := by
  have imp : ∀ ω σ, (∀ v ∈ S, σ v = ω v) → ω ∈ manyPaths P j → σ ∈ manyPaths P j := by
    rintro ω σ he ⟨word, a, ha, hd⟩
    exact ⟨word, a, fun i => h _ _ _ (ha i) _ he, hd⟩
  exact fun ω σ he => ⟨imp ω σ fun v hv => (he v hv).symm, imp σ ω he⟩

/-- Pigeonhole, retaining the actual indices so that disjointness is inherited. -/
theorem majority (word : Fin j → Bool) :
    ∃ (c : Bool) (e : Fin ((j + 1) / 2) ↪ Fin j), ∀ i, word (e i) = c := by
  classical
  let A (c : Bool) := Finset.univ.filter (fun i => word i = c)
  have hsum : (A true).card + (A false).card = j := by
    simpa [A] using Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun i : Fin j => word i = true)
  have h : ∃ c, (j + 1) / 2 ≤ (A c).card := by
    by_cases ht : (j + 1) / 2 ≤ (A true).card
    · exact ⟨true, ht⟩
    · exact ⟨false, by omega⟩
  obtain ⟨c, hc⟩ := h
  exact ⟨c, (Fin.castLEEmb hc).trans ((A c).orderEmbOfFin rfl).toEmbedding,
    fun i => (Finset.mem_filter.mp ((A c).orderEmbOfFin_mem rfl (Fin.castLE hc i))).2⟩

theorem manyPaths_subset_iter {P : Bool → (V → Bool) → List V → Prop}
    {E : Bool → Set (V → Bool)}
    (hc : ∀ c ω l, P c ω l → ∀ σ, (∀ v ∈ l, σ v = ω v) → σ ∈ E c) :
    manyPaths P j ⊆ iter (fun _ : Fin ((j + 1) / 2) => E true) ∪
      iter (fun _ : Fin ((j + 1) / 2) => E false) := by
  classical
  rintro ω ⟨word, a, ha, hd⟩
  obtain ⟨c, e, he⟩ := majority word
  have hm : ω ∈ iter (fun _ : Fin ((j + 1) / 2) => E c) := by
    refine mem_iter (fun i => (a (e i)).toFinset) ?_ ?_
    · intro i k hik
      exact Finset.disjoint_left.mpr fun v hv hv' =>
        hd _ _ (e.injective.ne hik) v (List.mem_toFinset.mp hv) (List.mem_toFinset.mp hv')
    · intro i σ h
      rw [← he i]
      exact hc _ _ _ (ha (e i)) σ fun v hv => h v (List.mem_toFinset.mpr hv)
  cases c
  · exact Or.inr hm
  · exact Or.inl hm

/-- Only two events enter the union bound, even when the colors are chosen adaptively. -/
theorem manyPaths_le (hReimer : ReimerInequality T p)
    {P : Bool → (T.V → Bool) → List T.V → Prop} {E : Bool → Event T} {q : ℝ}
    (hc : ∀ c ω l, P c ω l → ∀ σ, (∀ v ∈ l, σ v = ω v) → σ ∈ E c)
    (hd : ∀ c, ∃ S, DependsOnFinset (E c) S)
    (hp : ∀ c, (T.percMeasure p).real (E c) ≤ q) (j : ℕ) :
    (T.percMeasure p).real (manyPaths P j) ≤ 2 * q ^ ((j + 1) / 2) := by
  have bound (c : Bool) :
      (T.percMeasure p).real (iter (fun _ : Fin ((j + 1) / 2) => E c)) ≤
        q ^ ((j + 1) / 2) := by
    obtain ⟨S, hS⟩ := hd c
    apply (iter_le hReimer (S := S) (fun _ => hS)).trans
    simpa using pow_le_pow_left₀ measureReal_nonneg (hp c) ((j + 1) / 2)
  rw [two_mul]
  exact (measureReal_mono (manyPaths_subset_iter hc)).trans
    ((measureReal_union_le (μ := T.percMeasure p) (s₁ := _) (s₂ := _)).trans
      (add_le_add (bound true) (bound false)))

end Iteration

/-- A uniform cutoff for the error δ/4 in Step 5b. -/
theorem exists_cutoff {b δ : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hδ : 0 < δ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ j : ℕ, M₀ ≤ j →
      2 * (1 - b) ^ ((j + 1) / 2) ≤ δ / 4 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < δ / 8)
    (by linarith : 1 - b < 1)
  refine ⟨2 * n + 1, by omega, ?_⟩
  intro j hj
  have h := pow_le_pow_of_le_one (sub_nonneg.mpr hb') (by linarith : 1 - b ≤ 1)
    (by omega : n ≤ (j + 1) / 2)
  linarith

private theorem measurable_of_dep {A : Event T} {S : Finset T.V}
    (h : DependsOnFinset A S) : MeasurableSet A := by
  have he : A = S.restrict ⁻¹' {f : S → Bool | extendFalse S f ∈ A} := by
    ext ω
    exact h ω _ (fun v hv => by simp [extendFalse, Finset.restrict, hv])
  rw [he]
  exact (Finset.measurable_restrict S) MeasurableSet.of_discrete

private theorem le_of_blocker {A B : Event T} {b : ℝ} {S : Finset T.V}
    (h : DependsOnFinset A S) (hd : Disjoint A B)
    (hb : b ≤ (T.percMeasure p).real B) :
    (T.percMeasure p).real A ≤ 1 - b := by
  have hle := hb.trans (measureReal_mono (Set.subset_compl_iff_disjoint_right.mpr hd.symm))
  rw [measureReal_compl (measurable_of_dep h), probReal_univ] at hle
  linarith

section Arms

variable {U : Set ℂ} {x : ℂ} {φ r R s t b C a : ℝ} {c : Bool}
  {word : Fin j → Bool}

/-- No order or specified colors. This includes any disjoint sequence of length
at least j, by restricting it to its first j paths. -/
def manyArms (T : PeriodicTriangulation) (U : Set ℂ) (x : ℂ) (r R : ℝ) (j : ℕ) : Event T :=
  manyPaths (fun c => IsArmIn T U c x r R) j

def one (T : PeriodicTriangulation) (U : Set ℂ) (x : ℂ) (r R : ℝ) (c : Bool) : Event T :=
  {ω | ∃ l, IsArmIn T U c x r R ω l}

private theorem recolor {l : List T.V} {ω σ : T.V → Bool}
    (h : IsArmIn T U c x r R ω l) (he : ∀ v ∈ l, σ v = ω v) :
    IsArmIn T U c x r R σ l := by
  obtain ⟨hn, hd, hw, hc, hi, hs, ht⟩ := h
  exact ⟨hn, hd, hw, fun v hv => ⟨(he v hv).trans (hc v hv).1, (hc v hv).2⟩,
    hi, hs, ht⟩

private theorem recolor_ball {l : List T.V} {ω σ : T.V → Bool} (hrR : r ≤ R)
    (hl : IsArmIn T U c x r R ω l)
    (he : ∀ v ∈ T.ballVertsFinset x (R + 2 * T.dMax), σ v = ω v) :
    IsArmIn T U c x r R σ l := by
  refine recolor hl ?_
  intro v hv
  obtain ⟨⟨w, hw⟩, hd⟩ := hl.vertex_bound hrR hv
  exact he v (T.mem_ballVertsFinset_of_adj x _ hw hd)

theorem depends_manyArms (hrR : r ≤ R) :
    DependsOnFinset (manyArms T U x r R j) (T.ballVertsFinset x (R + 2 * T.dMax)) :=
  depends_manyPaths (P := fun c => IsArmIn T U c x r R)
    fun _ _ _ hl _ he => recolor_ball hrR hl he

theorem depends_one (hrR : r ≤ R) :
    DependsOnFinset (one T U x r R c) (T.ballVertsFinset x (R + 2 * T.dMax)) := by
  have imp : ∀ ω σ : T.V → Bool, (∀ v ∈ T.ballVertsFinset x (R + 2 * T.dMax), ω v = σ v) →
      ω ∈ one T U x r R c → σ ∈ one T U x r R c := by
    rintro ω σ he ⟨l, hl⟩
    exact ⟨l, recolor_ball hrR hl fun v hv => (he v hv).symm⟩
  exact fun ω σ he => ⟨imp ω σ he, imp σ ω fun v hv => (he v hv).symm⟩

theorem one_bulk :
    one T Set.univ x r R c = armEvent T (fun _ : Fin 1 => c) x r R :=
  Set.ext fun ω => (one_iff (T := T) (ω := ω) (word := fun _ : Fin 1 => c)
    (x := x) (r := r) (R := R)).symm

theorem one_half :
    one T (rotHalfPlane φ) x r R c =
      halfPlaneArmEvent T φ (fun _ : Fin 1 => c) x r R := by
  rw [halfPlaneArmEvent_one_eq_unordered]
  apply Set.Subset.antisymm
  · rintro ω ⟨l, hl⟩
    exact ⟨fun _ => l, fun _ => hl, fun i k h => (h (Subsingleton.elim i k)).elim⟩
  · rintro ω ⟨f, hf, -⟩
    exact ⟨_, hf 0⟩

theorem manyArms_le (hReimer : ReimerInequality T p) (hrR : r ≤ R)
    (hp : ∀ c, (T.percMeasure p).real (one T U x r R c) ≤ b) (j : ℕ) :
    (T.percMeasure p).real (manyArms T U x r R j) ≤ 2 * b ^ ((j + 1) / 2) :=
  manyPaths_le hReimer (P := fun c => IsArmIn T U c x r R) (E := one T U x r R)
    (fun _ _ l hl _ he => ⟨l, recolor hl he⟩)
    (fun _ => ⟨_, depends_one hrR⟩) hp j

/-- Prescribing the color word saves the union bound and keeps all j factors. -/
theorem unordered_le_prod (hReimer : ReimerInequality T p) (hrR : r ≤ R) :
    (T.percMeasure p).real (unorderedArmEvent T U word x r R) ≤
      ∏ i, (T.percMeasure p).real (one T U x r R (word i)) := by
  classical
  refine le_trans (measureReal_mono ?_)
    (iter_le hReimer (E := fun i => one T U x r R (word i)) (fun _ => depends_one hrR))
  rintro ω ⟨f, hf, hd⟩
  refine mem_iter (fun i => (f i).toFinset) ?_ ?_
  · intro i k hik
    exact Finset.disjoint_left.mpr fun v hv hv' =>
      hd i k hik v (List.mem_toFinset.mp hv) (List.mem_toFinset.mp hv')
  · exact fun i σ he => ⟨_, recolor (hf i) fun v hv => he v (List.mem_toFinset.mpr hv)⟩

theorem armEvent_le_prod (hReimer : ReimerInequality T p) (hrR : r ≤ R) :
    (T.percMeasure p).real (armEvent T word x r R) ≤
      ∏ i, (T.percMeasure p).real (armEvent T (fun _ : Fin 1 => word i) x r R) := by
  simp_rw [← one_bulk]
  exact (measureReal_mono armEvent_subset_unorderedArmEvent).trans
    (unordered_le_prod hReimer hrR)

theorem halfPlaneArmEvent_le_prod (hReimer : ReimerInequality T p) (hrR : r ≤ R) :
    (T.percMeasure p).real (halfPlaneArmEvent T φ word x r R) ≤
      ∏ i, (T.percMeasure p).real
        (halfPlaneArmEvent T φ (fun _ : Fin 1 => word i) x r R) := by
  simp_rw [← one_half]
  exact (measureReal_mono halfPlaneArmEvent_subset_unorderedArmEvent).trans
    (unordered_le_prod hReimer hrR)

theorem one_le_of_circuit (hr : r + T.dMax < s) (hR : t + T.dMax < R)
    (hb : b ≤ (T.percMeasure p).real (AnnulusCircuitEvent T (!c) x s t)) :
    (T.percMeasure p).real (one T Set.univ x r R c) ≤ 1 - b := by
  rw [one_bulk]
  exact le_of_blocker (dependsOnFinset_armEvent T _ _ _ _)
    (disjoint_arm_annulusCircuit T c x hr hR) hb

/-- A buffered separating circuit of the opposite color excludes a bulk arm. -/
theorem manyArms_bulk_le (hReimer : ReimerInequality T p)
    (hr : r + T.dMax < s) (hst : s ≤ t) (hR : t + T.dMax < R)
    (hb : ∀ c, b ≤ (T.percMeasure p).real (AnnulusCircuitEvent T c x s t)) (j : ℕ) :
    (T.percMeasure p).real (manyArms T Set.univ x r R j) ≤
      2 * (1 - b) ^ ((j + 1) / 2) :=
  manyArms_le hReimer (by linarith [T.dMax_nonneg])
    (fun c => one_le_of_circuit hr hR (hb (!c))) j

theorem one_le_of_barrier (hx : (Complex.exp (-(φ * Complex.I)) * x).im = 0)
    (hs : 100 * T.dMax ≤ s) (hr : r ≤ s) (hR : 2 * s ≤ R)
    (hb : b ≤ (T.percMeasure p).real (barrierEvent T φ x (!c) s)) :
    (T.percMeasure p).real (one T (rotHalfPlane φ) x r R c) ≤ 1 - b := by
  refine le_of_blocker (depends_one (by linarith [T.dMax_nonneg])) ?_ hb
  rw [Set.disjoint_left]
  rintro ω ⟨k, hk⟩ ⟨l, hl⟩
  obtain ⟨v, hv, hv'⟩ := hl.hit_of_isArmIn hx hs hr hR hk
  obtain ⟨-, -, -, hk', -⟩ := hk
  obtain ⟨-, -, hl', -⟩ := hl
  have hne := (hk' v hv).1.symm.trans (hl' v hv').1
  cases c <;> contradiction

/-- On the boundary of any rotated half-plane the barrier's internal margin
absorbs the endpoint errors in the definition of an arm. -/
theorem manyArms_half_le (hReimer : ReimerInequality T p)
    (hx : (Complex.exp (-(φ * Complex.I)) * x).im = 0)
    (hs : 100 * T.dMax ≤ s) (hr : r ≤ s) (hR : 2 * s ≤ R)
    (hb : ∀ c, b ≤ (T.percMeasure p).real (barrierEvent T φ x c s)) (j : ℕ) :
    (T.percMeasure p).real (manyArms T (rotHalfPlane φ) x r R j) ≤
      2 * (1 - b) ^ ((j + 1) / 2) :=
  manyArms_le hReimer (by linarith [T.dMax_nonneg])
    (fun c => one_le_of_barrier hx hs hr hR (hb (!c))) j

/-- A single bulk estimate suffices for every subdomain, even for centers
off the boundary line. -/
theorem one_le_alpha :
    (T.percMeasure p).real (one T U x r R c) ≤
      alphaArm T p (fun _ : Fin 1 => c) r R := by
  unfold alphaArm
  split_ifs
  · exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hbd : BddAbove (Set.range fun y : ℂ =>
      (T.percMeasure p).real (armEvent T (fun _ : Fin 1 => c) y r R)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  refine (measureReal_mono ?_).trans (le_ciSup hbd x)
  rw [← one_bulk]
  rintro ω ⟨l, hn, hd, hw, hc, hi, hs, ht⟩
  exact ⟨l, hn, hd, hw, fun v hv => ⟨(hc v hv).1, trivial⟩, hi, hs, ht⟩

theorem unordered_le_pow (hReimer : ReimerInequality T p) (hrR : r ≤ R)
    (hp : ∀ c, (T.percMeasure p).real (one T U x r R c) ≤ b) :
    (T.percMeasure p).real (unorderedArmEvent T U word x r R) ≤ b ^ j := by
  apply (unordered_le_prod hReimer hrR).trans
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => measureReal_nonneg) (fun i _ => hp (word i))

theorem armEvent_le_of_circuits (hReimer : ReimerInequality T p)
    (hr : r + T.dMax < s) (hst : s ≤ t) (hR : t + T.dMax < R)
    (hb : ∀ c, b ≤ (T.percMeasure p).real (AnnulusCircuitEvent T c x s t))
    (word : Fin j → Bool) :
    (T.percMeasure p).real (armEvent T word x r R) ≤ (1 - b) ^ j :=
  (measureReal_mono armEvent_subset_unorderedArmEvent).trans
    (unordered_le_pow hReimer (by linarith [T.dMax_nonneg])
      fun c => one_le_of_circuit hr hR (hb (!c)))

theorem halfPlaneArmEvent_le_of_barriers (hReimer : ReimerInequality T p)
    (hx : (Complex.exp (-(φ * Complex.I)) * x).im = 0)
    (hs : 100 * T.dMax ≤ s) (hr : r ≤ s) (hR : 2 * s ≤ R)
    (hb : ∀ c, b ≤ (T.percMeasure p).real (barrierEvent T φ x c s))
    (word : Fin j → Bool) :
    (T.percMeasure p).real (halfPlaneArmEvent T φ word x r R) ≤ (1 - b) ^ j :=
  (measureReal_mono halfPlaneArmEvent_subset_unorderedArmEvent).trans
    (unordered_le_pow hReimer (by linarith [T.dMax_nonneg])
      fun c => one_le_of_barrier hx hs hr hR (hb (!c)))

theorem armEvent_poly (hReimer : ReimerInequality T p) (hr : 0 < r) (hrR : r ≤ R)
    (h₁ : ∀ c, alphaArm T p (fun _ : Fin 1 => c) r R ≤ C * (r / R) ^ a)
    (word : Fin j → Bool) (x : ℂ) :
    (T.percMeasure p).real (armEvent T word x r R) ≤ C ^ j * (r / R) ^ (a * j) := by
  have hR := hr.trans_le hrR
  rw [Real.rpow_mul_natCast (by positivity : 0 ≤ r / R), ← mul_pow]
  exact (measureReal_mono armEvent_subset_unorderedArmEvent).trans
    (unordered_le_pow hReimer hrR fun c => one_le_alpha.trans (h₁ c))

theorem halfPlaneArmEvent_poly (hReimer : ReimerInequality T p) (hr : 0 < r) (hrR : r ≤ R)
    (h₁ : ∀ c, alphaArm T p (fun _ : Fin 1 => c) r R ≤ C * (r / R) ^ a)
    (word : Fin j → Bool) (φ : ℝ) (x : ℂ) :
    (T.percMeasure p).real (halfPlaneArmEvent T φ word x r R) ≤
      C ^ j * (r / R) ^ (a * j) := by
  have hR := hr.trans_le hrR
  rw [Real.rpow_mul_natCast (by positivity : 0 ≤ r / R), ← mul_pow]
  exact (measureReal_mono halfPlaneArmEvent_subset_unorderedArmEvent).trans
    (unordered_le_pow hReimer hrR fun c => one_le_alpha.trans (h₁ c))

/-- The same estimates for the suprema, respecting the convention at r = R. -/
theorem alpha_poly (hReimer : ReimerInequality T p) (hr : 0 < r) (hrR : r ≤ R)
    (h₁ : ∀ c, alphaArm T p (fun _ : Fin 1 => c) r R ≤ C * (r / R) ^ a)
    (word : Fin j → Bool) :
    alphaArm T p word r R ≤ C ^ j * (r / R) ^ (a * j) ∧
    ∀ φ, alphaHalfPlane T p φ word r R ≤ C ^ j * (r / R) ^ (a * j) := by
  unfold alphaArm alphaHalfPlane
  by_cases h : R ≤ r
  · have hC : 1 ≤ C * (r / R) ^ a := by simpa [alphaArm, h] using h₁ true
    have hR := hr.trans_le hrR
    rw [Real.rpow_mul_natCast (by positivity : 0 ≤ r / R), ← mul_pow]
    simp only [h, ↓reduceIte]
    exact ⟨one_le_pow₀ hC, fun _ => one_le_pow₀ hC⟩
  simp only [h, ↓reduceIte]
  exact ⟨ciSup_le (armEvent_poly hReimer hr hrR h₁ word),
    fun φ => ciSup_le fun _ => halfPlaneArmEvent_poly hReimer hr hrR h₁ word φ _⟩

/-- Uniform critical version, obtaining the input for one arm from the
existing circuit theorem. Constants a and C are independent of j and the word. -/
theorem critical_alpha_poly (hReimer : ReimerInequality T halfParam)
    (hb : 0 < b) (hb' : b < 1) (hs : 1 ≤ s)
    (hcir : ∀ (c : Bool) (x : ℂ) (r : ℝ), s ≤ r →
      b ≤ T.critMeasure.real (AnnulusCircuitEvent T c x r (2 * r))) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ {r R : ℝ}, 1 ≤ r → r ≤ R →
      ∀ {j : ℕ} (word : Fin j → Bool),
        alphaArm T halfParam word r R ≤ C ^ j * (r / R) ^ (a * j) ∧
        ∀ φ, alphaHalfPlane T halfParam φ word r R ≤ C ^ j * (r / R) ^ (a * j) := by
  obtain ⟨a, C, ha, hC, h₁⟩ := one_arm_decay_from_annulus_circuits T hb hb' hs hcir
  refine ⟨a, C, ha, hC, ?_⟩
  intro r R hr hrR j word
  exact alpha_poly hReimer (zero_lt_one.trans_le hr) hrR (fun c => h₁ c hr hrR) word

end Arms

section Rectangles

variable {q r R s a b φ : ℝ} {x : ℂ} {c : Bool}

noncomputable def horizontal (T : PeriodicTriangulation) (c : Bool) (θ : ℝ)
    (y : ℂ) (a b : ℝ) : Event T :=
  {ω | HasColorCrossing T c (rotatedRect θ y a b)
    (rectLeftSide θ y a b) (rectRightSide θ y a b) ω}

noncomputable def vertical (T : PeriodicTriangulation) (c : Bool) (θ : ℝ)
    (y : ℂ) (a b : ℝ) : Event T :=
  {ω | HasColorCrossing T c (rotatedRect θ y a b)
    (rectBottomSide θ y a b) (rectTopSide θ y a b) ω}

/-- Only horizontal lower bounds are needed, for both colors at the given size. -/
def rectLower (T : PeriodicTriangulation) (p : unitInterval) (q a b : ℝ) : Prop :=
  ∀ (c : Bool) (θ : ℝ) (y : ℂ), q ≤ (T.percMeasure p).real (horizontal T c θ y a b)

theorem rectLower.of_rsw {rStar L₀ : ℝ} {cRSW : ℝ → ℝ}
    (h : HasUniformEuclideanRSW T p rStar L₀ cRSW)
    (ha : 0 < a) (hb : rStar ≤ b) (hb' : b ≤ L₀) (hl : rStar ≤ a * b) (hl' : a * b ≤ L₀) :
    rectLower T p (cRSW a) (a * b) b := by
  intro c θ y
  have hh := h.2.2 a b θ y ha hb hb' hl hl'
  cases c
  · exact hh.2.2.1
  · exact hh.1

theorem rectLower.horiz (h : rectLower T p q a b) (hq : 0 ≤ q)
    (c : Bool) (θ : ℝ) (y : ℂ) : Bound p c (horizontal T c θ y a b) q := by
  refine ⟨?_, ⟨T.ballVertsFinset y (|a| / 2 + |b| / 2 + 2 * T.dMax), ?_⟩, hq, h c θ y⟩
  · rintro ω σ he ⟨l, hn, hw, hc, hi, hL, hR⟩
    exact ⟨l, hn, hw, fun v hv => he v (hc v hv), hi, hL, hR⟩
  · cases c
    · change DependsOnFinset (horizWhiteCross T θ y a b) _
      rw [← flipConfig_preimage_horizBlackCross]
      intro ω σ he
      exact dependsOnFinset_horizBlackCross T θ y a b (flipConfig ω) (flipConfig σ)
        (fun v hv => by simp only [flipConfig, he v hv])
    · exact dependsOnFinset_horizBlackCross T θ y a b

theorem rectLower.vert (h : rectLower T p q a b) (hq : 0 ≤ q)
    (c : Bool) (θ : ℝ) (y : ℂ) : Bound p c (vertical T c θ y b a) q := by
  have he : vertical T c θ y b a = horizontal T c (θ + Real.pi / 2) y a b := by
    cases c
    · change vertWhiteCross T θ y b a = horizWhiteCross T _ y a b
      rw [← flipConfig_preimage_vertBlackCross, ← flipConfig_preimage_horizBlackCross,
        vertBlackCross_eq_horizBlackCross_rot]
    · exact vertBlackCross_eq_horizBlackCross_rot T θ y b a
  rw [he]
  exact h.horiz hq _ _ _

/-- The four-rectangle construction works at arbitrary p using the horizontal
crossing bounds for both colors. -/
theorem circuit_lower (hs : 100 * T.dMax ≤ s) (hq : 0 ≤ q)
    (h : rectLower T p q (10 * (27 / 100 * s)) (27 / 100 * s)) (c : Bool) (x : ℂ) :
    q ^ 4 ≤ (T.percMeasure p).real (AnnulusCircuitEvent T c x s (2 * s)) := by
  let d := (1215 / 1000 : ℝ) * s
  have H := (((h.horiz hq c 0 (x - (d : ℂ) * Complex.I)).inter
    (h.vert hq c 0 (x + (d : ℂ)))).inter
    (h.horiz hq c 0 (x + (d : ℂ) * Complex.I))).inter (h.vert hq c 0 (x - (d : ℂ)))
  rw [show q ^ 4 = q * q * q * q by ring]
  exact H.lower.trans (measureReal_mono (four_rects_subset_annulusCircuit T c x hs))

theorem barrier_lower (hx : (Complex.exp (-(φ * Complex.I)) * x).im = 0)
    (hs : 100 * T.dMax ≤ s) (hq : 0 ≤ q)
    (h : rectLower T p q (10 * (27 / 100 * s)) (27 / 100 * s)) (c : Bool) :
    q ^ 3 ≤ (T.percMeasure p).real (barrierEvent T φ x c s) := by
  let d := (1215 / 1000 : ℝ) * s
  let y (z : ℂ) := x + Complex.exp (φ * Complex.I) * z
  have H := ((h.horiz hq c φ (y ((d : ℂ) * Complex.I))).inter
    (h.vert hq c φ (y (↑(-d) : ℂ)))).inter (h.vert hq c φ (y d))
  rw [show q ^ 3 = q * q * q by ring]
  exact H.lower.trans (measureReal_mono (three_rects_subset_barrierEvent T φ x c hx hs))

theorem manyArms_bulk_of_crossings (hReimer : ReimerInequality T p)
    (hs : 100 * T.dMax ≤ s) (hr : r + T.dMax < s) (hR : 2 * s + T.dMax < R)
    (hq : 0 ≤ q) (h : rectLower T p q (10 * (27 / 100 * s)) (27 / 100 * s))
    (x : ℂ) (j : ℕ) :
    (T.percMeasure p).real (manyArms T Set.univ x r R j) ≤
      2 * (1 - q ^ 4) ^ ((j + 1) / 2) :=
  manyArms_bulk_le hReimer hr (by linarith [T.dMax_nonneg]) hR
    (fun c => circuit_lower hs hq h c x) j

theorem manyArms_half_of_crossings (hReimer : ReimerInequality T p)
    (hx : (Complex.exp (-(φ * Complex.I)) * x).im = 0)
    (hs : 100 * T.dMax ≤ s) (hr : r ≤ s) (hR : 2 * s ≤ R)
    (hq : 0 ≤ q) (h : rectLower T p q (10 * (27 / 100 * s)) (27 / 100 * s)) (j : ℕ) :
    (T.percMeasure p).real (manyArms T (rotHalfPlane φ) x r R j) ≤
      2 * (1 - q ^ 3) ^ ((j + 1) / 2) :=
  manyArms_half_le hReimer hx hs hr hR (barrier_lower hx hs hq h) j

end Rectangles

/-! ## The square half-box of Step 5b

The square half-annulus in the paper is thinner near a corner than the
Euclidean annulus. We use two side crossings and two overlapping top
crossings joined by a central square crossing. Every rectangle has long
side at most 2N, even at the last scale of a finite RSW window.
-/

section SquareGeometry

variable {ω : T.V → Bool} {c : Bool} {N : ℝ}

private def trace (T : PeriodicTriangulation) (ω : T.V → Bool) (c : Bool) : Set ℂ :=
  {z | ∃ u v, T.G.Adj u v ∧ ω u = c ∧ ω v = c ∧ z ∈ closedSeg (T.pos u) (T.pos v)}

private theorem trace_disjoint : Disjoint (trace T ω c) (trace T ω (!c)) := by
  rw [Set.disjoint_left]
  rintro z ⟨u, v, huv, hu, hv, hz⟩ ⟨a, b, hab, ha, hb, hz'⟩
  have ne : ∀ i k, ω i = c → ω k = (!c) → i ≠ k := by
    rintro i _ hi hk rfl
    cases c <;> simp_all only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
      Bool.true_eq_false]
  exact Set.disjoint_left.mp (T.disjoint_closedSeg_of_disjoint_endpoints huv hab
    (ne _ _ hu ha) (ne _ _ hu hb) (ne _ _ hv ha) (ne _ _ hv hb)) hz hz'

private theorem prefix_join {A : Set ℂ} {γ : ℝ → ℂ} {s : ℝ}
    (hc : ContinuousOn γ (Set.Icc 0 1)) (hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ A)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : JoinedIn A (γ 0) (γ s) := by
  have h : Set.MapsTo (fun t => t * s) (Set.Icc 0 1) (Set.Icc 0 1) := fun _ ht =>
    ⟨mul_nonneg ht.1 hs.1, (mul_le_of_le_one_left hs.1 ht.2).trans hs.2⟩
  refine JoinedIn.ofLine (hc.comp (continuousOn_id.mul continuousOn_const) h)
    (by simp) (by simp) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hm _ (h ht)

/-- Intersection with paths retained to the point of contact. -/
private theorem meet {A B : Set ℂ} {u v w z : ℂ} {l r b t : ℝ}
    (h : JoinedIn A u v) (k : JoinedIn B w z)
    (ha : ∀ y ∈ A, b ≤ y.im ∧ y.im ≤ t) (hu : u.re ≤ l) (hv : r ≤ v.re)
    (hb : ∀ y ∈ B, l ≤ y.re ∧ y.re ≤ r) (hw : w.im ≤ b) (hz : t ≤ z.im) :
    ∃ y, JoinedIn A u y ∧ JoinedIn B w y := by
  have hA : ∀ s ∈ Set.Icc (0 : ℝ) 1, h.somePath.extend s ∈ A := fun s hs => by
    rw [Path.extend_apply _ hs]
    exact h.somePath_mem _
  have hB : ∀ s ∈ Set.Icc (0 : ℝ) 1, k.somePath.extend s ∈ B := fun s hs => by
    rw [Path.extend_apply _ hs]
    exact k.somePath_mem _
  obtain ⟨s, hs, t', ht, he⟩ := continuous_crossings_intersect
    h.somePath.continuous_extend.continuousOn k.somePath.continuous_extend.continuousOn
    (fun s hs => ha _ (hA s hs)) (by rwa [Path.extend_zero] : (h.somePath.extend 0).re ≤ l)
    (by rwa [Path.extend_one] : r ≤ (h.somePath.extend 1).re)
    (fun s hs => hb _ (hB s hs)) (by rwa [Path.extend_zero]) (by rwa [Path.extend_one])
  have hx := prefix_join h.somePath.continuous_extend.continuousOn hA hs
  have hy := prefix_join k.somePath.continuous_extend.continuousOn hB ht
  rw [Path.extend_zero, he] at hx
  rw [Path.extend_zero] at hy
  exact ⟨_, hx, hy⟩

private def boxTrace (T : PeriodicTriangulation) (ω : T.V → Bool) (c : Bool)
    (x : ℂ) (a b : ℝ) : Set ℂ :=
  {z | z ∈ trace T ω c ∧ |z.re - x.re| ≤ a / 2 ∧ |z.im - x.im| ≤ b / 2}

private theorem cross_join {a b : ℝ} {x : ℂ} {L R : Set ℂ}
    (hL : L ⊆ rotatedRect 0 x a b) (hR : R ⊆ rotatedRect 0 x a b)
    (h : HasColorCrossing T c (rotatedRect 0 x a b) L R ω) :
    ∃ u ∈ L, ∃ v ∈ R, JoinedIn (boxTrace T ω c x a b) u v := by
  obtain ⟨l, hn, hw, hc, hi, hs, ht⟩ := h
  obtain ⟨γ, hγ, h₀, h₁, hm, he⟩ := crossing_trimmed_curve T hL hR hn hi hs ht
  refine ⟨_, h₀, _, h₁, JoinedIn.ofLine hγ rfl rfl ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨i, hi, hz⟩ := he s hs
  refine ⟨⟨_, _, hw i hi, hc _ (List.getElem_mem _), hc _ (List.getElem_mem _), hz⟩, ?_⟩
  simpa [rotatedRect] using hm s hs

private theorem join_h {a b : ℝ} {x : ℂ} (ha : 0 ≤ a)
    (h : ω ∈ horizontal T c 0 x a b) :
    ∃ u v, u.re = x.re - a / 2 ∧ v.re = x.re + a / 2 ∧
      JoinedIn (boxTrace T ω c x a b) u v := by
  have hh := cross_join (T := T) (x := x) (a := a) (b := b)
    (L := rectLeftSide 0 x a b) (R := rectRightSide 0 x a b)
    (fun z hz => ⟨by rw [hz.1, abs_neg, abs_of_nonneg (by positivity)], hz.2⟩)
    (fun z hz => ⟨by rw [hz.1, abs_of_nonneg (by positivity)], hz.2⟩) h
  obtain ⟨u, hu, v, hv, hj⟩ := hh
  simp [rectLeftSide, rectRightSide] at hu hv
  exact ⟨u, v, by linarith [hu.1], by linarith [hv.1], hj⟩

private theorem join_v {a b : ℝ} {x : ℂ} (hb : 0 ≤ b)
    (h : ω ∈ vertical T c 0 x a b) :
    ∃ u v, u.im = x.im - b / 2 ∧ v.im = x.im + b / 2 ∧
      JoinedIn (boxTrace T ω c x a b) u v := by
  have hh := cross_join (T := T) (x := x) (a := a) (b := b)
    (L := rectBottomSide 0 x a b) (R := rectTopSide 0 x a b)
    (fun z hz => ⟨hz.1, by rw [hz.2, abs_neg, abs_of_nonneg (by positivity)]⟩)
    (fun z hz => ⟨hz.1, by rw [hz.2, abs_of_nonneg (by positivity)]⟩) h
  obtain ⟨u, hu, v, hv, hj⟩ := hh
  simp [rectBottomSide, rectTopSide] at hu hv
  exact ⟨u, v, by linarith [hu.2], by linarith [hv.2], hj⟩

end SquareGeometry

section SquareBlocker

variable {ω : T.V → Bool} {c : Bool} {N : ℝ}

/-- Two side rectangles of size N/2 by 2N and a roof with two
2N by N/2 rectangles and one N/2 by N/2 square in their overlap. -/
noncomputable def squareBlocker (T : PeriodicTriangulation) (c : Bool) (N : ℝ) : Event T :=
  horizontal T c 0 ⟨-3 * N / 4, 3 * N / 2⟩ (2 * N) (N / 2) ∩
  horizontal T c 0 ⟨3 * N / 4, 3 * N / 2⟩ (2 * N) (N / 2) ∩
  vertical T c 0 ⟨0, 3 * N / 2⟩ (N / 2) (N / 2) ∩
  vertical T c 0 ⟨-3 * N / 2, N⟩ (N / 2) (2 * N) ∩
  vertical T c 0 ⟨3 * N / 2, N⟩ (N / 2) (2 * N)

private def roof (A : Set ℂ) (N : ℝ) : Set ℂ :=
  {z | z ∈ A ∧ 5 * N / 4 ≤ z.im ∧ z.im ≤ 7 * N / 4}

private theorem roof_subset {a d : ℝ} :
    boxTrace T ω c ⟨a, 3 * N / 2⟩ d (N / 2) ⊆ roof (trace T ω c) N := by
  intro z hz
  have h : |z.im - 3 * N / 2| ≤ N / 2 / 2 := hz.2.2
  exact ⟨hz.1, by constructor <;> linarith [abs_le.mp h]⟩

private theorem roof_join (hN : 0 < N) (h : ω ∈ squareBlocker T c N) :
    ∃ u v, u.re ≤ -7 * N / 4 ∧ 7 * N / 4 ≤ v.re ∧ JoinedIn (roof (trace T ω c) N) u v := by
  obtain ⟨⟨⟨⟨hl, hr⟩, hm⟩, -⟩, -⟩ := h
  obtain ⟨u, u', hu, hu', hL⟩ := join_h (T := T) (c := c) (ω := ω) (by positivity) hl
  obtain ⟨v', v, hv', hv, hR⟩ := join_h (T := T) (c := c) (ω := ω) (by positivity) hr
  obtain ⟨w, w', hw, hw', hM⟩ := join_v (T := T) (c := c) (ω := ω) (by positivity) hm
  dsimp only at hu hu' hv hv' hw hw'
  have link {z z' : ℂ} (hZ : JoinedIn (roof (trace T ω c) N) z z')
      (hz : z.re ≤ -N / 4) (hz' : N / 4 ≤ z'.re) :
      JoinedIn (roof (trace T ω c) N) z w := by
    obtain ⟨y, hy, hy'⟩ := meet hZ hM (fun _ hy => hy.2) hz hz'
      (fun y hy => by
        have h : |y.re - 0| ≤ N / 2 / 2 := hy.2.1
        constructor <;> linarith [abs_le.mp h]) (by linarith) (by linarith)
    exact hy.trans (hy'.mono roof_subset).symm
  have h1 := link (hL.mono roof_subset) (by linarith) (by linarith)
  have h2 := link (hR.mono roof_subset) (by linarith) (by linarith)
  exact ⟨u, v, by linarith, by linarith, h1.trans (h2.symm.trans (hR.mono roof_subset))⟩

private def slab (A : Set ℂ) (N : ℝ) : Set ℂ :=
  {z | z ∈ A ∧ 0 ≤ z.im ∧ z.im ≤ 2 * N}

private theorem side_blocks {u v : ℂ} {a : ℝ} (hN : 0 < N)
    (h : ω ∈ vertical T (!c) 0 ⟨a, N⟩ (N / 2) (2 * N))
    (hk : JoinedIn (slab (trace T ω c) N) u v)
    (hu : u.re ≤ a - N / 4) (hv : a + N / 4 ≤ v.re) : False := by
  obtain ⟨w, z, hw, hz, hV⟩ := join_v (by positivity) h
  dsimp only at hw hz
  obtain ⟨y, hy, hy'⟩ := meet hk hV (fun _ hy => hy.2) hu hv
    (fun y hy => by
      have h : |y.re - a| ≤ N / 2 / 2 := hy.2.1
      constructor <;> linarith [abs_le.mp h]) (by linarith) (by linarith)
  exact Set.disjoint_left.mp trace_disjoint hy.target_mem.1 hy'.target_mem.1

/-- A walk starting in the inner square and avoiding both side crossings
stays between them. The connected roof then prevents escape through the top. -/
private theorem square_blocks {u v : ℂ} (hN : 0 < N) (h : ω ∈ squareBlocker T (!c) N)
    (hk : JoinedIn (slab (trace T ω c) N) u v)
    (hu : |u.re| ≤ 5 * N / 4) (hu' : u.im ≤ 5 * N / 4)
    (hv : 7 * N / 4 ≤ |v.re| ∨ 7 * N / 4 ≤ v.im) : False := by
  have side {z : ℂ} (hz : JoinedIn (slab (trace T ω c) N) u z) :
      |z.re| < 7 * N / 4 := by
    rw [abs_lt]
    constructor
    · by_contra! hlo
      exact side_blocks hN h.1.2 hz.symm (by linarith) (by linarith [abs_le.mp hu])
    · by_contra! hhi
      exact side_blocks hN h.2 hz (by linarith [abs_le.mp hu]) (by linarith)
  have hv' := hv.resolve_left (not_le.mpr (side hk))
  have hpath : JoinedIn {z | z ∈ trace T ω c ∧ |z.re| < 7 * N / 4} u v := by
    have hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, hk.somePath.extend t ∈ slab (trace T ω c) N := by
      intro t ht
      rw [Path.extend_apply _ ht]
      exact hk.somePath_mem _
    refine JoinedIn.ofLine hk.somePath.continuous_extend.continuousOn
      hk.somePath.extend_zero hk.somePath.extend_one ?_
    rintro _ ⟨t, ht, rfl⟩
    have hpre := prefix_join hk.somePath.continuous_extend.continuousOn hm ht
    rw [Path.extend_zero] at hpre
    exact ⟨(hm t ht).1, side hpre⟩
  obtain ⟨w, z, hw, hz, hroof⟩ := roof_join hN h
  obtain ⟨y, hy, hy'⟩ := meet hroof hpath (fun _ hy => hy.2) hw hz
    (fun y hy => by
      have ht := abs_lt.mp hy.2
      constructor <;> linarith) hu' hv'
  exact Set.disjoint_left.mp trace_disjoint hy'.target_mem.1 hy.target_mem.1

end SquareBlocker

section Buffered

variable {N ε : ℝ} {ω : T.V → Bool} {c : Bool} {l : List T.V}

/-- A superset of the proper crossings of the buffered graph G_N⁺ of Step 5b.
Keep the inner incident edge (it can just clip a corner), the outer
neighbor and the containing half-box.
There is no simplicity, exit order or greedy selection requirement. -/
def bufferedCrossing (T : PeriodicTriangulation) (N ε : ℝ) (c : Bool)
    (ω : T.V → Bool) (l : List T.V) : Prop :=
  ∃ hn : 0 < l.length, IsVertexWalk T.G l ∧
    (∀ v ∈ l, ω v = c ∧ 0 ≤ (T.pos v).im ∧ (T.pos v).im ≤ 2 * N) ∧
    (∀ v ∈ l, |(T.pos v).re| ≤ 2 * N) ∧
    (∃ w, T.G.Adj l[0] w ∧ ∃ z ∈ closedSeg (T.pos l[0]) (T.pos w),
      |z.re| ≤ N + 4 * T.dMax + ε ∧ z.im ≤ N + 4 * T.dMax + ε) ∧
    (∃ w, T.G.Adj l[l.length - 1] w ∧
      (2 * N - 4 * T.dMax - ε ≤ |(T.pos w).re| ∨ 2 * N - 4 * T.dMax - ε ≤ (T.pos w).im))

def manyBuffered (T : PeriodicTriangulation) (N ε : ℝ) (j : ℕ) : Event T :=
  manyPaths (bufferedCrossing T N ε) j

theorem bufferedCrossing.recolor {σ : T.V → Bool} (h : bufferedCrossing T N ε c ω l)
    (he : ∀ v ∈ l, σ v = ω v) : bufferedCrossing T N ε c σ l := by
  obtain ⟨hn, hw, hc, hs⟩ := h
  exact ⟨hn, hw, fun v hv => ⟨(he v hv).trans (hc v hv).1, (hc v hv).2⟩, hs⟩

theorem depends_manyBuffered :
    DependsOnFinset (manyBuffered T N ε j) (T.ballVertsFinset 0 (4 * N)) := by
  refine depends_manyPaths (P := bufferedCrossing T N ε) ?_
  intro c ω l hl σ he
  refine hl.recolor ?_
  obtain ⟨hn, hw, hc, hr, ⟨u, hu, -⟩, -⟩ := hl
  intro v hv
  have hdist : ‖T.pos v - 0‖ ≤ 4 * N := by
    obtain ⟨-, hi, ho⟩ := hc v hv
    rw [sub_zero]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [abs_of_nonneg hi]
    linarith [hr v hv]
  have hadj : ∃ u, T.G.Adj v u := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    by_cases hz : i = 0
    · subst i
      exact ⟨_, hu⟩
    · exact ⟨l[i - 1]'(by omega), by
        simpa only [show i - 1 + 1 = i by omega] using (hw (i - 1) (by omega)).symm⟩
  obtain ⟨u, hu⟩ := hadj
  exact he v (T.mem_ballVertsFinset_of_adj _ _ hu hdist)

private theorem coordinate_error {u z : ℂ} {d : ℝ} (hd : ‖u - z‖ ≤ d) :
    |u.re| ≤ |z.re| + d ∧ u.im ≤ z.im + d := by
  have hr := (Complex.abs_re_le_norm _).trans hd
  have hi := (Complex.abs_im_le_norm _).trans hd
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hi
  exact ⟨by linarith [abs_sub_abs_le_abs_sub u.re z.re], by linarith [abs_le.mp hi]⟩

private theorem walk_in_slab (hn : 2 ≤ l.length) (hw : IsVertexWalk T.G l)
    (hc : ∀ v ∈ l, ω v = c ∧ 0 ≤ (T.pos v).im ∧ (T.pos v).im ≤ 2 * N) :
    JoinedIn (slab (trace T ω c) N) (T.pos l[0]) (T.pos l[l.length - 1]) := by
  have hn' : 2 ≤ (l.map T.pos).length := by simpa using hn
  refine JoinedIn.ofLine (plCurve_continuousOn _ hn')
    (by simp only [plCurve_zero _ hn', List.getElem_map])
    (by simp only [plCurve_one _ hn', List.length_map, List.getElem_map]) ?_
  rintro _ ⟨s, hs, rfl⟩
  have he : ∃ (i : ℕ) (hi : i + 1 < l.length),
      plCurve (l.map T.pos) s ∈ closedSeg (T.pos l[i]) (T.pos l[i + 1]) := by
    simpa only [List.length_map, List.getElem_map] using plCurve_mem_seg _ hn' hs
  obtain ⟨i, hi, hz⟩ := he
  obtain ⟨hu, hu₀, hu₁⟩ := hc l[i] (List.getElem_mem _)
  obtain ⟨hv, hv₀, hv₁⟩ := hc l[i + 1] (List.getElem_mem _)
  refine ⟨⟨_, _, hw i hi, hu, hv, hz⟩, ?_⟩
  obtain ⟨t, ht, ht', heq⟩ := hz
  rw [heq]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]
  exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht') hu₀) (mul_nonneg ht hv₀),
    by linarith [mul_le_mul_of_nonneg_left hu₁ (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left hv₁ ht]⟩

theorem bufferedCrossing.excludes (h : bufferedCrossing T N ε c ω l)
    (hN : 0 < N) (hb : 5 * T.dMax + ε ≤ N / 4) :
    ω ∉ squareBlocker T (!c) N := by
  obtain ⟨hn, hw, hc, -, ⟨u, hu, z, hz, hr, hi⟩, ⟨v, hv, hv'⟩⟩ := h
  have hin : ‖T.pos l[0] - z‖ ≤ T.dMax := by
    obtain ⟨t, ht, ht', he⟩ := hz
    have heq : T.pos l[0] - z = (t : ℂ) * (T.pos l[0] - T.pos u) := by
      rw [he]
      push_cast
      ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans (T.edge_dist_le_dMax hu)
  have hi' := coordinate_error hin
  have ho' := coordinate_error (T.edge_dist_le_dMax hv.symm)
  have h₁ : |(T.pos l[0]).re| ≤ 5 * N / 4 := by linarith [hi'.1]
  have h₂ : (T.pos l[0]).im ≤ 5 * N / 4 := by linarith [hi'.2]
  have h₃ : 7 * N / 4 ≤ |(T.pos l[l.length - 1]).re| ∨
      7 * N / 4 ≤ (T.pos l[l.length - 1]).im := by
    rcases hv' with h | h
    · left; linarith [ho'.1]
    · right; linarith [ho'.2]
  have hn' : 2 ≤ l.length := by
    by_contra! hh
    simp only [show l.length - 1 = 0 by omega] at h₃
    rcases h₃ with h | h <;> linarith
  exact fun hblock => square_blocks hN hblock (walk_in_slab hn' hw hc) h₁ h₂ h₃

theorem squareBlocker_bound {q d : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d)
    (h₄ : rectLower T p q (2 * N) (N / 2)) (h₁ : rectLower T p d (N / 2) (N / 2))
    (c : Bool) : Bound p c (squareBlocker T c N) (q ^ 4 * d) := by
  rw [show q ^ 4 * d = q * q * d * q * q by ring]
  exact ((((h₄.horiz hq c 0 _).inter (h₄.horiz hq c 0 _)).inter
    (h₁.vert hd c 0 _)).inter (h₄.vert hq c 0 _)).inter (h₄.vert hq c 0 _)

/-- Free-color tail on the paper's square half-annulus. Only two sizes of
rectangle and the disjoint occurrence inequality enter this bound. -/
theorem manyBuffered_le (hReimer : ReimerInequality T p)
    (hN : 0 < N) (hb : 5 * T.dMax + ε ≤ N / 4)
    {q d : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d)
    (h₄ : rectLower T p q (2 * N) (N / 2)) (h₁ : rectLower T p d (N / 2) (N / 2))
    (j : ℕ) :
    (T.percMeasure p).real (manyBuffered T N ε j) ≤
      2 * (1 - q ^ 4 * d) ^ ((j + 1) / 2) := by
  have H := squareBlocker_bound hq hd h₄ h₁
  have dep (c : Bool) : ∃ S, DependsOnFinset (squareBlocker T (!c) N)ᶜ S := by
    obtain ⟨S, hS⟩ := (H (!c)).dep
    exact ⟨S, fun ω σ he => not_congr (hS ω σ he)⟩
  refine manyPaths_le hReimer (P := bufferedCrossing T N ε)
    (E := fun c => (squareBlocker T (!c) N)ᶜ) ?_ dep ?_ j
  · exact fun _ _ _ h _ he => (h.recolor he).excludes hN hb
  · intro c
    obtain ⟨S, hS⟩ := (H (!c)).dep
    rw [measureReal_compl (measurable_of_dep hS), probReal_univ]
    exact sub_le_sub_left (H (!c)).lower _

end Buffered

section Step5b

variable {rStar L₀ N ε : ℝ} {cRSW : ℝ → ℝ}

/-- Restricting to the first j crossings also works for any random choice
of a family, including a maximal sequence selected in order. -/
theorem manyPaths_anti {V : Type*} {P : Bool → (V → Bool) → List V → Prop}
    {n : ℕ} (hj : j ≤ n) : manyPaths P n ⊆ manyPaths P j := by
  rintro ω ⟨word, f, hf, hd⟩
  let e := Fin.castLEEmb hj
  exact ⟨word ∘ e, f ∘ e, fun i => hf (e i), fun i k h => hd _ _ (e.injective.ne h)⟩

theorem manyBuffered_of_rsw (hReimer : ReimerInequality T p)
    (h : HasUniformEuclideanRSW T p rStar L₀ cRSW)
    (hN : 3 * rStar ≤ N) (hL : N ≤ L₀ / 2) (hε : ε ≤ T.dMax) (j : ℕ) :
    (T.percMeasure p).real (manyBuffered T N ε j) ≤
      2 * (1 - cRSW 4 ^ 4 * cRSW 1) ^ ((j + 1) / 2) := by
  have hd := T.dMax_pos
  have hd' : 0 ≤ T.dLambda := by unfold dLambda; positivity
  have hs := h.1
  have hpos : 0 < N := by linarith
  refine manyBuffered_le hReimer hpos (by linarith)
    (h.2.1 4 (by norm_num)).1.le (h.2.1 1 (by norm_num)).1.le ?_ ?_ j
  · rw [show 2 * N = 4 * (N / 2) by ring]
    exact rectLower.of_rsw h (by norm_num) (by linarith) (by linarith)
      (by linarith) (by linarith)
  · simpa only [one_mul] using rectLower.of_rsw (a := 1) (b := N / 2)
      h (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith)

/-- Step 5b, including a uniform cutoff for the actual number t of crossings
produced by any selection rule. The only requirement on the rule is that
each selected family consists of disjoint monochromatic buffered crossings.
No measurability or independence of that selection is used. -/
theorem step5b (hReimer : ReimerInequality T p)
    (h : HasUniformEuclideanRSW T p rStar L₀ cRSW) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧
      ∀ {N ε : ℝ}, 3 * rStar ≤ N → N ≤ L₀ / 2 → ε ≤ T.dMax →
        ∀ t : (T.V → Bool) → ℕ, (∀ ω, ω ∈ manyBuffered T N ε (t ω)) →
          (T.percMeasure p).real {ω | M₀ ≤ t ω} ≤
            2 * (1 - cRSW 4 ^ 4 * cRSW 1) ^ ((M₀ + 1) / 2) ∧
          2 * (1 - cRSW 4 ^ 4 * cRSW 1) ^ ((M₀ + 1) / 2) ≤ δ / 4 := by
  obtain ⟨hq, hq'⟩ := h.2.1 4 (by norm_num)
  obtain ⟨hd, hd'⟩ := h.2.1 1 (by norm_num)
  have hb : cRSW 4 ^ 4 * cRSW 1 ≤ 1 :=
    (mul_le_mul (pow_le_pow_left₀ hq.le hq' 4) hd' hd.le (by positivity)).trans (by norm_num)
  obtain ⟨M, hM, hcut⟩ := exists_cutoff (mul_pos (pow_pos hq 4) hd) hb hδ
  refine ⟨M, hM, ?_⟩
  intro N ε hN hL hε t ht
  refine ⟨(measureReal_mono ?_).trans (manyBuffered_of_rsw hReimer h hN hL hε M),
    hcut M le_rfl⟩
  exact fun ω hω => manyPaths_anti (P := bufferedCrossing T N ε) hω (ht ω)

end Step5b

end PercolationRSW.ReimerArms
