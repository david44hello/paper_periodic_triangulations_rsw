-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ArmsAndPlugs
public import PercolationRSW.SphericalCompletion
public import PercolationRSW.TwoSiteGates
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Five-arm switching and disjoint packing (Proposition 2.17)

Arcs are indexed from zero, in the order of the paper. The path intersection input concerns
only simple uncolored paths with alternating ends. The two paths built in the proof may
initially be walks. Erasing their loops before applying that input lets us splice at any
vertex of the fourth arm, even when the two sets of witnesses overlap.

* `Witness.unique` uses just the uncolored crossing theorem.
* `Disk.pathsMeet_of_cycle` proves that theorem from the primal disk results in
  `SphericalCompletion`. In particular, `Disk.OrderedArcs.unique` needs no crossing hypothesis.
* `upper_of_local` and `bulk_upper` implement packing. Their local probability input is
  where the separated arms and the construction of a switch enter.
-/

namespace PercolationRSW.FiveArmSwitch

open SimpleGraph MeasureTheory

/-- A disk presented by its vertices and allowed primal edges. Restricting edges separately
allows for exterior chords between boundary vertices. -/
structure Region (T : PeriodicTriangulation) where
  vertices : Finset T.V
  graph : SimpleGraph T.V
  primal : graph ≤ T.G

variable {T : PeriodicTriangulation} {D : Region T} {I : Fin 5 → Set T.V}
  {c : Bool} {ω : T.V → Bool} {v w : T.V} {r s : Fin 5 → List T.V}

/-- For vertex-induced regions use the ambient graph directly. All walks below also
have to stay in the prescribed vertex set. -/
def induced (T : PeriodicTriangulation) (V : Finset T.V) : Region T :=
  ⟨V, T.G, le_rfl⟩

/-- The two colors of the switching site give the two specified five-arm words. -/
def word (c : Bool) : Fin 5 → Bool := if c then word5Poly else word5PolyDual

/-- An arm excludes the switching site. Its first vertex is adjacent to that site.
An arm can consist of just one vertex if the neighbor already lies on its arc. -/
structure Arm (D : Region T) (ω : T.V → Bool) (v : T.V) (a : Bool)
    (A : Set T.V) (l : List T.V) : Prop where
  ne : l ≠ []
  simple : l.Nodup
  walk : IsVertexWalk D.graph l
  adj : D.graph.Adj v (l.head ne)
  avoids : v ∉ l
  inside : ∀ x ∈ l, x ∈ D.vertices
  color : ∀ x ∈ l, ω x = a
  last : l.getLast ne ∈ A

/-- Five disjoint arms in the disk with the prescribed colors and endpoints. -/
structure Witness (D : Region T) (I : Fin 5 → Set T.V) (c : Bool) (ω : T.V → Bool)
    (v : T.V) (r : Fin 5 → List T.V) : Prop where
  inside : v ∈ D.vertices
  color : ω v = c
  arm : ∀ i, Arm D ω v (word c i) (I i) (r i)
  disj : ∀ i j, i ≠ j → ∀ x ∈ r i, x ∉ r j

/-- The event `A_v` in the proof of Proposition 2.17. -/
def switchEvent (D : Region T) (I : Fin 5 → Set T.V) (c : Bool) (v : T.V) :
    Set (T.V → Bool) :=
  {ω | ∃ r, Witness D I c ω v r}

/-- Walks obtained by gluing need not be simple. Loop erasure keeps the prescribed
neighbors, the landing vertices and disjointness of their supports. -/
theorem mem_switchEvent_of_walks {x z : Fin 5 → T.V}
    (p : ∀ i, D.graph.Walk (x i) (z i)) (hv : v ∈ D.vertices) (hc : ω v = c)
    (hadj : ∀ i, D.graph.Adj v (x i)) (hland : ∀ i, z i ∈ I i)
    (havoid : ∀ i, v ∉ (p i).support)
    (hinside : ∀ i y, y ∈ (p i).support → y ∈ D.vertices)
    (hcolor : ∀ i y, y ∈ (p i).support → ω y = word c i)
    (hdisj : ∀ i j, i ≠ j → ∀ y ∈ (p i).support, y ∉ (p j).support) :
    ω ∈ switchEvent D I c v := by
  have sub (i) := (p i).support_bypass_subset_support
  refine ⟨fun i => (p i).bypass.support, hv, hc, fun i => ?_,
    fun i j hij y hi hj => hdisj i j hij y (sub i hi) (sub j hj)⟩
  refine ⟨(p i).bypass.support_ne_nil, (p i).bypass_isPath.support_nodup,
    isVertexWalk_of_walk _, ?_, fun h => havoid i (sub i h),
    fun y hy => hinside i y (sub i hy), fun y hy => hcolor i y (sub i hy), ?_⟩
  · simpa using hadj i
  · simpa using hland i

/-- Every simple path from `a` to `d` meets every simple path from `b` to `e` in the region. -/
def PathsMeet (D : Region T) (a b d e : T.V) : Prop :=
  ∀ (p : D.graph.Walk a d) (q : D.graph.Walk b e), p.IsPath → q.IsPath →
    (∀ x ∈ p.support, x ∈ D.vertices) → (∀ x ∈ q.support, x ∈ D.vertices) →
    ∃ x ∈ p.support, x ∈ q.support

/-- The geometric input for the five arcs. Opposite colors may share a corner of two
arcs. We only require the path theorem when their actual endpoints are distinct. -/
def Crossing (D : Region T) (I : Fin 5 → Set T.V) : Prop :=
  ∀ ⦃a b d e : T.V⦄, a ∈ I 0 ∪ I 1 → b ∈ I 2 → d ∈ I 3 → e ∈ I 4 →
    a ≠ b → a ≠ e → d ≠ b → d ≠ e → PathsMeet D a b d e

/-- Obtain the five-arc input from the ordinary alternating-endpoints theorem on a
boundary traversal. Start at the corner between arcs 5 and 1 and repeat it at the end.
The three other shared corners have indices `j`, `k`, `l`. No strict gaps are required. -/
theorem Crossing.of_boundary {n : ℕ} (B : Fin n → T.V) (j k l : Fin n)
    (meet : ∀ i₁ i₂ i₃ i₄, i₁ < i₂ → i₂ < i₃ → i₃ < i₄ →
      PathsMeet D (B i₁) (B i₂) (B i₃) (B i₄))
    (h₁ : I 0 ∪ I 1 ⊆ B '' Set.Iic j) (h₂ : I 2 ⊆ B '' Set.Icc j k)
    (h₃ : I 3 ⊆ B '' Set.Icc k l) (h₄ : I 4 ⊆ B '' Set.Ici l) :
    Crossing D I := by
  intro a b d e ha hb hd he hab _ hdb hde
  obtain ⟨u, hu, rfl⟩ := h₁ ha
  obtain ⟨x, hx, rfl⟩ := h₂ hb
  obtain ⟨y, hy, rfl⟩ := h₃ hd
  obtain ⟨z, hz, rfl⟩ := h₄ he
  exact meet u x y z
    (lt_of_le_of_ne (le_trans hu hx.1) (fun h => hab (congrArg B h)))
    (lt_of_le_of_ne (le_trans hx.2 hy.1) (fun h => hdb (congrArg B h.symm)))
    (lt_of_le_of_ne (le_trans hy.2 hz) (fun h => hde (congrArg B h)))

/-- Loop erasure preserves both endpoints and introduces no new vertices. -/
theorem PathsMeet.walks {a b d e : T.V} (h : PathsMeet D a b d e)
    (p : D.graph.Walk a d) (q : D.graph.Walk b e)
    (hp : ∀ x ∈ p.support, x ∈ D.vertices) (hq : ∀ x ∈ q.support, x ∈ D.vertices) :
    ∃ x ∈ p.support, x ∈ q.support := by
  obtain ⟨x, hx, hx'⟩ := h p.bypass q.bypass p.bypass_isPath q.bypass_isPath
    (fun x hx => hp x (p.support_bypass_subset_support hx))
    (fun x hx => hq x (q.support_bypass_subset_support hx))
  exact ⟨x, p.support_bypass_subset_support hx, q.support_bypass_subset_support hx'⟩

variable {a : Bool} {A : Set T.V} {L : List T.V}

/-- The list of an arm is a walk in the primal graph. -/
theorem Arm.primal (h : Arm D ω v a A L) : IsVertexWalk T.G L :=
  fun i hi => D.primal (h.walk i hi)

/-- Include the switching vertex at the beginning of an arm. -/
theorem Arm.fromSite (h : Arm D ω v a A L) :
    ∃ z ∈ A, ∃ p : D.graph.Walk v z, p.support = v :: L := by
  obtain ⟨p, hp⟩ := walk_of_isVertexWalk L h.ne h.walk
  exact ⟨_, h.last, .cons h.adj p, by rw [Walk.support_cons, hp]⟩

/-- Starting anywhere on the arm, its remaining tail stays on the arm and avoids the site. -/
theorem Arm.tail (h : Arm D ω v a A L) (hw : w ∈ L) :
    ∃ z ∈ A, ∃ p : D.graph.Walk w z, p.support ⊆ L := by
  obtain ⟨p, hp⟩ := walk_of_isVertexWalk L h.ne h.walk
  have hm : w ∈ p.support := hp.symm ▸ hw
  exact ⟨_, h.last, p.dropUntil w hm, fun _ hx => hp ▸ p.support_dropUntil_subset_support hm hx⟩

/-- The five first vertices are distinct neighbors in the primal graph. -/
theorem Witness.neighbors (h : Witness D I c ω v r) :
    ∃ u : Fin 5 → T.V, Function.Injective u ∧
      ∀ i, T.G.Adj v (u i) ∧ u i ∈ r i := by
  let u := fun i => (r i).head (h.arm i).ne
  have hu (i) : u i ∈ r i := List.head_mem (h.arm i).ne
  refine ⟨u, ?_, fun i => ⟨D.primal (h.arm i).adj, hu i⟩⟩
  intro i j hij
  by_contra hne
  exact h.disj i j hne (u i) (hu i) (hij.symm ▸ hu j)

/-- Join the two arms of the opposite color through the central site. -/
theorem Witness.barrier (h : Witness D I c ω v r) :
    ∃ b ∈ I 2, ∃ e ∈ I 4, ω b = !c ∧ ω e = !c ∧
      ∃ q : D.graph.Walk b e,
        ∀ x ∈ q.support, x ∈ D.vertices ∧ (x = v ∨ ω x = !c) := by
  have h₂ : Arm D ω v (!c) (I 2) (r 2) := by
    simpa only [show word c 2 = !c by cases c <;> rfl] using h.arm 2
  have h₄ : Arm D ω v (!c) (I 4) (r 4) := by
    simpa only [show word c 4 = !c by cases c <;> rfl] using h.arm 4
  obtain ⟨p, hp⟩ := walk_of_isVertexWalk _ h₂.ne h₂.walk
  obtain ⟨q, hq⟩ := walk_of_isVertexWalk _ h₄.ne h₄.walk
  refine ⟨_, h₂.last, _, h₄.last, h₂.color _ (List.getLast_mem h₂.ne),
    h₄.color _ (List.getLast_mem h₄.ne),
    (Walk.cons h₂.adj p).reverse.append (.cons h₄.adj q), ?_⟩
  intro x hx
  simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
    Walk.support_cons, hp, hq, List.mem_cons] at hx
  rcases hx with (rfl | hx) | (rfl | hx)
  · exact ⟨h.inside, Or.inl rfl⟩
  · exact ⟨h₂.inside x hx, Or.inr (h₂.color x hx)⟩
  · exact ⟨h.inside, Or.inl rfl⟩
  · exact ⟨h₄.inside x hx, Or.inr (h₄.color x hx)⟩

/-- A crossing of the central color hits the barrier exactly at its only possible
vertex of that color, even when the arcs share corners. -/
theorem Witness.mem_crossing (h : Witness D I c ω v r) (meet : Crossing D I)
    {u z : T.V} (hu : u ∈ I 0 ∪ I 1) (hz : z ∈ I 3) (p : D.graph.Walk u z)
    (hp : ∀ x ∈ p.support, x ∈ D.vertices ∧ ω x = c) :
    v ∈ p.support := by
  obtain ⟨b, hb, e, he, hcb, hce, q, hq⟩ := h.barrier
  have distinct {x y} (hx : x ∈ p.support) (hy : ω y = !c) : x ≠ y := by
    rintro rfl
    have hbad := (hp x hx).2.symm.trans hy
    cases c <;> cases hbad
  have hmeet := meet hu hb hz he (distinct p.start_mem_support hcb)
    (distinct p.start_mem_support hce) (distinct p.end_mem_support hcb)
    (distinct p.end_mem_support hce)
  obtain ⟨x, hxp, hxq⟩ := hmeet.walks p q (fun y hy => (hp y hy).1)
    (fun y hy => (hq y hy).1)
  have hxv := (hq x hxq).2.resolve_right (fun hbad => distinct hxp hbad rfl)
  exact hxv ▸ hxp

/-- Every switch lies on **any** walk of the central color from another switch to
the fourth arc. Otherwise the disjoint arms to the first two arcs would both have
to pass through it. -/
theorem Witness.mem_fourth_walk (h : Witness D I c ω v r) (meet : Crossing D I)
    (h' : Witness D I c ω w s) {z : T.V} (hz : z ∈ I 3) (p : D.graph.Walk w z)
    (hp : ∀ x ∈ p.support, x ∈ D.vertices ∧ ω x = c) :
    v ∈ p.support := by
  by_contra hv
  have aux (i : Fin 5) (hi : I i ⊆ I 0 ∪ I 1) (hc : word c i = c) : v ∈ s i := by
    obtain ⟨u, hu, q, hq⟩ := (h'.arm i).fromSite
    have hhit := h.mem_crossing meet (hi hu) hz (q.reverse.append p) (by
      intro x hx
      simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
        hq, List.mem_cons] at hx
      rcases hx with (rfl | hx) | hx
      · exact hp _ p.start_mem_support
      · exact ⟨(h'.arm i).inside x hx, ((h'.arm i).color x hx).trans hc⟩
      · exact hp x hx)
    simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
      hq, List.mem_cons] at hhit
    exact (hhit.resolve_right hv).resolve_left (fun heq => hv (heq.symm ▸ p.start_mem_support))
  exact h'.disj 0 1 (by decide) v
    (aux 0 Set.subset_union_left (by cases c <;> rfl))
    (aux 1 Set.subset_union_right (by cases c <;> rfl))

/-- Deterministic uniqueness in Proposition 2.17. First force `w` onto the fourth arm
from `v`, including `v`. If they differ, the tail from `w` to the fourth arc avoids
`v`, contradicting the same result with the roles reversed. -/
theorem Witness.unique (h : Witness D I c ω v r) (meet : Crossing D I)
    (h' : Witness D I c ω w s) : v = w := by
  have h₄ : Arm D ω v c (I 3) (r 3) := by
    simpa only [show word c 3 = c by cases c <;> rfl] using h.arm 3
  obtain ⟨z, hz, p, hp⟩ := h₄.fromSite
  have hw := h'.mem_fourth_walk meet h hz p (by
    intro x hx
    rw [hp, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨h.inside, h.color⟩
    · exact ⟨h₄.inside x hx, h₄.color x hx⟩)
  rw [hp, List.mem_cons] at hw
  rcases hw with hw | hw
  · exact hw.symm
  obtain ⟨y, hy, q, hq⟩ := h₄.tail hw
  exact (h₄.avoids (hq (h.mem_fourth_walk meet h' hy q (fun x hx =>
    ⟨h₄.inside x (hq hx), h₄.color x (hq hx)⟩)))).elim

/-- The events `A_v` are pairwise disjoint in a fixed region with fixed target arcs. -/
theorem pairwise_switchEvent (meet : Crossing D I) (c : Bool) :
    Pairwise fun v w => Disjoint (switchEvent D I c v) (switchEvent D I c w) := by
  intro v w hne
  apply Set.disjoint_left.mpr
  rintro ω ⟨r, h⟩ ⟨s, h'⟩
  exact hne (h.unique meet h')

/-! ## Finite support and packing -/

/-- The event `G_k` when `U` is the ball about the kth center. -/
def switchIn (D : Region T) (I : Fin 5 → Set T.V) (c : Bool) (U : Set ℂ) :
    Set (T.V → Bool) :=
  {ω | ∃ v, T.pos v ∈ U ∧ ω ∈ switchEvent D I c v}

theorem Witness.congr (h : Witness D I c ω v r) {ω' : T.V → Bool}
    (heq : ∀ x ∈ D.vertices, ω x = ω' x) : Witness D I c ω' v r := by
  refine ⟨h.inside, (heq v h.inside).symm.trans h.color, fun i => ?_, h.disj⟩
  have a := h.arm i
  exact ⟨a.ne, a.simple, a.walk, a.adj, a.avoids, a.inside,
    fun x hx => (heq x (a.inside x hx)).symm.trans (a.color x hx), a.last⟩

theorem dependsOnFinset_switchEvent (D : Region T) (I : Fin 5 → Set T.V) (c : Bool)
    (v : T.V) : DependsOnFinset (switchEvent D I c v) D.vertices := by
  intro ω ω' heq
  exact ⟨fun ⟨r, h⟩ => ⟨r, h.congr heq⟩,
    fun ⟨r, h⟩ => ⟨r, h.congr (fun x hx => (heq x hx).symm)⟩⟩

theorem dependsOnFinset_switchIn (D : Region T) (I : Fin 5 → Set T.V) (c : Bool)
    (U : Set ℂ) : DependsOnFinset (switchIn D I c U) D.vertices := by
  intro ω ω' heq
  exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, (dependsOnFinset_switchEvent D I c v ω ω' heq).mp h⟩,
    fun ⟨v, hv, h⟩ => ⟨v, hv, (dependsOnFinset_switchEvent D I c v ω ω' heq).mpr h⟩⟩

private theorem measurable_of_depends {E : Set (T.V → Bool)} {S : Finset T.V}
    (h : DependsOnFinset E S) : MeasurableSet E := by
  have heq : E = S.restrict ⁻¹' {f : S → Bool | extendFalse S f ∈ E} := by
    ext ω
    apply h
    intro x hx
    simp [extendFalse, hx, Finset.restrict]
  rw [heq]
  exact (Finset.measurable_restrict S) MeasurableSet.of_discrete

theorem measurableSet_switchEvent (D : Region T) (I : Fin 5 → Set T.V) (c : Bool)
    (v : T.V) : MeasurableSet (switchEvent D I c v) :=
  measurable_of_depends (dependsOnFinset_switchEvent D I c v)

theorem measurableSet_switchIn (D : Region T) (I : Fin 5 → Set T.V) (c : Bool)
    (U : Set ℂ) : MeasurableSet (switchIn D I c U) :=
  measurable_of_depends (dependsOnFinset_switchIn D I c U)

theorem pairwise_switchIn (meet : Crossing D I) (c : Bool) {ι : Type*} {U : ι → Set ℂ}
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) :
    Pairwise fun i j => Disjoint (switchIn D I c (U i)) (switchIn D I c (U j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro ω ⟨v, hv, h⟩ ⟨w, hw, h'⟩
  have hne : v ≠ w := fun h => Set.disjoint_left.mp (hU hij) hv (h.symm ▸ hw)
  exact Set.disjoint_left.mp (pairwise_switchEvent meet c hne) h h'

/-- Packing using the actual switch events. Only the comparison of each local event
with the arm probability remains as a probabilistic input. -/
theorem packing (meet : Crossing D I) (c : Bool) (p : unitInterval)
    {M : ℕ} (hM : 0 < M) {U : Fin M → Set ℂ} (hU : Pairwise fun i j => Disjoint (U i) (U j))
    {c₀ α : ℝ} (hc₀ : 0 < c₀)
    (hprob : ∀ k, c₀ * α ≤ (T.percMeasure p).real (switchIn D I c (U k))) :
    α ≤ 1 / (c₀ * (M : ℝ)) :=
  arm_upper_of_disjoint_packing T p hM hc₀ (fun k => switchIn D I c (U k))
    (fun k => measurableSet_switchIn D I c (U k)) (pairwise_switchIn meet c hU) hprob

/-! ## The Euclidean packing in the bulk upper bound -/

/-- Centers of a square grid of mesh `8r`. The open disks may be tangent. -/
theorem exists_disk_packing {r R : ℝ} (hr : 0 < r) (hscale : 40 * r ≤ R) :
    ∃ M : ℕ, 0 < M ∧ R ^ 2 ≤ 400 * r ^ 2 * (M : ℝ) ∧
      ∃ x : Fin M → ℂ, (∀ i, openDisk (x i) (4 * r) ⊆ openDisk 0 (R / 2)) ∧
        Pairwise fun i j => Disjoint (openDisk (x i) (4 * r)) (openDisk (x j) (4 * r)) := by
  have hR : 0 < R := by linarith
  let m := ⌊R / (20 * r)⌋₊
  have hm : (m : ℝ) * (20 * r) ≤ R :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hm' : R < ((m : ℝ) + 1) * (20 * r) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  let coord (i : Fin (m + 1)) : ℝ := 8 * r * (i.val : ℝ) - 4 * r * m
  have bound (i : Fin (m + 1)) : |coord i| ≤ 4 * r * m := by
    have hi : (i.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    dsimp [coord]
    exact abs_le.mpr ⟨by linarith [show 0 ≤ 8 * r * i.val by positivity],
      by linarith [mul_le_mul_of_nonneg_left hi hr.le]⟩
  have step (i j : Fin (m + 1)) (hij : i < j) : 8 * r ≤ coord j - coord i := by
    have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    dsimp [coord]
    linarith [mul_le_mul_of_nonneg_left hij' hr.le]
  have sep (i j : Fin (m + 1)) (h : |coord i - coord j| < 8 * r) : i = j := by
    rcases lt_trichotomy i j with hij | hij | hij
    · linarith [(abs_lt.mp h).1, step i j hij]
    · exact hij
    · linarith [(abs_lt.mp h).2, step j i hij]
  let E : Fin ((m + 1) * (m + 1)) ≃ Fin (m + 1) × Fin (m + 1) := finProdFinEquiv.symm
  let x (i) : ℂ := ⟨coord (E i).1, coord (E i).2⟩
  refine ⟨(m + 1) * (m + 1), by positivity, ?_, x, ?_, ?_⟩
  · push_cast
    calc
      _ ≤ (((m : ℝ) + 1) * (20 * r)) ^ 2 := by gcongr
      _ = _ := by ring
  · intro i z hz
    change ‖z - x i‖ < 4 * r at hz
    change ‖z - 0‖ < R / 2
    have hxi : ‖x i‖ ≤ 4 * r * m + 4 * r * m :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (bound _) (bound _))
    rw [sub_zero]
    linarith [norm_le_norm_sub_add z (x i)]
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    change ‖z - x i‖ < 4 * r at hi
    change ‖z - x j‖ < 4 * r at hj
    rw [norm_sub_rev] at hi
    have htriangle := dist_triangle (x i) z (x j)
    simp only [dist_eq_norm] at htriangle
    have hdist : ‖x i - x j‖ < 8 * r := by linarith
    apply hij
    apply E.injective
    exact Prod.ext (sep _ _ ((Complex.abs_re_le_norm _).trans_lt hdist))
      (sep _ _ ((Complex.abs_im_le_norm _).trans_lt hdist))

/-- With a fixed disk and arcs, a uniform local switch estimate gives the bulk
upper bound at well-separated scales, for either color. -/
theorem upper_of_local (meet : Crossing D I) (c : Bool) (p : unitInterval)
    {r R c₀ : ℝ} (hr : 0 < r) (hscale : 40 * r ≤ R) (hc₀ : 0 < c₀)
    (hprob : ∀ x : ℂ, openDisk x (4 * r) ⊆ openDisk 0 (R / 2) →
      c₀ * alphaArm T p (word c) r R ≤ (T.percMeasure p).real
        (switchIn D I c (openDisk x (4 * r)))) :
    alphaArm T p (word c) r R ≤ 400 / c₀ * (r / R) ^ 2 := by
  obtain ⟨M, hM, hsize, x, hsub, hd⟩ := exists_disk_packing hr hscale
  have hR : 0 < R := by linarith
  have hm : 0 < (M : ℝ) := by positivity
  refine (packing meet c p hM hd hc₀ (fun i => hprob (x i) (hsub i))).trans ?_
  field_simp
  linarith

/-! ## Deriving the crossing property for the disk of a simple primal cycle

Work modulo two. A closed edge marking (even sum around each triangle) is a vertex
gradient, by dual connectivity and the disk Euler formula. For a walk closed up along
a boundary arc, its integral on edge markings therefore depends only on the triangle
sums. This gives a parity on faces that is constant around every vertex off the walk
and takes different values at the two alternating boundary endpoints.
-/

namespace Disk

variable {F : Finset T.F} {t u : T.F} {j k : Fin 3}

private abbrev K := ZMod 2

private lemma twice (x : K) : x + x = 0 := by revert x; decide

private def edge (T : PeriodicTriangulation) (t : T.F) (j : Fin 3) : Sym2 T.V :=
  s(T.triVerts t (j + 1), T.triVerts t (j + 2))

private lemma edge_mem (ht : t ∈ F) (j : Fin 3) :
    edge T t j ∈ T.edgesOfFaces F :=
  (T.mem_edgesOfFaces_iff F _).mpr ⟨t, ht, j, rfl⟩

lemma adj_of_mem {x y : T.V} (h : s(x,y) ∈ T.edgesOfFaces F) : T.G.Adj x y := by
  obtain ⟨t, _, j, he⟩ := (T.mem_edgesOfFaces_iff F _).mp h
  have ha := T.tri_adj t (j + 1) (j + 2) (by fin_cases j <;> decide)
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ha
  · exact ha.symm

/-- Exactly the edges carried by at least one face of the patch. -/
def region (T : PeriodicTriangulation) (F : Finset T.F) : Region T where
  vertices := T.vertsOfFaces F
  graph := {
    Adj := fun x y => s(x,y) ∈ T.edgesOfFaces F
    symm := ⟨fun x y h => by rwa [Sym2.eq_swap]⟩
    loopless := ⟨fun x h => (adj_of_mem h).ne rfl⟩ }
  primal := fun _ _ h => adj_of_mem h

private lemma edge_eq (h : edge T t j = edge T u k) :
    (u, k) = (t, j) ∨ (u, k) = T.oppFace (t, j) := by
  have ha := T.tri_adj t (j + 1) (j + 2) (by fin_cases j <;> decide)
  rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ((T.edge_two_faces ha).unique (y₁ := (u, k)) (y₂ := (t, j))
      ⟨h₁.symm, h₂.symm⟩ ⟨rfl, rfl⟩)
  · exact Or.inr ((T.edge_two_faces ha.symm).unique (y₁ := (u, k))
      (y₂ := T.oppFace (t, j)) ⟨h₂.symm, h₁.symm⟩
      ⟨T.oppFace_verts_1 _ _, T.oppFace_verts_2 _ _⟩)

private def flux (T : PeriodicTriangulation) (w : Sym2 T.V → K) (t : T.F) : K :=
  ∑ j : Fin 3, w (edge T t j)

private lemma flux_add (w w' : Sym2 T.V → K) (t : T.F) :
    flux T (w + w') t = flux T w t + flux T w' t := by
  simp [flux, Finset.sum_add_distrib]

private lemma flux_eq {w w' : Sym2 T.V → K}
    (h : ∀ e ∈ T.edgesOfFaces F, w e = w' e) (ht : t ∈ F) :
    flux T w t = flux T w' t :=
  Finset.sum_congr rfl (fun j _ => h _ (edge_mem ht j))

private def spike (e : Sym2 T.V) : Sym2 T.V → K := fun f => if e = f then 1 else 0

private def unitFace (T : PeriodicTriangulation) (t : T.F) (s : T.F) : K :=
  if t = s then 1 else 0

private lemma flux_spike (T : PeriodicTriangulation) (t : T.F) (j : Fin 3) (s : T.F) :
    flux T (spike (edge T t j)) s =
      unitFace T t s + unitFace T (T.oppFace (t, j)).1 s := by
  have he (k : Fin 3) : spike (edge T t j) (edge T s k) =
      (if t = s ∧ j = k then 1 else 0) +
      (if (T.oppFace (t, j)).1 = s ∧ (T.oppFace (t, j)).2 = k then 1 else 0) := by
    by_cases h : edge T t j = edge T s k
    · rcases edge_eq h with h' | h'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        simp [spike, T.oppFace_ne_face]
      · have hs := congrArg Prod.fst h'
        have hk := congrArg Prod.snd h'
        dsimp only at hs hk
        rw [ite_eq_right (fun hts => (T.oppFace_ne_face t j) (hs.symm.trans hts.1.symm)),
          ite_eq_left ⟨hs.symm, hk.symm⟩]
        simp [spike, h]
    · have h₁ : ¬ (t = s ∧ j = k) := by rintro ⟨rfl, rfl⟩; exact h rfl
      have h₂ : ¬ ((T.oppFace (t, j)).1 = s ∧ (T.oppFace (t, j)).2 = k) := by
        rintro ⟨rfl, rfl⟩
        apply h
        unfold edge
        rw [T.oppFace_verts_1, T.oppFace_verts_2, Sym2.eq_swap]
      simp [spike, h, h₁, h₂]
  unfold flux
  simp_rw [he, Finset.sum_add_distrib]
  simp [ite_and, unitFace, Finset.sum_ite_irrel]

private lemma dual_induction (hd : (T.dualGraphOn F).Connected)
    (P : T.F → Prop) (ht : t ∈ F) (h : P t)
    (step : ∀ a ∈ F, ∀ i, (T.oppFace (a, i)).1 ∈ F → P a → P (T.oppFace (a, i)).1)
    (hu : u ∈ F) : P u := by
  have aux {a b : ↥F} (p : (T.dualGraphOn F).Walk a b) : P a.val → P b.val := by
    induction p with
    | nil => exact id
    | @cons a b _ hab _ ih =>
      intro hpa
      apply ih
      rcases hab.2 with ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [← hi]
        exact step _ a.property i (hi.symm ▸ b.property) hpa
      · have hi' : (T.oppFace (a.val, (T.oppFace (b.val, i)).2)).1 = b.val := by
          rw [← hi, Prod.mk.eta, T.oppFace_invol]
        rw [← hi']
        exact step _ a.property _ (hi'.symm ▸ b.property) hpa
  obtain ⟨p⟩ := hd.preconnected ⟨t, ht⟩ ⟨u, hu⟩
  exact aux p h

/-- Marking a single boundary edge gives odd sum on just one face. Move this defect
to any desired face along a dual path by toggling each crossed edge. -/
private lemma single_flux (hd : (T.dualGraphOn F).Connected)
    (ht : t ∈ F) (hout : (T.oppFace (t, j)).1 ∉ F) (hu : u ∈ F) :
    ∃ w : Sym2 T.V → K, ∀ s ∈ F, flux T w s = unitFace T u s := by
  refine dual_induction hd
    (fun a => ∃ w : Sym2 T.V → K, ∀ s ∈ F, flux T w s = unitFace T a s) ht ?_ ?_ hu
  · refine ⟨spike (edge T t j), fun s hs => ?_⟩
    rw [flux_spike, show unitFace T (T.oppFace (t, j)).1 s = 0 from
      ite_eq_right (fun h : (T.oppFace (t, j)).1 = s => hout (h.symm ▸ hs)), add_zero]
  · rintro a _ i _ ⟨w, hw⟩
    refine ⟨w + spike (edge T a i), fun s hs => ?_⟩
    rw [flux_add, hw s hs, flux_spike, ← add_assoc, twice, zero_add]

private lemma flux_surjective (hd : (T.dualGraphOn F).Connected)
    (ht : t ∈ F) (hout : (T.oppFace (t, j)).1 ∉ F) (y : ↥F → K) :
    ∃ w : Sym2 T.V → K, ∀ s : ↥F, flux T w s.val = y s := by
  classical
  choose W hW using fun a : ↥F => single_flux hd ht hout a.property
  refine ⟨fun e => ∑ a : ↥F, y a * W a e, fun s => ?_⟩
  unfold flux
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  change ∑ a : ↥F, y a * flux T (W a) s.val = y s
  simp_rw [hW _ _ s.property]
  simp [unitFace]

/-- A function constant across all edges stays constant even after discarding one
vertex. Each triangle retains at least one vertex of any shared edge. -/
private lemma constant (hd : (T.dualGraphOn F).Connected)
    (P : T.V → Prop) (f : T.V → K)
    (keep : ∀ x y, s(x,y) ∈ T.edgesOfFaces F → P x ∨ P y)
    (same : ∀ x y, s(x,y) ∈ T.edgesOfFaces F → P x → P y → f x = f y)
    {x y : T.V} (hx : x ∈ T.vertsOfFaces F) (hy : y ∈ T.vertsOfFaces F)
    (hx' : P x) (hy' : P y) : f x = f y := by
  obtain ⟨a, ha, i, rfl⟩ := (T.mem_vertsOfFaces_iff _ _).mp hx
  obtain ⟨b, hb, k, rfl⟩ := (T.mem_vertsOfFaces_iff _ _).mp hy
  have local_eq (u : T.F) (hu : u ∈ F) (m n : Fin 3) (hm : P (T.triVerts u m))
      (hn : P (T.triVerts u n)) : f (T.triVerts u m) = f (T.triVerts u n) := by
    by_cases hmn : m = n
    · rw [hmn]
    apply same _ _ _ hm hn
    have h0 := edge_mem hu 0
    have h1 := edge_mem hu 1
    have h2 := edge_mem hu 2
    fin_cases m <;> fin_cases n <;>
      first | exact (hmn rfl).elim | exact h0 | exact h1 | exact h2 |
        rw [Sym2.eq_swap]; first | exact h0 | exact h1 | exact h2
  let prop (u : T.F) := ∀ n, P (T.triVerts u n) → f (T.triVerts a i) = f (T.triVerts u n)
  refine dual_induction hd prop ha (fun n hn => local_eq a ha i n hx' hn) ?_ hb k hy'
  intro u hu m hnext heq n hn
  rcases keep _ _ (edge_mem hu m) with hp | hp
  · have h := T.oppFace_verts_2 u m
    refine (heq _ hp).trans ?_
    rw [← h]
    exact local_eq _ hnext _ n (h.symm ▸ hp) hn
  · have h := T.oppFace_verts_1 u m
    refine (heq _ hp).trans ?_
    rw [← h]
    exact local_eq _ hnext _ n (h.symm ▸ hp) hn

private def grad (f : T.V → K) : Sym2 T.V → K :=
  Sym2.lift ⟨fun a b => f a + f b, fun _ _ => add_comm _ _⟩

private lemma grad_edge (f : T.V → K) (a b : T.V) :
    grad (T := T) f s(a,b) = f a + f b := rfl

private lemma flux_grad (f : T.V → K) (t : T.F) :
    flux T (grad (T := T) f) t = 0 := by
  have h : ∀ x y z : K, (y + z) + (z + x) + (x + y) = 0 := by decide
  rw [flux, Fin.sum_univ_three]
  exact h (f (T.triVerts t 0)) (f (T.triVerts t 1)) (f (T.triVerts t 2))

private lemma verts_of_edge {x y : T.V} (h : s(x,y) ∈ T.edgesOfFaces F) :
    x ∈ T.vertsOfFaces F ∧ y ∈ T.vertsOfFaces F := by
  obtain ⟨t, ht, j, he⟩ := (T.mem_edgesOfFaces_iff F _).mp h
  have hmem (i) := (T.mem_vertsOfFaces_iff F (T.triVerts t i)).mpr ⟨t, ht, i, rfl⟩
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨hmem _, hmem _⟩

private def extend {V : Type} [DecidableEq V] {S : Finset V} (f : ↥S → K) (x : V) : K :=
  if h : x ∈ S then f ⟨x, h⟩ else 0

/-- Counting proof of exactness. Encode a vertex potential and prescribed triangle
sums by an edge marking together with the value at a base vertex. Euler gives equal
cardinalities, and dual connectivity gives injectivity. -/
private lemma exactness (hd : (T.dualGraphOn F).Connected)
    (heuler : (T.vertsOfFaces F).card + F.card = (T.edgesOfFaces F).card + 1)
    (ht : t ∈ F) (hout : (T.oppFace (t, j)).1 ∉ F)
    (w : Sym2 T.V → K) (hw : ∀ s ∈ F, flux T w s = 0) :
    ∃ f : T.V → K, ∀ x y, s(x,y) ∈ T.edgesOfFaces F → w s(x,y) = f x + f y := by
  classical
  let V := T.vertsOfFaces F
  let E := T.edgesOfFaces F
  let b : ↥V := ⟨T.triVerts t 0, (T.mem_vertsOfFaces_iff F _).mpr ⟨t, ht, 0, rfl⟩⟩
  choose W hW using flux_surjective hd ht hout
  let mark (f : ↥V → K) (z : ↥F → K) := grad (T := T) (extend f) + W z + W 0
  have out (f : ↥V → K) (z : ↥F → K) (s : ↥F) : flux T (mark f z) s.val = z s := by
    simp [mark, flux_add, flux_grad, hW]
  let encode : ((↥V → K) × (↥F → K)) → ((↥E → K) × K) :=
    fun a => (fun e => mark a.1 a.2 e.val, a.1 b)
  have card : Fintype.card ((↥V → K) × (↥F → K)) = Fintype.card ((↥E → K) × K) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, V, E, ← pow_add,
      heuler, pow_succ]
  have hinj : Function.Injective encode := by
    rintro ⟨f, z⟩ ⟨g, z'⟩ heq
    have hm (e) (he : e ∈ E) : mark f z e = mark g z' e :=
      congrFun (congrArg Prod.fst heq) ⟨e, he⟩
    have hz : z = z' := by
      ext s
      rw [← out f z s, ← out g z' s]
      exact flux_eq hm s.property
    subst z'
    have hb : f b = g b := congrArg Prod.snd heq
    let diff := extend f + extend g
    have hconst (x y : T.V) (hxy : s(x,y) ∈ E) : diff x = diff y := by
      have h := hm _ hxy
      simp only [mark, Pi.add_apply, add_left_inj, grad_edge] at h
      have cancel : ∀ a b c d : K, a + b = c + d → a + c = b + d := by decide
      exact cancel _ _ _ _ h
    refine Prod.ext (funext fun x => ?_) rfl
    have h := constant hd (fun _ => True) diff (fun _ _ _ => Or.inl trivial)
      (fun _ _ he _ _ => hconst _ _ he) x.property b.property trivial trivial
    simp only [diff, Pi.add_apply, extend, x.property, b.property, dite_true, Subtype.coe_eta,
      hb, twice] at h
    exact (show ∀ a b : K, a + b = 0 → a = b by decide) _ _ h
  obtain ⟨⟨f, z⟩, hf⟩ :=
    ((Fintype.bijective_iff_injective_and_card encode).mpr ⟨hinj, card⟩).2
      (fun e => w e.val, 0)
  have hm (e) (he : e ∈ E) : mark f z e = w e :=
    congrFun (congrArg Prod.fst hf) ⟨e, he⟩
  have hz : z = 0 := by
    funext s
    exact (out f z s).symm.trans ((flux_eq hm s.property).trans (hw _ s.property))
  subst z
  refine ⟨extend f, fun x y hxy => ?_⟩
  rw [← hm _ hxy]
  simp [mark, grad_edge, add_assoc, twice]

private lemma triangle_even {V : Type} [DecidableEq V] (x : V) (p : Fin 3 → V)
    (hinj : Function.Injective p) (a : K) :
    (∑ j : Fin 3, if x ∈ s(p (j+1),p (j+2)) then a else 0) = 0 := by
  by_cases hx : ∃ i, x = p i
  · obtain ⟨i, rfl⟩ := hx
    fin_cases i <;> simp [Fin.sum_univ_three, Sym2.mem_iff, hinj.eq_iff, twice]
  · push Not at hx
    simp [Sym2.mem_iff, hx]

/-- If two faces across each interior edge incident to `x` agree, all faces at
`x` agree. This also proves the needed local connectivity at boundary vertices,
without assuming a separate geometric fan theorem. -/
private lemma star_constant (hd : (T.dualGraphOn F).Connected)
    (heuler : (T.vertsOfFaces F).card + F.card = (T.edgesOfFaces F).card + 1)
    (ht : t ∈ F) (hout : (T.oppFace (t, j)).1 ∉ F)
    (g : T.F → K) (x : T.V)
    (hstep : ∀ a ∈ F, ∀ i, x ∈ edge T a i → (T.oppFace (a, i)).1 ∈ F →
      g a = g (T.oppFace (a, i)).1) :
    ∃ z : K, ∀ a ∈ F, ∀ i, x ∈ edge T a i → g a = z := by
  classical
  let carries (e : Sym2 T.V) (a : T.F) := a ∈ F ∧ ∃ i, edge T a i = e
  let w (e : Sym2 T.V) : K :=
    if x ∈ e then (if h : ∃ a, carries e a then g h.choose else 0) else 0
  have hw (a) (ha : a ∈ F) (i) :
      w (edge T a i) = if x ∈ edge T a i then g a else 0 := by
    unfold w
    split
    next hx =>
      have h : ∃ b, carries (edge T a i) b := ⟨a, ha, i, rfl⟩
      rw [dite_eq_left h]
      obtain ⟨hb, l, hl⟩ := h.choose_spec
      rcases edge_eq hl.symm with he | he
      · exact congrArg g (congrArg Prod.fst he)
      · have he' : h.choose = (T.oppFace (a, i)).1 := congrArg Prod.fst he
        rw [he']
        exact (hstep a ha i hx (he' ▸ hb)).symm
    rfl
  have closed (a) (ha : a ∈ F) : flux T w a = 0 := by
    unfold flux
    simp_rw [hw a ha]
    exact triangle_even x (T.triVerts a) (T.triVerts_injective a) (g a)
  obtain ⟨f, hf⟩ := exactness hd heuler ht hout w closed
  have same (y z) (he : s(y,z) ∈ T.edgesOfFaces F) (hy : y ≠ x) (hz : z ≠ x) :
      f y = f z := by
    have h := hf y z he
    simp only [w, Sym2.mem_iff, Ne.symm hy, Ne.symm hz, or_self, ite_false] at h
    exact (show ∀ a b : K, 0 = a + b → a = b by decide) _ _ h
  have keep (y z) (he : s(y,z) ∈ T.edgesOfFaces F) : y ≠ x ∨ z ≠ x := by
    by_cases h : y = x
    · exact Or.inr (h ▸ (adj_of_mem he).ne.symm)
    · exact Or.inl h
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ T.vertsOfFaces F, y ≠ x := by
    have h := edge_mem ht j
    rcases keep _ _ h with h' | h'
    · exact ⟨_, (verts_of_edge h).1, h'⟩
    · exact ⟨_, (verts_of_edge h).2, h'⟩
  refine ⟨f x + f y, fun a ha i hx => ?_⟩
  obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hx
  have he : s(x,z) ∈ T.edgesOfFaces F := hz ▸ edge_mem ha i
  have heq := hw a ha i
  rw [ite_eq_left hx, hz, hf _ _ he] at heq
  exact heq.symm.trans (congrArg (f x + ·) (constant hd (· ≠ x) f keep same
    (verts_of_edge he).2 hy (adj_of_mem he).ne.symm hy'))

/-- Evaluate the closed walk on markings with a single face defect. Across each
edge the two resulting face parities sum to the walk's edge multiplicity mod two,
with exterior parity zero. -/
private lemma face_parity (hd : (T.dualGraphOn F).Connected)
    (heuler : (T.vertsOfFaces F).card + F.card = (T.edgesOfFaces F).card + 1)
    (ht : t ∈ F) (hout : (T.oppFace (t, j)).1 ∉ F)
    (Φ : (Sym2 T.V → K) → K) (hadd : ∀ w w', Φ (w + w') = Φ w + Φ w')
    (hgrad : ∀ (w : Sym2 T.V → K) (f : T.V → K),
      (∀ x y, s(x,y) ∈ T.edgesOfFaces F → w s(x,y) = f x + f y) → Φ w = 0) :
    ∃ g : T.F → K, (∀ a, a ∉ F → g a = 0) ∧
      ∀ a ∈ F, ∀ i, Φ (spike (edge T a i)) = g a + g (T.oppFace (a, i)).1 := by
  classical
  have hW (a : T.F) : ∃ w : Sym2 T.V → K, (a ∉ F → w = 0) ∧
      ∀ s ∈ F, flux T w s = unitFace T a s := by
    by_cases ha : a ∈ F
    · obtain ⟨w, hw⟩ := single_flux hd ht hout ha
      exact ⟨w, fun h => (h ha).elim, hw⟩
    · refine ⟨0, fun _ => rfl, fun s hs => ?_⟩
      have hne : a ≠ s := fun h => ha (h.symm ▸ hs)
      simp [flux, unitFace, hne]
  choose W hW using hW
  refine ⟨fun a => Φ (W a), ?_, ?_⟩
  · intro a ha
    change Φ (W a) = 0
    rw [(hW a).1 ha]
    exact hgrad 0 0 (by simp)
  intro a _ i
  let b := (T.oppFace (a, i)).1
  let w := spike (edge T a i) + (W a + W b)
  have hclosed (s) (hs : s ∈ F) : flux T w s = 0 := by
    unfold w
    rw [flux_add, flux_add, flux_spike, (hW a).2 _ hs, (hW b).2 _ hs]
    exact twice _
  obtain ⟨f, hf⟩ := exactness hd heuler ht hout w hclosed
  have h := hgrad w f hf
  unfold w at h
  rw [hadd, hadd] at h
  exact (show ∀ x y : K, x + y = 0 → x = y by decide) _ _ h

private def integral {a b : T.V} (p : (region T F).graph.Walk a b) (w : Sym2 T.V → K) : K :=
  (p.edges.map w).sum

private lemma integral_add {a b : T.V} (p : (region T F).graph.Walk a b)
    (w w' : Sym2 T.V → K) : integral p (w + w') = integral p w + integral p w' := by
  induction p with
  | nil => simp [integral]
  | cons h p ih =>
    simp only [integral, Walk.edges_cons, List.map_cons, List.sum_cons, Pi.add_apply] at ih ⊢
    rw [ih]
    abel

private lemma integral_grad {a b : T.V} (p : (region T F).graph.Walk a b)
    {w : Sym2 T.V → K} {f : T.V → K}
    (hw : ∀ x y, s(x,y) ∈ T.edgesOfFaces F → w s(x,y) = f x + f y) :
    integral p w = f a + f b := by
  induction p with
  | nil => simp [integral, twice]
  | @cons x y z h p ih =>
    change w s(x,y) + integral p w = _
    rw [ih, hw x y h, add_assoc, ← add_assoc (f y), twice, zero_add]

private lemma integral_spike {a b x : T.V} (p : (region T F).graph.Walk a b)
    {e : Sym2 T.V} (hx : x ∈ e) (h : x ∉ p.support) : integral p (spike e) = 0 := by
  induction p with
  | nil => simp [integral]
  | @cons u v _ huv p ih =>
    have hn : e ≠ s(u,v) := by
      intro he
      rw [he, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact h (Walk.start_mem_support _)
      · exact h (List.mem_cons_of_mem _ p.start_mem_support)
    change spike e s(u,v) + integral p (spike e) = _
    rw [ih (fun hx => h (List.mem_cons_of_mem _ hx))]
    simp [spike, hn]

/-- A boundary segment indexed in order. Its consecutive edges belong to the disk
on the left and have no disk face on the right. -/
structure Boundary (T : PeriodicTriangulation) (F : Finset T.F) (n : ℕ)
    (B : ℕ → T.V) : Prop where
  inj : ∀ i < n, ∀ j < n, B i = B j → i = j
  side : ∀ i < n, ∃ a ∈ F, ∃ k : Fin 3,
    (T.oppFace (a, k)).1 ∉ F ∧ B i = T.triVerts a (k + 1) ∧ B (i+1) = T.triVerts a (k + 2)

variable {n : ℕ} {B : ℕ → T.V}

private def sideAt (T : PeriodicTriangulation) (B : ℕ → T.V) (i : ℕ) :=
  s(B i, B (i + 1))

private lemma Boundary.side_spec (h : Boundary T F n B) {i} (hi : i < n) :
    ∃ a ∈ F, ∃ k : Fin 3, (T.oppFace (a, k)).1 ∉ F ∧ sideAt T B i = edge T a k := by
  obtain ⟨a, ha, k, ho, hx, hy⟩ := h.side i hi
  exact ⟨a, ha, k, ho, by rw [sideAt, hx, hy]; rfl⟩

private lemma Boundary.side_mem (h : Boundary T F n B) {i} (hi : i < n) :
    sideAt T B i ∈ T.edgesOfFaces F := by
  obtain ⟨a, ha, k, _, he⟩ := h.side_spec hi
  exact he.symm ▸ edge_mem ha k

private lemma Boundary.side_inj (h : Boundary T F n B) {i l} (hi : i < n) (hl : l < n)
    (he : sideAt T B i = sideAt T B l) : i = l := by
  obtain ⟨a, ha, k, hout, h₁, h₂⟩ := h.side i hi
  obtain ⟨b, hb, m, _, h₃, h₄⟩ := h.side l hl
  have eq : edge T a k = edge T b m := by
    unfold sideAt at he
    rw [h₁, h₂, h₃, h₄] at he
    exact he
  rcases edge_eq eq with heq | heq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact h.inj i hi l hl (h₁.trans h₃.symm)
  · exact (hout ((congrArg Prod.fst heq : b = (T.oppFace (a, k)).1) ▸ hb)).elim

/-- For disjoint walks, closing the first along an interval of the boundary gives
the same parity at both ends of the second. We use half-open intervals of edge
indices, so the last vertex of the boundary traversal may repeat the first. -/
private lemma Boundary.parity (h : Boundary T F n B)
    (hd : (T.dualGraphOn F).Connected)
    (heuler : (T.vertsOfFaces F).card + F.card = (T.edgesOfFaces F).card + 1)
    {a d : ℕ} (had : a < d) (hdn : d ≤ n)
    (p : (region T F).graph.Walk (B a) (B d)) :
    ∃ g : T.F → K, (∀ i < n, ∀ u ∈ F, ∀ k, sideAt T B i = edge T u k →
      (T.oppFace (u, k)).1 ∉ F →
      (∃ x ∈ sideAt T B i, x ∉ p.support) →
      g u = if i ∈ Finset.Ico a d then 1 else 0) ∧
      (∀ x ∉ p.support, ∃ z : K, ∀ u ∈ F, ∀ k, x ∈ edge T u k → g u = z) := by
  classical
  let Φ (w : Sym2 T.V → K) := integral p w + ∑ i ∈ Finset.Ico a d, w (sideAt T B i)
  have hadd (w w') : Φ (w + w') = Φ w + Φ w' := by
    simp only [Φ, integral_add, Pi.add_apply, Finset.sum_add_distrib]
    abel
  have hgrad (w : Sym2 T.V → K) (f : T.V → K)
      (hw : ∀ x y, s(x,y) ∈ T.edgesOfFaces F → w s(x,y) = f x + f y) : Φ w = 0 := by
    have hs : (∑ i ∈ Finset.Ico a d, w (sideAt T B i)) = f (B d) - f (B a) := by
      rw [← Finset.sum_Ico_sub (fun i => f (B i)) had.le]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := (Finset.mem_Ico.mp hi).2.trans_le hdn
      exact (hw _ _ (h.side_mem hi')).trans
        ((show ∀ x y : K, x + y = y - x by decide) _ _)
    unfold Φ
    rw [integral_grad p hw, hs]
    exact (show ∀ x y : K, x + y + (y - x) = 0 by decide) _ _
  obtain ⟨t, ht, j, hout, _⟩ := h.side_spec (had.trans_le hdn)
  obtain ⟨g, hg, jump⟩ := face_parity hd heuler ht hout Φ hadd hgrad
  refine ⟨g, ?_, ?_⟩
  · rintro i hi u hu k he ho ⟨x, hx, hxp⟩
    have heq := jump u hu k
    rw [hg _ ho, add_zero, ← he] at heq
    rw [← heq]
    unfold Φ
    rw [integral_spike p hx hxp, zero_add]
    calc
      _ = ∑ l ∈ Finset.Ico a d, if i = l then (1 : K) else 0 := by
        apply Finset.sum_congr rfl
        intro l hl
        have hl' := (Finset.mem_Ico.mp hl).2.trans_le hdn
        have hiff : sideAt T B i = sideAt T B l ↔ i = l :=
          ⟨h.side_inj hi hl', fun h => congrArg (sideAt T B) h⟩
        simp only [spike, hiff]
      _ = _ := by simp
  · intro x hx
    refine star_constant hd heuler ht hout g x ?_
    intro u hu k hxk ho
    have heq := jump u hu k
    have hz (i) (hi : i ∈ Finset.Ico a d) :
        spike (edge T u k) (sideAt T B i) = 0 := by
      apply ite_eq_right
      intro he
      obtain ⟨b, hb, m, hbout, hb'⟩ := h.side_spec ((Finset.mem_Ico.mp hi).2.trans_le hdn)
      rcases edge_eq (he.trans hb').symm with he' | he'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
        exact hbout ho
      · exact hbout ((congrArg Prod.fst he' : u = (T.oppFace (b, m)).1) ▸ hu)
    unfold Φ at heq
    rw [integral_spike p hxk hx, Finset.sum_eq_zero hz, add_zero] at heq
    exact (show ∀ a b : K, 0 = a + b → a = b by decide) _ _ heq

/-- Alternating endpoints force vertex intersection in a triangulated patch with
disk Euler characteristic and connected dual. The paths can touch the boundary
elsewhere. Neither path has to stay in the open interior. -/
theorem Boundary.pathsMeet (h : Boundary T F n B)
    (hd : (T.dualGraphOn F).Connected)
    (heuler : (T.vertsOfFaces F).card + F.card = (T.edgesOfFaces F).card + 1)
    {a b d e : ℕ} (hab : a < b) (hbd : b < d) (hde : d < e) (hen : e ≤ n) :
    PathsMeet (region T F) (B a) (B b) (B d) (B e) := by
  intro p q _ _ _ _
  by_contra hnone
  have hdis : ∀ x ∈ q.support, x ∉ p.support :=
    fun x hx hp => hnone ⟨x, hp, hx⟩
  obtain ⟨g, sides, stars⟩ := h.parity hd heuler (hab.trans hbd) (hde.le.trans hen) p
  let one (x : T.V) := ∀ u ∈ F, ∀ i, x ∈ edge T u i → g u = 1
  have start : one (B b) := by
    have hbp := hdis _ q.start_mem_support
    obtain ⟨z, hz⟩ := stars _ hbp
    have hb : b < n := by omega
    obtain ⟨u, hu, k, ho, he⟩ := h.side_spec hb
    have hx : B b ∈ sideAt T B b := Sym2.mem_mk_left _ _
    have hgu := sides _ hb u hu k he ho ⟨_, hx, hbp⟩
    rw [ite_eq_left (Finset.mem_Ico.mpr ⟨hab.le, hbd⟩)] at hgu
    have hz1 := (hz u hu k (he ▸ hx)).symm.trans hgu
    exact fun t ht i hi => (hz t ht i hi).trans hz1
  have propagate {x y : T.V} (w : (region T F).graph.Walk x y)
      (avoid : ∀ z ∈ w.support, z ∉ p.support) (hx : one x) : one y := by
    induction w with
    | nil => exact hx
    | @cons x y z hxy w ih =>
      have avoid' : ∀ a ∈ w.support, a ∉ p.support :=
        fun a ha => avoid a (List.mem_cons_of_mem _ ha)
      apply ih avoid'
      obtain ⟨l, hl⟩ := stars y (avoid' _ w.start_mem_support)
      obtain ⟨u, hu, i, he⟩ := (T.mem_edgesOfFaces_iff F s(x,y)).mp hxy
      have he' : edge T u i = s(x,y) := he
      have hgu := hx u hu i (he'.symm ▸ Sym2.mem_mk_left x y)
      have hl1 := (hl u hu i (he'.symm ▸ Sym2.mem_mk_right x y)).symm.trans hgu
      exact fun t ht k hk => (hl t ht k hk).trans hl1
  have finish := propagate q hdis start
  have hi : e - 1 < n := by omega
  obtain ⟨u, hu, k, ho, he⟩ := h.side_spec hi
  have hx : B e ∈ sideAt T B (e - 1) := by
    rw [sideAt, Nat.sub_add_cancel (by omega : 1 ≤ e)]
    exact Sym2.mem_mk_right _ _
  have hgu := sides _ hi u hu k he ho ⟨_, hx, hdis _ q.end_mem_support⟩
  have hnot : e - 1 ∉ Finset.Ico a d := by simp; omega
  rw [ite_eq_right hnot] at hgu
  exact one_ne_zero ((finish u hu k (he ▸ hx)).symm.trans hgu)

/-- Reading the primal boundary cycle from any chosen corner. The vertex at the
final index `cyc.length` agrees with the first one. -/
def boundaryAt {cyc : List T.V} (hc : T.IsSimplePrimalCycle cyc) (start i : ℕ) : T.V :=
  cyc[(i + start) % cyc.length]'(Nat.mod_lt _ (by have := hc.1; omega))

/-- The exact boundary result for the faces inside a primal cycle supplies the
oriented boundary required by the parity proof, with an arbitrary starting corner. -/
theorem boundary_of_cycle {cyc : List T.V} (hc : T.IsSimplePrimalCycle cyc)
    (hccw : IsLexMaxCCW (cyc.map T.pos)) (start : ℕ) :
    Boundary T (T.interiorFaces cyc) cyc.length (boundaryAt hc start) := by
  have hpos : 0 < cyc.length := by have := hc.1; omega
  constructor
  · intro i hi l hl h
    have hn := (T.isSimplePrimalCycle_rotate hc start).2.1
    have hi' : i < (cyc.rotate start).length := by simpa using hi
    have hl' : l < (cyc.rotate start).length := by simpa using hl
    have he : (cyc.rotate start)[i] = (cyc.rotate start)[l] := by
      rw [List.getElem_rotate, List.getElem_rotate]
      exact h
    exact (List.Nodup.getElem_inj_iff hn).mp he
  · intro i hi
    let a : Fin cyc.length := ⟨(i + start) % cyc.length, Nat.mod_lt _ hpos⟩
    obtain ⟨ht, ho⟩ := (T.exact_boundary_interiorFaces hc hccw).1 a
    obtain ⟨h₁, h₂⟩ := (T.edge_two_faces (hc.2.2 a)).choose_spec.1
    refine ⟨_, ht, _, ho, h₁.symm, Eq.trans ?_ h₂.symm⟩
    unfold boundaryAt
    have heq : (i + 1 + start) % cyc.length = (a.val + 1) % cyc.length := by
      change _ = ((i + start) % cyc.length + 1) % cyc.length
      rw [Nat.mod_add_mod, Nat.add_right_comm]
    simp only [heq]

/-- Unconditional crossing for the actual primal disk of a simple CCW cycle. -/
theorem pathsMeet_of_cycle {cyc : List T.V} (hc : T.IsSimplePrimalCycle cyc)
    (hccw : IsLexMaxCCW (cyc.map T.pos)) (start : ℕ)
    {a b d e : ℕ} (hab : a < b) (hbd : b < d) (hde : d < e) (hen : e ≤ cyc.length) :
    PathsMeet (region T (T.interiorFaces cyc))
      (boundaryAt hc start a) (boundaryAt hc start b)
      (boundaryAt hc start d) (boundaryAt hc start e) := by
  obtain ⟨heuler, hd⟩ := T.interiorFaces_disk_properties _ cyc rfl hc hccw
  exact (boundary_of_cycle hc hccw start).pathsMeet hd heuler hab hbd hde hen

/-- The four consecutive boundary intervals that matter for crossing. The first
contains the two adjacent arms of the central color. The split between them can
be chosen freely because the proof uses disjointness of the paths themselves. -/
structure OrderedArcs {cyc : List T.V} (hc : T.IsSimplePrimalCycle cyc)
    (I : Fin 5 → Set T.V) (start : ℕ) (a b d : Fin (cyc.length + 1)) : Prop where
  first : I 0 ∪ I 1 ⊆ (fun i : Fin (cyc.length + 1) => boundaryAt hc start i) '' Set.Iic a
  second : I 2 ⊆ (fun i : Fin (cyc.length + 1) => boundaryAt hc start i) '' Set.Icc a b
  third : I 3 ⊆ (fun i : Fin (cyc.length + 1) => boundaryAt hc start i) '' Set.Icc b d
  last : I 4 ⊆ (fun i : Fin (cyc.length + 1) => boundaryAt hc start i) '' Set.Ici d

variable {cyc : List T.V} {hc : T.IsSimplePrimalCycle cyc}
  {start : ℕ} {a b d : Fin (cyc.length + 1)}

/-- In a primal disk with the indicated arcs no additional crossing hypothesis is needed. -/
theorem OrderedArcs.crossing (h : OrderedArcs hc I start a b d)
    (hccw : IsLexMaxCCW (cyc.map T.pos)) : Crossing (region T (T.interiorFaces cyc)) I :=
  Crossing.of_boundary (fun i => boundaryAt hc start i) a b d
    (fun _ _ _ l hij hjk hkl => pathsMeet_of_cycle hc hccw start hij hjk hkl
      (Nat.le_of_lt_succ l.isLt)) h.first h.second h.third h.last

theorem OrderedArcs.unique (h : OrderedArcs hc I start a b d)
    (hccw : IsLexMaxCCW (cyc.map T.pos))
    (hv : ω ∈ switchEvent (region T (T.interiorFaces cyc)) I c v)
    (hw : ω ∈ switchEvent (region T (T.interiorFaces cyc)) I c w) :
    v = w := by
  obtain ⟨r, hr⟩ := hv
  obtain ⟨s, hs⟩ := hw
  exact hr.unique (h.crossing hccw) hs

end Disk

/-- Full scale split for the bulk upper estimate. The disk and its five arcs must
be fixed across centers. At comparable scales even the local construction is
unnecessary. The word is `word5Poly` for `true` and `word5PolyDual` for `false`. -/
theorem bulk_upper (T : PeriodicTriangulation) (c : Bool) (p : unitInterval)
    {r R c₀ : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hc₀ : 0 < c₀)
    (hlocal : 40 * r ≤ R →
      ∃ (cyc : List T.V) (hc : T.IsSimplePrimalCycle cyc),
        IsLexMaxCCW (cyc.map T.pos) ∧
        ∃ (I : Fin 5 → Set T.V) (start : ℕ) (a b d : Fin (cyc.length + 1)),
          Disk.OrderedArcs hc I start a b d ∧
          ∀ x : ℂ, openDisk x (4 * r) ⊆ openDisk 0 (R / 2) →
            c₀ * alphaArm T p (word c) r R ≤ (T.percMeasure p).real
              (switchIn (Disk.region T (T.interiorFaces cyc)) I c (openDisk x (4 * r)))) :
    alphaArm T p (word c) r R ≤ max (400 / c₀) 1600 * (r / R) ^ 2 := by
  by_cases hscale : 40 * r ≤ R
  · obtain ⟨cyc, hc, hccw, I, start, a, b, d, ho, hp⟩ := hlocal hscale
    exact (upper_of_local (ho.crossing hccw) c p hr hscale hc₀ hp).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hR : 0 < R := hr.trans_le hrR
  have hprob : alphaArm T p (word c) r R ≤ 1 := by
    have : IsProbabilityMeasure (T.percMeasure p) := by
      unfold PeriodicTriangulation.percMeasure
      infer_instance
    unfold alphaArm
    split
    · exact le_rfl
    · exact ciSup_le fun x => (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hratio : 1 / 40 ≤ r / R := by
    rw [div_le_div_iff₀ (by norm_num) hR]
    linarith
  calc
    _ ≤ 1 := hprob
    _ = 1600 * ((1 : ℝ) / 40) ^ 2 := by norm_num
    _ ≤ 1600 * (r / R) ^ 2 := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end PercolationRSW.FiveArmSwitch
