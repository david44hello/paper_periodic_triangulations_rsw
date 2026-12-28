-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.CornerPaths

@[expose] public section

/-!
# Landing five exterior paths in a common quadrilateral

The center of the arm annulus may differ from the center of the square.
Take the first exit of each path and retain its last site in the square.
The terminal collar determines which side was hit, including the two
separate intervals on the east side.
-/

namespace PercolationRSW.FiveQuad.Aim

open MeasureTheory PeriodicTriangulation Garban.Grid.QuadDisk Annular RadialArm
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {a R : ℝ} {y : ℂ}
  {k : List T.V} {i : Fin 5} {ω : T.V → Bool} {I : Fin 5 → AngleArc}

def lane (T : PeriodicTriangulation) (a : ℝ) (y : ℂ) (A : AngleArc) : Set T.V :=
  {v | a - T.dMax ≤ ‖T.pos v-y‖ ∧ (‖T.pos v-y‖ ≤ 3*a/2 → T.pos v ∈ sector y A)}

def mouth (T : PeriodicTriangulation) (a : ℝ) (y : ℂ) (A : AngleArc) : Set T.V :=
  {v | v ∈ lane T a y A ∧ ‖T.pos v-y‖ < a}

structure Route (T : PeriodicTriangulation) (ω : T.V → Bool) (a R : ℝ) (y : ℂ)
    (A : AngleArc) (i : Fin 5) (k : List T.V) : Prop where
  length : 2 ≤ k.length
  walk : IsVertexWalk T.G k
  start : k[0] ∈ mouth T a y A
  finish : k[k.length-1] ∈ target T R i
  reaches : R ≤ ‖T.pos k[k.length-1]-y‖
  inside : ∀ v ∈ k, v ∈ disk T (2*R) ∧ v ∈ lane T a y A ∧ ω v = word5Poly i
  safe : i = 1 ∨ i = 3 → ∀ v ∈ k, v ∉ low T R

/-- The paths are indexed by the labels of the quadrilateral, whereas
the angular windows are numbered in increasing argument. -/
def approaches (T : PeriodicTriangulation) (a R : ℝ) (y : ℂ) (I : Fin 5 → AngleArc) :
    Annular.Event T :=
  {ω | ∃ k : Fin 5 → List T.V, (∀ i, Route T ω a R y (I (i-1)) i (k i)) ∧
    ∀ i j, i ≠ j → ∀ v ∈ k i, v ∉ k j}

private theorem before_exit (hR : 1000*T.dMax ≤ R) (hy : ‖y‖ ≤ R/100)
    {v w : T.V} (hadj : T.G.Adj v w) (hw : w ∉ disk T (2*R)) :
    R ≤ ‖T.pos v-y‖ := by
  have ht := collar_at_exit hR hy hadj hw
  linarith [(Annular.near_bound (Or.inr hadj) y).2, T.dMax_pos]

private theorem cut (ha : 0 < a) (ha' : 10*a ≤ R) (hR : 1000*T.dMax ≤ R) (hy : ‖y‖ ≤ R/100)
    (hn : 2 ≤ k.length) (hw : IsVertexWalk T.G k)
    (hs : ‖T.pos k[0]-y‖ < a) (he : 5*R/2 ≤ ‖T.pos k[k.length-1]-y‖)
    (hmem : ∀ v ∈ k, v ∈ lane T a y (I i) ∧ ω v = word5Poly (i+1) ∧
      ‖T.pos v-y‖ ≤ 3*R ∧ (2*(5*R/2)/3 ≤ ‖T.pos v-y‖ → T.pos v ∈ sector y (arcs i))) :
    ∃ l, (∀ z ∈ l, z ∈ k) ∧ Route T ω a R y (I i) (i+1) l := by
  let S := Finset.univ.filter fun n : Fin k.length => k[n.val] ∉ disk T (2*R)
  have hlast := hmem k[k.length-1] (List.getElem_mem _)
  have hb := beyond hR hy (hlast.2.2.2 (by linarith)) he hlast.2.2.1
  have hS : S.Nonempty := ⟨⟨k.length-1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  let n := S.min' hS
  have hout : k[n.val] ∉ disk T (2*R) := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hpre (m : ℕ) (hm : m < n.val) : k[m] ∈ disk T (2*R) := by
    by_contra h
    exact hm.not_ge (show n.val ≤ m from Finset.min'_le S ⟨m, by omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hpos : 0 < n.val := by
    by_contra! hh
    simp only [show n.val = 0 by omega] at hout
    have ht := norm_add_le (T.pos k[0]-y) y
    rw [sub_add_cancel] at ht
    exact hout (square_subset (by linarith) ⟨_, hw 0 (by omega)⟩
      ((Complex.abs_re_le_norm _).trans (by linarith)) ((Complex.abs_im_le_norm _).trans (by linarith)))
  have e : T.G.Adj k[n.val-1] k[n.val] := by
    simpa only [Nat.sub_add_cancel hpos] using hw (n.val-1) (by omega)
  have far := before_exit hR hy e hout
  have hl : 2 ≤ n.val := by
    by_contra! hh
    simp only [show n.val-1 = 0 by omega] at far
    linarith
  have ht := hmem _ (List.getElem_mem (l := k) n.isLt)
  have hand := exit hR hy e (hpre _ (by omega)) hout ht.2.2.1
    (ht.2.2.2 (collar_at_exit hR hy e hout))
  have hlen : (k.take n.val).length = n.val := List.length_take_of_le n.isLt.le
  refine ⟨k.take n.val, fun _ hz => List.mem_of_mem_take hz, ?_⟩
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    simp only [List.getElem_take]
    exact hw m (by omega)
  · simp only [List.getElem_take]
    exact ⟨(hmem _ (List.getElem_mem _)).1, hs⟩
  · simpa only [List.getElem_take, hlen] using hand
  · simpa only [List.getElem_take, hlen] using far
  · intro v hv
    have hv' := hmem v (List.mem_of_mem_take hv)
    refine ⟨?_, hv'.1, hv'.2.1⟩
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hv
    simp only [List.getElem_take]
    exact hpre m (by omega)
  · intro hi v hv hlow
    obtain ⟨_, u, hu, e⟩ := Finset.mem_filter.mp hlow.1
    have hr : 2*R < (T.pos u).re := hu
    have hheight := hlow.2
    have hx := abs_le.mp ((Complex.abs_re_le_norm _).trans hy)
    have xx := Complex.re_le_norm (T.pos v-y)
    rw [Complex.sub_re] at xx
    have hfar : 2*(5*R/2)/3 ≤ ‖T.pos v-y‖ := by linarith [edge_x (Or.inr e),T.dMax_pos]
    have he := (hmem v (List.mem_of_mem_take hv)).2.2
    obtain ⟨h₁,h₂⟩ := in_cone hy he.1 (he.2 hfar)
    rw [abs_le] at h₁ h₂
    have heq : i = 0 ∨ i = 2 := (by decide : ∀ i : Fin 5, i+1 = 1 ∨ i+1 = 3 → i=0 ∨ i=2) i hi
    rcases heq with rfl | rfl <;> norm_num [dx,dy] at h₁ h₂ <;>
      linarith [edge_x (Or.inr e),T.dMax_pos]

def labels (i : Fin 5) := word5Poly (i+1)

theorem guarded_approaches {δ : ℝ} (ha : 0 < a) (ha' : 10*a ≤ R)
    (hR : 1000*T.dMax ≤ R) (hy : ‖y‖ ≤ R/100) :
    guarded T Set.univ y labels (bulkEnds y I) (bulkEnds y arcs) δ a (5*R/2) ⊆
      approaches T a R y I := by
  rintro ω ⟨L, h⟩
  have hd := T.dMax_pos
  have route (i : Fin 5) :
      ∃ l, (∀ z ∈ l, z ∈ L i) ∧ Route T ω a R y (I i) (i+1) l := by
    obtain ⟨k, hk, hm, hs, he⟩ := (h.cross i).path (by linarith)
    have hn := hk.choose
    have hn' := List.ne_nil_of_length_pos (show 0 < k.length by omega)
    have hs' := hs _ (List.head?_eq_some_head hn')
    have he' := he _ (List.getLast?_eq_some_getLast hn')
    rw [List.head_eq_getElem] at hs'
    rw [List.getLast_eq_getElem] at he'
    have hmem (v : T.V) (hv : v ∈ k) : v ∈ lane T a y (I i) ∧ ω v = word5Poly (i+1) ∧
        ‖T.pos v-y‖ ≤ 3*R ∧ (2*(5*R/2)/3 ≤ ‖T.pos v-y‖ → T.pos v ∈ sector y (arcs i)) := by
      obtain ⟨hl, hu⟩ := mem_collar (ArmLanding.mem_annulus_of_arm
        (isArmInWithDefects_empty_iff.mpr hk) (by linarith) hv)
      exact ⟨⟨hl, h.first i v (hm v hv)⟩, (h.cross i).color v (hm v hv), by linarith,
        h.last i v (hm v hv)⟩
    obtain ⟨l, hl, hroute⟩ := cut ha ha' hR hy hn hk.choose_spec.2.1 hs' he' hmem
    exact ⟨l, fun v hv => hm v (hl v hv), hroute⟩
  choose k hmem hk using route
  refine ⟨fun i => k (i-1), ?_, ?_⟩
  · intro i
    simpa only [sub_add_cancel] using hk (i-1)
  · intro i j hij v hv hv'
    exact Set.disjoint_left.mp (h.disjoint (show i-1 ≠ j-1 from
      fun h => hij (by simpa using congrArg (fun z : Fin 5 => z+1) h)))
        (hmem _ _ hv) (hmem _ _ hv')

private theorem grow {s K : ℝ} {A : Family T} (h : Join halfParam y A s K)
    (hs : 4*T.dMax ≤ s) (hk : 1 ≤ K) (ha : s ≤ a) (hR : 2*a ≤ R) (n : ℕ) :
    T.critMeasure.real (A a R) ≤ K^n * T.critMeasure.real (A a (2^n * R)) := by
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < a := by linarith [T.dMax_pos]
    have hR' : R ≤ 2^n * R := le_mul_of_one_le_left (by linarith)
      (one_le_pow₀ (by norm_num))
    have h₁ := h.shorten_outer hs ha (by linarith : 2*a ≤ 2*(2^n * R))
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h₁
    have h₂ : T.critMeasure.real (A a (2^n * R)) ≤
        K * T.critMeasure.real (A a (2*(2^n * R))) :=
      (measureReal_mono (subset_block le_rfl le_rfl)).trans h₁
    rw [pow_succ K, pow_succ' (2:ℝ), mul_assoc (2:ℝ), mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left h₂ (pow_nonneg (by linarith) _))

/-- Uniform exterior probability. Work in a square much larger than the
packing region, so the same five target arcs work at every packing center.
Only the location of the starting mouths follows the lattice translate. -/
theorem exterior {η : ℝ} (hBR : BollobasRiordanLR T) (hg : GuardedData T)
    (hi : IsSeparatedArcs η I) (hη : η < 1/20) :
    ∃ q s : ℝ, 0 < q ∧ 1 ≤ s ∧ ∀ {r R : ℝ}, s ≤ r → 40*r ≤ R →
      ∀ x : ℂ, openDisk x (4*r) ⊆ openDisk 0 (R/2) →
      ∃ y : ℂ, ‖y-x‖ ≤ T.dLambda ∧
        q * alphaArm T halfParam word5Poly r R ≤
          T.critMeasure.real (approaches T (18*r/5) (64*R) y I) := by
  obtain ⟨s, δ, θ, hs, _, _, _, hb, _⟩ := hg (j := 5) (by decide) labels η (1/1024)
    hi.1 (by norm_num; exact hη) (by norm_num) (by norm_num)
  obtain ⟨m, K, hm, hk, hj⟩ := five_join (hg.long hBR) hBR
  have hk' := zero_lt_one.trans_le hk
  have hq := θ.rate_pos
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  refine ⟨θ.rate/K^8, max 1 (max s m), by positivity, le_max_left _ _, ?_⟩
  intro r R hr hR x hx
  simp only [max_le_iff] at hr
  have hr₀ := zero_lt_one.trans_le hr.1
  have hrx : ‖x‖ < R/2 := by
    have h := hx (show x ∈ openDisk x (4*r) by simp [openDisk,hr₀])
    change ‖x-0‖ < R/2 at h
    rwa [sub_zero] at h
  obtain ⟨y, hy, heq⟩ := ArmRecoding.exists_maximizer T halfParam word5Poly x (by linarith : r < R)
  have hd := T.dMax_pos
  have hy' : ‖y‖ ≤ 64*R/100 := by
    have h := norm_add_le (y-x) x
    rw [sub_add_cancel] at h
    linarith [(max_le_iff.mp hs).2, hr.2.1]
  have ha : 1 ≤ 18*r/5 := by linarith [hr.1]
  have hρ : 256*(18*r/5) ≤ 5*(64*R)/2 := by linarith
  have hland := hb y (18*r/5) (5*(64*R)/2) I arcs (by linarith [hr.2.1]) hρ hi separated
  have hin : armEvent T word5Poly y r (2^8 * R) ⊆
      block y (armEvent T labels y) (18*r/5) (5*(64*R)/2) := by
    rw [← ArmRecoding.armEvent_rotate (word := word5Poly) 1]
    exact subset_block (by linarith) (by linarith)
  have hout := guarded_approaches (I := I) (δ := δ) (by positivity : 0 < 18*r/5)
    (by linarith) (by linarith [hr.2.2]) hy'
  have hcompare := (hland.map hin hout).lower ha hρ
  have hstep := grow (hj y) hm hk hr.2.2 (by linarith : 2*r ≤ R) 8
  refine ⟨y, hy, ?_⟩
  rw [heq, div_mul_eq_mul_div, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0 < K^8)).mpr
    (by rw [mul_comm]; exact hstep)) hq.le).trans hcompare

end

end PercolationRSW.FiveQuad.Aim
