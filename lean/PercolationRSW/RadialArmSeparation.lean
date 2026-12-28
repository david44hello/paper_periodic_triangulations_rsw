-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RadialArm
public import PercolationRSW.ArmSeparationInduction

@[expose] public section

/-!
# Matching landing arcs on comparable scales

The radial events in disjoint angular sectors have disjoint finite supports.
This gives an exact product for any colour word and supplies the short-scale
corridors for the separation reduction. We also allow larger landing arcs
containing the prescribed common windows.
-/

namespace PercolationRSW.RadialArm

open MeasureTheory ArmSeparation

variable {T : PeriodicTriangulation} {p : unitInterval} {x : ℂ} {φ η r R : ℝ}
  {j : ℕ} {word : Fin j → Bool} {I J : Fin j → AngleArc} {U : Fin j → Set ℂ}

local instance (T : PeriodicTriangulation) (p : unitInterval) :
    IsProbabilityMeasure (T.percMeasure p) := by
  unfold PeriodicTriangulation.percMeasure
  infer_instance

/-- Consecutive gaps imply strict separation in the interval of angles. -/
theorem arc_order (hη : 0 < η)
    (hs : ∀ i k : Fin j, i.val + 1 = k.val → (I i).hi + η ≤ (I k).lo)
    {i k : Fin j} (hik : i.val < k.val) : (I i).hi < (I k).lo := by
  suffices h : ∀ n : ℕ, ∀ hn : n < j, i.val < n → (I i).hi < (I ⟨n, hn⟩).lo from
    h k.val k.isLt hik
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn hi
    let b : Fin j := ⟨n, by omega⟩
    have hb : (I b).hi < (I ⟨n + 1, hn⟩).lo := by
      linarith [hs b ⟨n + 1, hn⟩ rfl]
    by_cases he : i.val = n
    · rw [show i = b from Fin.ext he]
      exact hb
    exact (ih (by omega) (by omega)).trans ((I b).lo_lt_hi.trans hb)

private theorem windows_disjoint (a : ℂ → ℝ)
    (hang : ∀ i z, z ∈ U i → (I i).lo < a z ∧ a z < (I i).hi)
    (hord : ∀ i k : Fin j, i.val < k.val → (I i).hi < (I k).lo) :
    Pairwise fun i k => Disjoint (U i) (U k) := by
  have aux (i k : Fin j) (h : i.val < k.val) : Disjoint (U i) (U k) := by
    refine Set.disjoint_left.mpr fun z hi hk => ?_
    exact ((hang i z hi).2.trans (hord i k h)).not_ge (hang k z hk).1.le
  intro i k hik
  rcases lt_or_gt_of_ne hik with h | h
  · exact aux i k h
  · exact (aux k i h).symm

theorem sectors_disjoint (x : ℂ) (hI : IsSeparatedArcs η I) :
    Pairwise fun i k => Disjoint (sector x (I i)) (sector x (I k)) :=
  windows_disjoint (I := I) (fun z => posAngle (z - x)) (fun _ _ h => h)
    (fun _ _ h => arc_order hI.1 hI.2.2.1 h)

theorem halfSectors_disjoint (φ : ℝ) (x : ℂ) (hI : IsSeparatedHalfPlaneArcs η I) :
    Pairwise fun i k => Disjoint (halfSector φ x (I i)) (halfSector φ x (I k)) :=
  windows_disjoint (I := I) (fun z => posAngle (coord φ (z - x))) (fun _ _ h => h.2)
    (fun _ _ h => arc_order hI.1 hI.2.2 h)

/-- The entire tuple has the required colours, disjointness, and angular
constraints. Membership of the endpoint options follows from list membership. -/
private theorem tuple {V : Set ℂ} (a : ℂ → ℝ)
    (hdis : Pairwise fun i k => Disjoint (U i) (U k))
    (hU : ∀ i z, z ∈ U i → z ∈ V ∧ (I i).lo < a z ∧ a z < (I i).hi)
    {ω : T.V → Bool} (h : ω ∈ ⋂ i, event T (U i) (word i) x r R) :
    ∃ arms : Fin j → List T.V,
      (∀ i, IsArmIn T V (word i) x r R ω (arms i)) ∧
      (∀ i k, i ≠ k → ∀ v ∈ arms i, v ∉ arms k) ∧
      (∀ i, ∀ v ∈ (arms i).head?, (I i).lo ≤ a (T.pos v) ∧ a (T.pos v) ≤ (I i).hi) ∧
      (∀ i, ∀ v ∈ (arms i).getLast?, (I i).lo ≤ a (T.pos v) ∧ a (T.pos v) ≤ (I i).hi) := by
  have hex (i : Fin j) : ∃ l, IsArmIn T (U i) (word i) x r R ω l := by
    obtain ⟨l, hl, _⟩ := Set.mem_iInter.mp h i
    exact ⟨l, hl⟩
  choose arms ha using hex
  have hm (i) (v) (hv : v ∈ arms i) : T.pos v ∈ U i := by
    obtain ⟨_, _, _, hc, _⟩ := ha i
    exact (hc v hv).2
  have hang (i) (v) (hv : v ∈ arms i) :
      (I i).lo ≤ a (T.pos v) ∧ a (T.pos v) ≤ (I i).hi := by
    obtain ⟨_, hlo, hhi⟩ := hU i _ (hm i v hv)
    exact ⟨hlo.le, hhi.le⟩
  refine ⟨arms, ?_, ?_, fun i v hv => hang i v (List.mem_of_mem_head? hv),
    fun i v hv => hang i v (List.mem_of_mem_getLast? hv)⟩
  · intro i
    obtain ⟨n, hn, hw, hc, hi, hs, he⟩ := ha i
    exact ⟨n, hn, hw, fun v hv => ⟨(hc v hv).1, (hU i _ (hm i v hv)).1⟩, hi, hs, he⟩
  · exact fun i k hik v hv hv' => Set.disjoint_left.mp (hdis hik) (hm i v hv) (hm k v hv')

theorem iInter_subset_bulk (hI : IsSeparatedArcs η I) :
    (⋂ i, event T (sector x (I i)) (word i) x r R) ⊆ armEventSeparated T word I I x r R :=
  fun _ h => tuple (I := I) (V := Set.univ) (fun z => posAngle (z - x))
    (sectors_disjoint x hI) (fun _ _ hz => ⟨trivial, hz⟩) h

theorem iInter_subset_half (hI : IsSeparatedHalfPlaneArcs η I) :
    (⋂ i, event T (halfSector φ x (I i)) (word i) x r R) ⊆
      halfPlaneArmEventSeparated T φ word I I x r R :=
  fun _ h => tuple (I := I) (V := rotHalfPlane φ) (fun z => posAngle (coord φ (z - x)))
    (halfSectors_disjoint φ x hI) (fun _ _ hz => hz) h

/-- Separated outer landings certify the ordering in the bulk event with shift zero. -/
theorem separated_subset_bulk [NeZero j] (hJ : IsSeparatedArcs η J) :
    armEventSeparated T word I J x r R ⊆ armEvent T word x r R := by
  rintro ω ⟨arms, ha, hd, _, hlast⟩
  refine ⟨arms, 0, ?_, hd, ?_⟩
  · simpa using ha
  · intro i k hik v hv w hw
    exact (hlast i v hv).2.trans_lt ((arc_order hJ.1 hJ.2.2.1 hik).trans_le (hlast k w hw).1)

theorem separated_subset_half (hJ : IsSeparatedHalfPlaneArcs η J) :
    halfPlaneArmEventSeparated T φ word I J x r R ⊆ halfPlaneArmEvent T φ word x r R := by
  rintro ω ⟨arms, ha, hd, _, hlast⟩
  refine ⟨arms, ha, hd, ?_⟩
  intro i k hik v hv w hw
  exact (hlast i v hv).2.trans_lt ((arc_order hJ.1 hJ.2.2 hik).trans_le (hlast k w hw).1)

/-! ## Disjoint supports, including arbitrary mixed words -/

private theorem dep_inter (hrR : r ≤ R) (A : Finset (Fin j)) :
    DependsOnFinset (⋂ i ∈ A, event T (U i) (word i) x r R)
      (A.biUnion fun i => sites T (U i) x r R) := by
  intro ω σ he
  simp only [Set.mem_iInter]
  exact forall₂_congr fun i hi => depends hrR ω σ fun v hv =>
    he v (Finset.mem_biUnion.mpr ⟨i, hi, hv⟩)

/-- Exact factorisation for any family of pairwise disjoint domains. -/
theorem prob_iInter (p : unitInterval) (hrR : r ≤ R)
    (hdis : Pairwise fun i k => Disjoint (U i) (U k)) :
    (T.percMeasure p).real (⋂ i, event T (U i) (word i) x r R) =
      ∏ i, (T.percMeasure p).real (event T (U i) (word i) x r R) := by
  let E := fun i => event T (U i) (word i) x r R
  let S := fun i => sites T (U i) x r R
  suffices h : ∀ A : Finset (Fin j),
      (T.percMeasure p).real (⋂ i ∈ A, E i) = ∏ i ∈ A, (T.percMeasure p).real (E i) by
    simpa only [Finset.mem_univ, Set.iInter_true] using h Finset.univ
  intro A
  induction A using Finset.induction_on with
  | empty => simp [probReal_univ]
  | @insert i A hi ih =>
    have hd : Disjoint (S i) (A.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun k hk => disjoint_sites (hdis (fun e => hi (e ▸ hk)))
    have heq : (⋂ k ∈ insert i A, E k) = E i ∩ (⋂ k ∈ A, E k) := by ext; simp
    rw [heq, Finset.prod_insert hi, percMeasure_inter_eq_mul_of_disjoint T p hd
      (depends hrR) (dep_inter hrR A), ih]

theorem iInter_lower {q : ℝ} (hq : 0 ≤ q) (hrR : r ≤ R)
    (hdis : Pairwise fun i k => Disjoint (U i) (U k))
    (hprob : ∀ i, q ≤ (T.percMeasure p).real (event T (U i) (word i) x r R)) :
    q ^ j ≤ (T.percMeasure p).real (⋂ i, event T (U i) (word i) x r R) := by
  rw [prob_iInter p hrR hdis]
  calc
    q ^ j = ∏ _i : Fin j, q := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hq) (fun i _ => hprob i)

/-- The old paths survive recoloring any subset of the proposed corridors
in the prescribed color. The test concerns actual changed sites only. -/
def Stable (A : Event T) (S : Fin j → Finset T.V) (word : Fin j → Bool) : Prop :=
  ∀ (c : Bool) (ω σ : T.V → Bool), (∀ v, ω v = c → σ v = c) →
    (∀ v, ω v ≠ σ v → ∃ i, word i = c ∧ v ∈ S i) → ω ∈ A → σ ∈ A

/-- Combine the radial events of each color on their exact finite supports.
The old event may meet these supports, provided it passes the local test. -/
theorem family_harris {B D : Event T} (p : unitInterval)
    (E : Fin j → Event T) (S : Fin j → Finset T.V) (hdis : Pairwise fun i k => Disjoint (S i) (S k))
    (hs : ∀ i, DependsOnFinset (E i) (S i))
    (hup : ∀ i, word i = true → IsUpperSet (E i))
    (hlo : ∀ i, word i = false → IsLowerSet (E i))
    (hdep : ∃ P, DependsOnFinset B P) (hstable : Stable B S word)
    (hsub : B ∩ (⋂ i, E i) ⊆ D) :
    ∃ e : Corridors T B D, (T.percMeasure p).real e.black * (T.percMeasure p).real e.white =
      (T.percMeasure p).real (⋂ i, E i) := by
  let A := fun c => Finset.univ.filter fun i => word i = c
  let F := fun c => ⋂ i ∈ A c, E i
  have dep (c : Bool) : DependsOnFinset (F c) ((A c).biUnion S) := by
    intro ω σ he
    simp only [F, Set.mem_iInter]
    exact forall₂_congr fun i hi => hs i ω σ fun v hv =>
      he v (Finset.mem_biUnion.mpr ⟨i,hi,hv⟩)
  have hd : Disjoint ((A true).biUnion S) ((A false).biUnion S) := by
    rw [Finset.disjoint_biUnion_left]
    intro i hi
    rw [Finset.disjoint_biUnion_right]
    intro k hk
    apply hdis
    rintro rfl
    exact (by decide : true ≠ false)
      ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hk).2)
  have he : F true ∩ F false = ⋂ i, E i := by
    ext ω
    simp only [F, Set.mem_inter_iff, Set.mem_iInter, A, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hb, hw⟩ i
      cases hi : word i
      · exact hw i hi
      · exact hb i hi
    · exact fun h => ⟨fun i _ => h i, fun i _ => h i⟩
  have hup : IsUpperSet (F true) := by
    intro ω σ hle hω
    simp only [F, Set.mem_iInter] at hω ⊢
    intro i hi
    exact hup i (Finset.mem_filter.mp hi).2 hle (hω i hi)
  have hlo : IsLowerSet (F false) := by
    intro ω σ hle hω
    simp only [F, Set.mem_iInter] at hω ⊢
    intro i hi
    exact hlo i (Finset.mem_filter.mp hi).2 hle (hω i hi)
  have glue : (B ∩ F true) ∩ F false ⊆ D := by
    rw [Set.inter_assoc, he]
    exact hsub
  have mono (c : Bool) (ξ ω σ : T.V → Bool) (hc : ∀ v, ω v = c → σ v = c) :
      ω ∈ sectionOn ((A c).biUnion S) ξ B → σ ∈ sectionOn ((A c).biUnion S) ξ B := by
    apply hstable c
    · intro v
      split
      · exact hc v
      · exact id
    · intro v hv
      split at hv
      · rename_i hm
        obtain ⟨i, hi, hs⟩ := Finset.mem_biUnion.mp hm
        exact ⟨i, (Finset.mem_filter.mp hi).2, hs⟩
      · exact (hv rfl).elim
  obtain ⟨P, hP⟩ := hdep
  refine ⟨⟨F true, F false, P, _, _, hP, dep true, dep false, hd,
    hup, hlo, ?_, ?_, glue⟩, ?_⟩
  · intro ξ ω σ hle
    exact mono true ξ ω σ fun v hv => Bool.eq_true_of_true_le (hv ▸ hle v : true ≤ σ v)
  · intro ξ ω σ hle
    exact mono false ξ ω σ fun v hv => Bool.eq_false_of_le_false (hv ▸ hle v : σ v ≤ false)
  · exact (percMeasure_inter_eq_mul_of_disjoint T p hd (dep true) (dep false)).symm.trans
      (congrArg (T.percMeasure p).real he)

theorem bridge_harris {B D : Event T} (p : unitInterval) (hrR : r ≤ R)
    (hdis : Pairwise fun i k => Disjoint (U i) (U k))
    (hdep : ∃ S, DependsOnFinset B S)
    (hstable : Stable B (fun i => sites T (U i) x r R) word)
    (hsub : B ∩ (⋂ i, event T (U i) (word i) x r R) ⊆ D) :
    ∃ e : Corridors T B D,
      (T.percMeasure p).real e.black * (T.percMeasure p).real e.white =
        (T.percMeasure p).real (⋂ i, event T (U i) (word i) x r R) := by
  apply family_harris p _ _ (fun _ _ h => disjoint_sites (hdis h)) (fun _ => depends hrR)
    _ _ hdep hstable hsub
  · intro i hi
    rw [hi]
    exact upper
  · intro i hi
    rw [hi]
    exact lower

/-- The special case without previously occupied sites. -/
theorem corridors_of_iInter {D : Event T} (p : unitInterval) (hrR : r ≤ R)
    (hdis : Pairwise fun i k => Disjoint (U i) (U k))
    (hsub : (⋂ i, event T (U i) (word i) x r R) ⊆ D) :
    ∃ e : Corridors T Set.univ D,
      (T.percMeasure p).real e.black * (T.percMeasure p).real e.white =
        (T.percMeasure p).real (⋂ i, event T (U i) (word i) x r R) :=
  bridge_harris (word := word) p hrR hdis ⟨∅, fun _ _ _ => Iff.rfl⟩
    (fun _ _ _ _ _ _ => trivial) (fun _ h => hsub h.2)

/-! ## Comparable scales in bulk and in a rotated half-plane -/

variable {rStar L₀ : ℝ} {cRSW : ℝ → ℝ}

/-- Short-scale input to `ArmSeparation.bulk_separation_of_local_data` for
matching windows. -/
theorem bulk_corridors (hRSW : HasUniformEuclideanRSW T p rStar L₀ cRSW)
    (word : Fin j → Bool) (x : ℂ) (hI : IsSeparatedArcs η I)
    (hr : aspect η * rStar ≤ r) (hrR : r ≤ R) (hR : R ≤ 256 * r) (hL : R ≤ L₀) :
    ∃ e : Corridors T Set.univ (armEventSeparated T word I I x r R),
      cRSW (aspect η) ^ j ≤ (T.percMeasure p).real e.black * (T.percMeasure p).real e.white := by
  have hd := sectors_disjoint x hI
  obtain ⟨e, he⟩ := corridors_of_iInter p hrR hd
    (iInter_subset_bulk (T := T) (word := word) hI)
  refine ⟨e, le_trans ?_ he.ge⟩
  refine iInter_lower (hRSW.2.1 _ (aspect_pos hI.1)).1.le hrR hd ?_
  exact fun i => (lower_of_uniform_rsw hRSW (word i) x hI.1 (hI.2.1 i) hr hrR hR hL).1

/-- Short-scale input to `ArmSeparation.halfPlane_separation_of_local_data`,
uniform in the rotation and boundary point. -/
theorem half_corridors (hRSW : HasUniformEuclideanRSW T p rStar L₀ cRSW)
    (word : Fin j → Bool) (hI : IsSeparatedHalfPlaneArcs η I) (hx : 0 ≤ (coord φ x).im)
    (hr : aspect η * rStar ≤ r) (hrR : r ≤ R) (hR : R ≤ 256 * r) (hL : R ≤ L₀) :
    ∃ e : Corridors T Set.univ (halfPlaneArmEventSeparated T φ word I I x r R),
      cRSW (aspect η) ^ j ≤ (T.percMeasure p).real e.black * (T.percMeasure p).real e.white := by
  have hd := halfSectors_disjoint φ x hI
  obtain ⟨e, he⟩ := corridors_of_iInter p hrR hd
    (iInter_subset_half (T := T) (word := word) hI)
  refine ⟨e, le_trans ?_ he.ge⟩
  refine iInter_lower (hRSW.2.1 _ (aspect_pos hI.1)).1.le hrR hd ?_
  intro i
  obtain ⟨_, hi, hw⟩ := hI.2.1 i
  exact (lower_of_uniform_rsw hRSW (word i) x hI.1 hw hr hrR hR hL).2 φ
    (by linarith [hI.1]) hx

private theorem of_corridors {D : Event T} {q : ℝ}
    (h : ∃ e : Corridors T Set.univ D,
      q ≤ (T.percMeasure p).real e.black * (T.percMeasure p).real e.white) :
    q ≤ (T.percMeasure p).real D := by
  obtain ⟨e, he⟩ := h
  exact he.trans (by simpa only [probReal_univ, one_mul] using e.prob p)

/-- Absolute lower bound for any colour word, at every prescribed centre. -/
theorem bulk_lower (hRSW : HasUniformEuclideanRSW T p rStar L₀ cRSW)
    (word : Fin j → Bool) (x : ℂ) (hI : IsSeparatedArcs η I)
    (hr : aspect η * rStar ≤ r) (hrR : r ≤ R) (hR : R ≤ 256 * r) (hL : R ≤ L₀) :
    cRSW (aspect η) ^ j ≤ (T.percMeasure p).real (armEventSeparated T word I I x r R) :=
  of_corridors (bulk_corridors hRSW word x hI hr hrR hR hL)

theorem half_lower (hRSW : HasUniformEuclideanRSW T p rStar L₀ cRSW)
    (word : Fin j → Bool) (hI : IsSeparatedHalfPlaneArcs η I) (hx : 0 ≤ (coord φ x).im)
    (hr : aspect η * rStar ≤ r) (hrR : r ≤ R) (hR : R ≤ 256 * r) (hL : R ≤ L₀) :
    cRSW (aspect η) ^ j ≤
      (T.percMeasure p).real (halfPlaneArmEventSeparated T φ word I I x r R) :=
  of_corridors (half_corridors hRSW word hI hx hr hrR hR hL)

private theorem comparison {D E : Event T} {q : ℝ} (hq : 0 ≤ q)
    (hD : q ≤ (T.percMeasure p).real D) :
    q * (T.percMeasure p).real E ≤ (T.percMeasure p).real D :=
  (mul_le_of_le_one_right hq ((measureReal_mono (Set.subset_univ E)).trans_eq
    probReal_univ)).trans hD

theorem bulk_separation (hRSW : HasUniformEuclideanRSW T p rStar L₀ cRSW)
    (word : Fin j → Bool) (x : ℂ) (hI : IsSeparatedArcs η I)
    (hr : aspect η * rStar ≤ r) (hrR : r ≤ R) (hR : R ≤ 256 * r) (hL : R ≤ L₀) :
    cRSW (aspect η) ^ j * (T.percMeasure p).real (armEvent T word x r R) ≤
      (T.percMeasure p).real (armEventSeparated T word I I x r R) :=
  comparison (pow_nonneg (hRSW.2.1 _ (aspect_pos hI.1)).1.le j)
    (bulk_lower hRSW word x hI hr hrR hR hL)

theorem half_separation (hRSW : HasUniformEuclideanRSW T p rStar L₀ cRSW)
    (word : Fin j → Bool) (hI : IsSeparatedHalfPlaneArcs η I) (hx : 0 ≤ (coord φ x).im)
    (hr : aspect η * rStar ≤ r) (hrR : r ≤ R) (hR : R ≤ 256 * r) (hL : R ≤ L₀) :
    cRSW (aspect η) ^ j * (T.percMeasure p).real (halfPlaneArmEvent T φ word x r R) ≤
      (T.percMeasure p).real (halfPlaneArmEventSeparated T φ word I I x r R) :=
  comparison (pow_nonneg (hRSW.2.1 _ (aspect_pos hI.1)).1.le j)
    (half_lower hRSW word hI hx hr hrR hR hL)

/-- The constants are chosen before the product parameter, the cutoff, the
word, the centre, the arcs and the rotation. This is the matching-window,
bounded-ratio case of the two separation clauses of Proposition 2.16. -/
theorem matching_separation (T : PeriodicTriangulation) (rStar : ℝ) (cRSW : ℝ → ℝ)
    (hc : ∀ ρ : ℝ, 0 < ρ → 0 < cRSW ρ ∧ cRSW ρ ≤ 1 / 2)
    (j : ℕ) (hη : 0 < η) :
    ∃ q r₀ : ℝ, 0 < q ∧ q ≤ 1 ∧ max 1 rStar ≤ r₀ ∧
      ∀ (p : unitInterval) (L₀ : ℝ), HasUniformEuclideanRSW T p rStar L₀ cRSW →
      ∀ word : Fin j → Bool,
        (∀ (x : ℂ) (r R : ℝ) (I : Fin j → AngleArc),
          r₀ ≤ r → r ≤ R → R ≤ 256 * r → R ≤ L₀ → IsSeparatedArcs η I →
          q * (T.percMeasure p).real (armEvent T word x r R) ≤
            (T.percMeasure p).real (armEventSeparated T word I I x r R)) ∧
        (∀ (φ t : ℝ), let x := Complex.exp (φ * Complex.I) * (t : ℂ)
          ∀ (r R : ℝ) (I : Fin j → AngleArc),
            r₀ ≤ r → r ≤ R → R ≤ 256 * r → R ≤ L₀ → IsSeparatedHalfPlaneArcs η I →
            q * (T.percMeasure p).real (halfPlaneArmEvent T φ word x r R) ≤
              (T.percMeasure p).real (halfPlaneArmEventSeparated T φ word I I x r R)) := by
  obtain ⟨hpos, hle⟩ := hc _ (aspect_pos hη)
  refine ⟨cRSW (aspect η) ^ j, max (max 1 rStar) (aspect η * rStar), pow_pos hpos _,
    pow_le_one₀ hpos.le (by linarith), le_max_left _ _, ?_⟩
  intro p L₀ hRSW word
  constructor
  · intro x r R I hr hrR hR hL hI
    exact bulk_separation hRSW word x hI ((le_max_right _ _).trans hr) hrR hR hL
  · intro φ t x r R I hr hrR hR hL hI
    exact half_separation hRSW word hI (on_boundary φ t).ge
      ((le_max_right _ _).trans hr) hrR hR hL

/-- At criticality the black horizontal lower bounds alone suffice. The
base q and starting scale work at once for every word length. -/
theorem critical_matching_lower (T : PeriodicTriangulation)
    (hblack : ∀ ρ : ℝ, 0 < ρ → ∃ q s₀ : ℝ, 0 < q ∧
      ∀ (θ s : ℝ) (y : ℂ), s₀ ≤ s → q ≤ T.critMeasure.real (horizBlackCross T θ y (ρ * s) s))
    (hη : 0 < η) :
    ∃ q r₀ : ℝ, 0 < q ∧ 1 ≤ r₀ ∧
      ∀ {n : ℕ} (word : Fin n → Bool) (x : ℂ) (I : Fin n → AngleArc) {r R : ℝ},
        r₀ ≤ r → r ≤ R → R ≤ 256 * r →
        (IsSeparatedArcs η I →
          q ^ n ≤ T.critMeasure.real (armEventSeparated T word I I x r R)) ∧
        (∀ φ : ℝ, 0 ≤ (coord φ x).im → IsSeparatedHalfPlaneArcs η I →
          q ^ n ≤ T.critMeasure.real (halfPlaneArmEventSeparated T φ word I I x r R)) := by
  obtain ⟨q, r₀, hq, h₀, h⟩ := critical_lower T hblack hη
  refine ⟨q, r₀, hq, h₀, ?_⟩
  intro n word x I r R hr hrR hR
  have : IsProbabilityMeasure T.critMeasure := by unfold PeriodicTriangulation.critMeasure; infer_instance
  constructor
  · intro hI
    refine le_trans ?_ (measureReal_mono (iInter_subset_bulk hI))
    exact iInter_lower (p := PeriodicTriangulation.halfParam) (T := T) (word := word)
      (x := x) hq.le hrR (sectors_disjoint x hI)
      (fun i => (h (word i) x (I i) (hI.2.1 i) hr hrR hR).1)
  · intro φ hx hI
    refine le_trans ?_ (measureReal_mono (iInter_subset_half hI))
    refine iInter_lower (p := PeriodicTriangulation.halfParam) (T := T) (word := word)
      (x := x) hq.le hrR (halfSectors_disjoint φ x hI) ?_
    intro i
    obtain ⟨_, hi, hw⟩ := hI.2.1 i
    exact (h (word i) x (I i) hw hr hrR hR).2 φ (by linarith) hx

/-! ## Larger prescribed inner and outer arcs -/

/-- Coordinatewise containment of the common windows in the given landings. -/
def inside (I J : Fin j → AngleArc) : Prop :=
  ∀ i, (J i).lo ≤ (I i).lo ∧ (I i).hi ≤ (J i).hi

variable {A B : Fin j → AngleArc}

/-- The inner and outer arcs can be different provided that both contain
the corresponding radial window. -/
theorem common_subset_bulk (ha : inside I A) (hb : inside I B) :
    armEventSeparated T word I I x r R ⊆ armEventSeparated T word A B x r R := by
  rintro ω ⟨arms, hw, hd, hf, hl⟩
  exact ⟨arms, hw, hd, fun i v hv =>
    ⟨(ha i).1.trans (hf i v hv).1, (hf i v hv).2.trans (ha i).2⟩,
    fun i v hv => ⟨(hb i).1.trans (hl i v hv).1, (hl i v hv).2.trans (hb i).2⟩⟩

theorem common_subset_half (ha : inside I A) (hb : inside I B) :
    halfPlaneArmEventSeparated T φ word I I x r R ⊆
      halfPlaneArmEventSeparated T φ word A B x r R := by
  rintro ω ⟨arms, hw, hd, hf, hl⟩
  exact ⟨arms, hw, hd, fun i v hv =>
    ⟨(ha i).1.trans (hf i v hv).1, (hf i v hv).2.trans (ha i).2⟩,
    fun i v hv => ⟨(hb i).1.trans (hl i v hv).1, (hl i v hv).2.trans (hb i).2⟩⟩

theorem bulk_common_lower (hRSW : HasUniformEuclideanRSW T p rStar L₀ cRSW)
    (word : Fin j → Bool) (x : ℂ) (hI : IsSeparatedArcs η I) (ha : inside I A) (hb : inside I B)
    (hr : aspect η * rStar ≤ r) (hrR : r ≤ R) (hR : R ≤ 256 * r) (hL : R ≤ L₀) :
    cRSW (aspect η) ^ j ≤ (T.percMeasure p).real (armEventSeparated T word A B x r R) :=
  (bulk_lower hRSW word x hI hr hrR hR hL).trans (measureReal_mono (common_subset_bulk ha hb))

theorem half_common_lower (hRSW : HasUniformEuclideanRSW T p rStar L₀ cRSW)
    (word : Fin j → Bool) (hI : IsSeparatedHalfPlaneArcs η I) (ha : inside I A) (hb : inside I B)
    (hx : 0 ≤ (coord φ x).im) (hr : aspect η * rStar ≤ r)
    (hrR : r ≤ R) (hR : R ≤ 256 * r) (hL : R ≤ L₀) :
    cRSW (aspect η) ^ j ≤
      (T.percMeasure p).real (halfPlaneArmEventSeparated T φ word A B x r R) :=
  (half_lower hRSW word hI hx hr hrR hR hL).trans (measureReal_mono (common_subset_half ha hb))

end PercolationRSW.RadialArm
