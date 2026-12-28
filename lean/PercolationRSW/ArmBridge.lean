-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ArmBundles

@[expose] public section

/-!
# Joining prepared arms by disjoint radial bridges

When a piece is short, omit it altogether. The remaining bridge then
extends past the corresponding true boundary. The two omitted pieces
can cost a bounded factor in aspect ratio, independent of all radii.
-/

namespace PercolationRSW.Annular.Bridge

open MeasureTheory RadialArm PeriodicTriangulation

noncomputable section

variable {T : PeriodicTriangulation} {H : Set ℂ} {x : ℂ} {r R a b δ : ℝ}
  {j : ℕ} {word : Fin j → Bool} {U : Ends j} {ω : T.V → Bool} {i : Fin j}
  {L D M : Fin j → Set T.V}

structure Frame (H : Set ℂ) (x : ℂ) (U : Ends j) (δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1/128
  sep : Pairwise fun i k => Disjoint (U.area i) (U.area k)
  inside : ∀ i, U.area i ⊆ H
  ray : ∀ i, ∀ a : ℝ, 0 < a → tube (U.axis i) x (3*a/4) (δ*a) ⊆ U.area i

structure Spacing (T : PeriodicTriangulation) (δ r R a b : ℝ) : Prop where
  start : 0 < r
  left : r ≤ a
  gap : a ≤ b
  right : b ≤ R
  clear : a ≠ r → b ≠ R → 4*a ≤ b
  mesh : T.dMax ≤ δ*a
  thin : 100*T.dMax ≤ a

def piece (T : PeriodicTriangulation) (H : Set ℂ) (x : ℂ) (word : Fin j → Bool)
    (U : Ends j) (δ r R : ℝ) : Event T :=
  if r = R then Set.univ else guarded T H x word U U δ r R

def support (T : PeriodicTriangulation) (x : ℂ) (r R : ℝ) : Finset T.V :=
  if r = R then ∅ else band T x r R

theorem piece_dep : DependsOnFinset (piece T H x word U δ r R) (support T x r R) := by
  unfold piece support
  split
  · exact fun _ _ _ => Iff.rfl
  · exact guarded_dep

theorem Spacing.disjoint (g : Spacing T δ r R a b) :
    Disjoint (support T x r a) (support T x b R) := by
  by_cases ha : r = a
  · simp [support, ha]
  by_cases hb : b = R
  · simp [support, hb]
  rw [support, support, ite_eq_right ha, ite_eq_right hb]
  refine Finset.disjoint_left.mpr fun v hv hv' => ?_
  linarith [(mem_band hv).2, (mem_band hv').1, g.clear (Ne.symm ha) hb]

def EndPiece (T : PeriodicTriangulation) (ω : T.V → Bool) (H : Set ℂ) (x : ℂ)
    (word : Fin j → Bool) (U : Ends j) (δ r R : ℝ) (L : Fin j → Set T.V) : Prop :=
  (r = R ∧ L = fun _ => ∅) ∨ (r ≠ R ∧ Bundle T ω H x word U U δ r R L)

theorem piece_iff :
    ω ∈ piece T H x word U δ r R ↔ ∃ L, EndPiece T ω H x word U δ r R L := by
  rw [piece]
  split
  · rename_i he
    exact ⟨fun _ => ⟨_, Or.inl ⟨he, rfl⟩⟩, fun _ => trivial⟩
  · rename_i hn
    exact ⟨fun ⟨_, h⟩ => ⟨_, Or.inr ⟨hn, h⟩⟩,
      fun ⟨_, h⟩ => ⟨_, h.resolve_left (fun hf => hn hf.1) |>.2⟩⟩

theorem EndPiece.mem (e : EndPiece T ω H x word U δ r R L) {v : T.V} (hv : v ∈ L i) :
    Bundle T ω H x word U U δ r R L ∧ v ∈ support T x r R := by
  rcases e with ⟨_, rfl⟩ | ⟨hn, e⟩
  · exact (Set.notMem_empty _ hv).elim
  · rw [support, ite_eq_right hn]
    exact ⟨e, e.support i v hv⟩

def ray (U : Ends j) (x : ℂ) (δ a : ℝ) (i : Fin j) :=
  tube (U.axis i) x (3*a/4) (δ*a)

def points (T : PeriodicTriangulation) (U : Ends j) (x : ℂ) (δ a b : ℝ) (i : Fin j) :=
  sites T (ray U x δ a i) x (3*a/4) (5*b/4)

theorem point_bounds (f : Frame H x U δ) (g : Spacing T δ r R a b) {v : T.V}
    (hv : v ∈ points T U x δ a b i) :
    T.pos v ∈ U.area i ∧ 2*a/3 ≤ ‖T.pos v - x‖ ∧ ‖T.pos v - x‖ ≤ 3*b/2 := by
  classical
  have hT := T.dMax_pos
  obtain ⟨hc, ht⟩ := Finset.mem_filter.mp hv
  obtain ⟨hl, hu⟩ := mem_collar hc
  exact ⟨f.ray i a (g.start.trans_le g.left) ht, by linarith [g.thin],
    by linarith [g.thin, g.gap]⟩

theorem incidence (f : Frame H x U δ) (g : Spacing T δ r R a b)
    (hl : EndPiece T ω H x word U δ r a L) (hd : EndPiece T ω H x word U δ b R D)
    {k : Fin j} {v : T.V} (hv : v ∈ L i ∪ D i) (hw : v ∈ points T U x δ a b k) :
    i = k := by
  obtain ⟨ha, hb, hc⟩ := point_bounds f g hw
  by_contra h
  apply Set.disjoint_left.mp (f.sep h) _ ha
  rcases hv with hv | hv
  · exact (hl.mem hv).1.last i v hv hb
  · exact (hd.mem hv).1.first i v hv hc

def old (T : PeriodicTriangulation) (H : Set ℂ) (x : ℂ) (word : Fin j → Bool)
    (U : Ends j) (δ r R a b : ℝ) :=
  piece T H x word U δ r a ∩ piece T H x word U δ b R

theorem old_dep : ∃ S, DependsOnFinset (old T H x word U δ r R a b) S :=
  ⟨support T x r a ∪ support T x b R, fun ω σ h =>
    and_congr (piece_dep ω σ fun _ hv => h _ (Finset.mem_union_left _ hv))
      (piece_dep ω σ fun _ hv => h _ (Finset.mem_union_right _ hv))⟩

theorem stable (f : Frame H x U δ) (g : Spacing T δ r R a b) :
    Stable (old T H x word U δ r R a b) (points T U x δ a b) word := by
  rintro c ω σ hsame hdiff ⟨hl, hd⟩
  obtain ⟨L, hL⟩ := piece_iff.mp hl
  obtain ⟨D, hD⟩ := piece_iff.mp hd
  have keep (i) (v) (hv : v ∈ L i ∪ D i) (hc : ω v = word i) : σ v = word i := by
    by_cases he : ω v = σ v
    · exact he.symm.trans hc
    obtain ⟨k, hk, hw⟩ := hdiff v he
    rw [incidence f g hL hD hv hw, hk] at hc ⊢
    exact hsame v hc
  constructor
  · refine piece_iff.mpr ⟨L, ?_⟩
    rcases hL with h | ⟨hn, h⟩
    · exact Or.inl h
    exact Or.inr ⟨hn, h.transfer fun i v hv => keep i v (Or.inl hv) ((h.cross i).color v hv)⟩
  · refine piece_iff.mpr ⟨D, ?_⟩
    rcases hD with h | ⟨hn, h⟩
    · exact Or.inl h
    exact Or.inr ⟨hn, h.transfer fun i v hv => keep i v (Or.inr hv) ((h.cross i).color v hv)⟩

structure Middle (T : PeriodicTriangulation) (ω : T.V → Bool) (H : Set ℂ) (x : ℂ)
    (word : Fin j → Bool) (U : Ends j) (δ a b : ℝ) (M : Fin j → Set T.V) : Prop where
  cross : ∀ i, CrossingSet T ω H x (word i) a b (M i)
  support : ∀ i v, v ∈ M i → v ∈ points T U x δ a b i
  hit : ∀ i (t : ℝ), a ≤ t → t ≤ b → ∀ S, Guard T S (U.axis i) x δ t →
    ∃ v ∈ M i, v ∈ S

theorem make_middle (f : Frame H x U δ) (g : Spacing T δ r R a b)
    (h : ω ∈ ⋂ i, event T (ray U x δ a i) (word i) x (3*a/4) (5*b/4)) :
    ∃ M, Middle T ω H x word U δ a b M := by
  classical
  have ha := g.start.trans_le g.left
  have hb := ha.trans_le g.gap
  choose l n hl hs he using fun i => witness (Set.mem_iInter.mp h i)
  let S (i) := {v | v ∈ l i}
  have walk (i) : IsVertexWalk T.G (l i) := (hl i).choose_spec.2.1
  have col (i) (v) (hv : v ∈ l i) := (hl i).choose_spec.2.2.1 v hv
  refine ⟨S, ?_, ?_, ?_⟩
  · intro i
    have := n i
    exact ⟨Linked.list (walk i), fun v hv => (col i v hv).1,
      fun v hv => f.inside i (f.ray i a ha (col i v hv).2),
      ⟨(l i)[0], List.getElem_mem _, by linarith [hs i]⟩,
      ⟨(l i)[(l i).length - 1], List.getElem_mem _, by linarith [he i]⟩⟩
  · intro i v hv
    exact Finset.mem_filter.mpr ⟨ArmLanding.mem_annulus_of_arm
      (isArmInWithDefects_empty_iff.mpr (hl i)) (by linarith [g.thin, g.gap]) hv,
        (col i v hv).2⟩
  · intro i t hat htb V hV
    have hd := mul_le_mul_of_nonneg_left hat f.pos.le
    refine hV.ray_contact (g.mesh.trans hd) f.small (ha.trans_le hat)
      (n i) (walk i) ?_ (by linarith [hs i]) (by linarith [he i])
    intro v hv
    have ht : T.pos v ∈ tube (U.axis i) x (3*a/4) (δ*a) := (col i v hv).2
    exact ⟨lt_of_lt_of_le (by positivity) ht.1, ht.2.trans hd⟩

theorem Middle.splice (m : Middle T ω H x word U δ a b M)
    (hl : EndPiece T ω H x word U δ r a L) (hd : EndPiece T ω H x word U δ b R D)
    (hab : a ≤ b) (i : Fin j) :
    CrossingSet T ω H x (word i) r R ((L i ∪ M i) ∪ D i) := by
  have hleft : CrossingSet T ω H x (word i) r b (L i ∪ M i) := by
    rcases hl with ⟨rfl, rfl⟩ | ⟨_, h⟩
    · simpa using m.cross i
    obtain ⟨v, hv, hw⟩ := m.hit i a le_rfl hab _ (h.outer i)
    exact (h.cross i).append (m.cross i) ⟨v, hw, hv⟩
  rcases hd with ⟨rfl, rfl⟩ | ⟨_, h⟩
  · simpa using hleft
  obtain ⟨v, hv, hw⟩ := m.hit i b hab le_rfl _ (h.inner i)
  exact hleft.append (h.cross i) ⟨v, Or.inr hv, hw⟩

theorem Middle.distinct (m : Middle T ω H x word U δ a b M)
    (f : Frame H x U δ) (g : Spacing T δ r R a b)
    (hl : EndPiece T ω H x word U δ r a L) (hd : EndPiece T ω H x word U δ b R D) :
    Pairwise fun i k => Disjoint (L i ∪ M i ∪ D i) (L k ∪ M k ∪ D k) := by
  intro i k hik
  refine Set.disjoint_left.mpr ?_
  intro v hv hw
  have sep : Disjoint (Bridge.support T x r a) (Bridge.support T x b R) := g.disjoint
  have inc {i k : Fin j} (hu : v ∈ L i ∪ D i) (hm : v ∈ M k) :=
    incidence f g hl hd hu (m.support k v hm)
  rcases hv with (hv | hv) | hv <;> rcases hw with (hw | hw) | hw
  · exact Set.disjoint_left.mp ((hl.mem hv).1.disjoint hik) hv hw
  · exact hik (inc (Or.inl hv) hw)
  · exact Finset.disjoint_left.mp sep (hl.mem hv).2 (hd.mem hw).2
  · exact hik (inc (Or.inl hw) hv).symm
  · exact Set.disjoint_left.mp (f.sep hik)
      (point_bounds f g (m.support i v hv)).1 (point_bounds f g (m.support k v hw)).1
  · exact hik (inc (Or.inr hw) hv).symm
  · exact Finset.disjoint_left.mp sep (hl.mem hw).2 (hd.mem hv).2
  · exact hik (inc (Or.inr hv) hw)
  · exact Set.disjoint_left.mp ((hd.mem hv).1.disjoint hik) hv hw

variable {angle : ℂ → ℝ} {I : Fin j → AngleArc}

theorem glue (f : Frame H x U δ) (g : Spacing T δ r R a b) (hi : U.inArcs angle I) :
    old T H x word U δ r R a b ∩ (⋂ i, event T (ray U x δ a i) (word i) x (3*a/4) (5*b/4)) ⊆
      landed T H angle x r R word I I := by
  rintro ω ⟨⟨h₁, h₂⟩, hm⟩
  obtain ⟨L, hl⟩ := piece_iff.mp h₁
  obtain ⟨D, hd⟩ := piece_iff.mp h₂
  obtain ⟨M, m⟩ := make_middle f g hm
  have hR := (g.left.trans g.gap).trans g.right
  refine landed_of_sets (L := fun i => L i ∪ M i ∪ D i) hR
    (m.splice hl hd g.gap) (m.distinct f g hl hd) ?_ ?_ hi hi
  · intro i v hv hr
    rcases hv with (hv | hv) | hv
    · exact (hl.mem hv).1.first _ _ hv (by linarith [g.start])
    · exact (point_bounds f g (m.support _ _ hv)).1
    · exact (hd.mem hv).1.first _ _ hv (by linarith [g.start, g.left, g.gap])
  · intro i v hv hr
    rcases hv with (hv | hv) | hv
    · exact (hl.mem hv).1.last _ _ hv (by linarith [g.start, g.left, g.gap, g.right])
    · exact (point_bounds f g (m.support _ _ hv)).1
    · exact (hd.mem hv).1.last _ _ hv (by linarith [g.start])

theorem corridors {q : ℝ} {E : Event T} (f : Frame H x U δ) (g : Spacing T δ r R a b)
    (hi : U.inArcs angle I) (he : landed T H angle x r R word I I ⊆ E)
    (hq : 0 < q) (hp : ∀ (θ : ℝ) (c : Bool),
      q ≤ T.critMeasure.real (event T (tube θ x (3*a/4) (δ*a)) c x (3*a/4) (5*b/4))) :
    ∃ e : ArmSeparation.Corridors T (old T H x word U δ r R a b) E,
      q^j ≤ T.critMeasure.real e.black * T.critMeasure.real e.white := by
  have hd : Pairwise fun i k => Disjoint (ray U x δ a i) (ray U x δ a k) :=
    fun i k hik => (f.sep hik).mono (f.ray i a (g.start.trans_le g.left))
      (f.ray k a (g.start.trans_le g.left))
  have hab : 3*a/4 ≤ 5*b/4 := by linarith [g.start, g.left, g.gap]
  obtain ⟨e, heq⟩ := bridge_harris halfParam hab hd old_dep (stable f g) ((glue f g hi).trans he)
  refine ⟨e, ?_⟩
  unfold critMeasure
  rw [heq]
  exact iInter_lower hq.le hab hd fun i => hp _ _

end

end PercolationRSW.Annular.Bridge
