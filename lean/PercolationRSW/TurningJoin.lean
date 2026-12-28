-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.TurningCost

@[expose] public section

/-!
# Attaching two turning pieces to a fixed central landing

The central construction has the same angular windows at both ends.
Its support is slightly smaller than the full allowed annulus. Each new
piece sees the old paths only in their straight collars.
-/

namespace PercolationRSW.Annular.Turn

open MeasureTheory RadialArm RadialArm.ArcTubes PeriodicTriangulation
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {j : ℕ} {φ a b s R r t η δ ε : ℝ} {x z : ℂ}
  {H : Set ℂ} {I J : Fin j → AngleArc} {U V W : Ends j} {i : Fin j}
  {ω : T.V → Bool} {word : Fin j → Bool} {c : Bool}

variable {A : Fin j → AngleArc} {L P Q : Fin j → Set T.V} {q : ℝ}
  {θ : Parameters} {D : Event T}

def Central (T : PeriodicTriangulation) (ω : T.V → Bool) (H : Set ℂ) (x : ℂ)
    (word : Fin j → Bool) (V : Ends j) (ε a b : ℝ) (L : Fin j → Set T.V) : Prop :=
  Bundle T ω H x word V V ε (6*a) b L ∧
  ∀ i v, v ∈ L i → 4*a ≤ ‖T.pos v-x‖ ∧ ‖T.pos v-x‖ ≤ 5*b/4

def centerEvent (T : PeriodicTriangulation) (H : Set ℂ) (x : ℂ) (word : Fin j → Bool)
    (V : Ends j) (ε a b : ℝ) : Event T :=
  {ω | ∃ L, Central T ω H x word V ε a b L}

theorem center_dep :
    DependsOnFinset (centerEvent T H x word V ε a b) (band T x (6*a) b) := by
  intro ω σ he
  constructor
  · rintro ⟨L,h,h'⟩
    exact ⟨L,h.transfer fun i v hv =>
      (he _ (h.support _ _ hv)).symm.trans ((h.cross i).color _ hv),h'⟩
  · rintro ⟨L,h,h'⟩
    exact ⟨L,h.transfer fun i v hv =>
      (he _ (h.support _ _ hv)).trans ((h.cross i).color _ hv),h'⟩

structure Connect (φ : ℝ) (H : Set ℂ) (x : ℂ) (η : ℝ) (I A J : Fin j → AngleArc)
    (U V W : Ends j) (a b : ℝ) : Prop where
  left : Pair φ H x η I A U V
  right : Pair φ H x η A J V W
  pos : 0 < a
  far : 256*a ≤ 6*b

variable (g : Connect φ H x η I A J U V W a b)

def support (T : PeriodicTriangulation) (φ : ℝ) (H : Set ℂ) (x : ℂ)
    (I A J : Fin j → AngleArc) (a b : ℝ) (i : Fin j) :=
  lane T φ H x I A a i ∪ lane T φ H x A J b i

theorem Connect.pos' (g : Connect φ H x η I A J U V W a b) : 0 < b := by
  linarith [g.pos,g.far]

include g in
theorem disjoint : Pairwise fun i k =>
    Disjoint (support T φ H x I A J a b i) (support T φ H x I A J a b k) := by
  intro i k h
  refine Finset.disjoint_left.mpr fun v hv hw => ?_
  rcases Finset.mem_union.mp hv with h₁|h₁ <;> rcases Finset.mem_union.mp hw with h₂|h₂
  · exact Set.disjoint_left.mp (separate g.left a h) (info h₁).2.2 (info h₂).2.2
  · linarith [(info h₁).2.1,(info h₂).1,g.pos,g.far]
  · linarith [(info h₂).2.1,(info h₁).1,g.pos,g.far]
  · exact Set.disjoint_left.mp (separate g.right b h) (info h₁).2.2 (info h₂).2.2

include g in
theorem only {k : Fin j} {v : T.V} (h : Central T ω H x word V ε a b L)
    (hv : v ∈ L i) (hw : v ∈ support T φ H x I A J a b k) : i = k := by
  obtain ⟨hl,hu⟩ := h.2 _ _ hv
  by_contra hn
  apply Set.disjoint_left.mp (g.left.last.disjoint hn)
  · rcases Finset.mem_union.mp hw with hw|hw
    · exact h.1.first _ _ hv (by linarith [(info hw).2.1,g.pos])
    · exact h.1.last _ _ hv (by linarith [(info hw).1,g.pos'])
  · rcases Finset.mem_union.mp hw with hw|hw
    · exact (last_zone g.left g.pos (by linarith [g.pos])).mp (info hw).2.2
    · exact (first_zone g.right g.pos' (by linarith [g.pos'])).mp (info hw).2.2

include g in
theorem stable :
    Stable (centerEvent T H x word V ε a b) (support T φ H x I A J a b) word := by
  rintro c ω σ he hd ⟨L,h⟩
  refine ⟨L,h.1.transfer ?_,h.2⟩
  intro i v hv
  have hc := (h.1.cross i).color v hv
  by_cases heq : ω v = σ v
  · exact heq.symm.trans hc
  obtain ⟨k,hk,hw⟩ := hd v heq
  rw [only g h hv hw,hk] at hc ⊢
  exact he _ hc

abbrev Left (T : PeriodicTriangulation) (ω : T.V → Bool) (φ : ℝ) (H : Set ℂ) (x : ℂ)
    (word : Fin j → Bool) (U V : Ends j) (I A : Fin j → AngleArc) (δ a : ℝ)
    (P : Fin j → Set T.V) :=
  ∀ i, LaneSection T ω H x (word i) (U.axis i) (V.axis i) δ a (lane T φ H x I A a i) (P i)

def total (P L Q : Fin j → Set T.V) (i : Fin j) := P i ∪ L i ∪ Q i

variable (h : Central T ω H x word V ε a b L)
  (hp : Left T ω φ H x word U V I A δ a P) (hq : Left T ω φ H x word V W A J δ b Q)
private theorem expand_annulus {a b r R : ℝ} {v : T.V}
    (h : v ∈ T.annulusVertsFinset x a b) (hl : r/2 ≤ a) (hu : b ≤ 2*R) :
    v ∈ band T x r R := by
  have hh := collar_subset (T := T) (x := x) (r := a+T.dMax) (R := b-T.dMax)
    (a := r/2+T.dMax) (b := 2*R-T.dMax) (by linarith) (by linarith)
  unfold collar at hh
  simp only [add_sub_cancel_right,sub_add_cancel] at hh
  exact hh h

include h hp hq

theorem connect (hd : δ ≤ ε) (hs : ε ≤ 1/128) (i : Fin j) :
    CrossingSet T ω H x (word i) a (6*b) (total P L Q i) := by
  obtain ⟨v,hv,hw⟩ := (hp i).fromOutside ε hd hs _ (h.1.inner i)
  obtain ⟨z,hz,ht⟩ := (hq i).fromInside ε hd hs _ (h.1.outer i)
  exact ((hp i).cross.append (h.1.cross i) ⟨v,hv,hw⟩).append (hq i).cross
    ⟨z, Or.inr ht, hz⟩

include g in
theorem independent : Pairwise fun i k => Disjoint (total P L Q i) (total P L Q k) := by
  have parts (i) (v) (hv : v ∈ total P L Q i) :
      v ∈ L i ∨ v ∈ support T φ H x I A J a b i := by
    rcases hv with (hv|hv)|hv
    · exact Or.inr (Finset.mem_union_left _ ((hp i).inside _ hv))
    · exact Or.inl hv
    · exact Or.inr (Finset.mem_union_right _ ((hq i).inside _ hv))
  intro i k hik
  refine Set.disjoint_left.mpr fun v hv hw => ?_
  rcases parts i v hv with hs|hs <;> rcases parts k v hw with ht|ht
  · exact Set.disjoint_left.mp (h.1.disjoint hik) hs ht
  · exact hik (only g h hs ht)
  · exact hik (only g h ht hs).symm
  · exact Finset.disjoint_left.mp (disjoint g hik) hs ht

include g in
theorem bundle (hd : δ ≤ ε) (hs : ε ≤ 1/128) :
    Bundle T ω H x word U W δ a (6*b) (total P L Q) := by
  have ha := g.pos
  have hb := g.pos'
  have hg := g.far
  refine ⟨connect h hp hq hd hs, independent g h hp hq, ?_, ?_, ?_, ?_, ?_⟩
  · intro i v hv
    rcases hv with (hv|hv)|hv
    · exact expand_annulus (Finset.mem_filter.mp ((hp i).inside _ hv)).1
        (by linarith) (by linarith)
    · exact expand_annulus (h.1.support _ _ hv) (by linarith) (by linarith)
    · exact expand_annulus (Finset.mem_filter.mp ((hq i).inside _ hv)).1
        (by linarith) (by linarith)
  · intro i v hv hi
    rcases hv with (hv|hv)|hv
    · exact (first_zone g.left ha hi).mp (info ((hp i).inside v hv)).2.2
    · linarith [(h.2 _ _ hv).1]
    · linarith [(info ((hq i).inside _ hv)).1]
  · intro i v hv hi
    rcases hv with (hv|hv)|hv
    · linarith [(info ((hp i).inside _ hv)).2.1]
    · linarith [(h.2 _ _ hv).2]
    · exact (last_zone g.right hb (by linarith)).mp (info ((hq i).inside v hv)).2.2
  · exact fun i => (hp i).first.mono (fun _ hv => Or.inl (Or.inl hv))
  · exact fun i => (hq i).last.mono (fun _ hv => Or.inr hv)

end

end PercolationRSW.Annular.Turn
