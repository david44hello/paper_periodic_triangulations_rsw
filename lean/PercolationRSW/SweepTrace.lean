-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Sweep
public import PercolationRSW.GuardAnnuli

@[expose] public section

/-!
# Successive crossings and local revelation

The selected prefix is indexed by its length and by a finite word of path
indices and colors. An unexamined continuation is never part of a trace.
A crossing is eligible if it avoids the earlier paths. The order then forces it to lie beyond those sites.
-/

namespace PercolationRSW.ArmSweep

open MeasureTheory
open GuardAnnuli (Trace)
open ReimerArms (bufferedCrossing manyBuffered)

noncomputable section
open scoped Classical

abbrev History (n m : ℕ) := Fin m → Fin n × Bool

namespace Family

variable {V : Type} {n m k : ℕ} {F : Family V n} {ω σ : V → Bool}
  {f g : History n m}

def used (F : Family V n) (f : History n m) (i : Fin m) : Set V :=
  {z | ∃ a < i, z ∈ F.path (f a).1}

def total (F : Family V n) (f : History n m) : Set V :=
  {z | ∃ a, z ∈ F.path (f a).1}

/-- A run records the first eligible path at each step, including its
actual color. There is no stopping condition on a prefix. -/
def Run (F : Family V n) (ω : V → Bool) (f : History n m) : Prop :=
  ∀ i, F.First ω (F.used f i) (f i).1 ∧ ω (F.tip (f i).1) = (f i).2

def sites (F : Family V n) (f : History n m) : Finset V :=
  Finset.univ.biUnion fun i => F.seen (f i).1

theorem sites_mem {v : V} : v ∈ F.sites f ↔ ∃ i, v ∈ F.seen (f i).1 := by
  simp [sites]

theorem Run.stable (hf : F.Run ω f) (he : ∀ v ∈ F.sites f, ω v = σ v) :
    F.Run σ f := by
  intro i
  have hai : ∀ v ∈ F.seen (f i).1, ω v = σ v :=
    fun v hv => he _ (sites_mem.mpr ⟨i, hv⟩)
  exact ⟨(hf i).1.stable hai, (hai _ (F.visible _ _ (F.onPath _))).symm.trans (hf i).2⟩

theorem Run.unique (hf : F.Run ω f) (hg : F.Run ω g) : f = g := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he : F.used f i = F.used g i := by
      ext z
      unfold used
      simp only [Set.mem_ofPred_eq]
      exact exists_congr fun j => and_congr_right fun hj => by rw [ih j hj]
    have h := (hf i).1
    rw [he] at h
    have hi := h.unique (hg i).1
    exact Prod.ext hi (by rw [← (hf i).2, ← (hg i).2, hi])

theorem Run.disjoint (hf : F.Run ω f) (i j : Fin m) (hne : i ≠ j) :
    ∀ v ∈ F.path (f i).1, v ∉ F.path (f j).1 := by
  intro v hi hj
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hf j).1.2.1 v hj ⟨i, h, hi⟩
  · exact (hf i).1.2.1 v hi ⟨j, h, hj⟩

theorem Run.ordered (hf : F.Run ω f) : StrictMono fun i => (f i).1 := by
  intro i j hij
  have ha : F.Avoids (F.used f i) (f j).1 := by
    rintro v hv ⟨k, hk, h⟩
    exact (hf j).1.2.1 v hv ⟨k, hk.trans hij, h⟩
  have hle := (hf i).1.2.2 _ (hf j).1.1 ha
  refine lt_of_le_of_ne hle ?_
  intro he
  change (f i).1 = (f j).1 at he
  exact hf.disjoint i j hij.ne _ (F.onPath _) (by rw [he]; exact F.onPath _)

theorem Run.unseen (hf : F.Run ω f) {i j : Fin m} (h : i < j) :
    ∀ z ∈ F.path (f j).1, z ∉ F.seen (f i).1 :=
  F.away (hf.ordered h) (hf.disjoint i j h.ne)

theorem Run.prefix (hf : F.Run ω f) (hk : k ≤ m) :
    F.Run ω (fun i : Fin k => f (Fin.castLE hk i)) := by
  intro i
  have he : F.used (fun j => f (Fin.castLE hk j)) i = F.used f (Fin.castLE hk i) := by
    ext z
    constructor
    · rintro ⟨j, hj, hz⟩
      exact ⟨_, (show Fin.castLE hk j < Fin.castLE hk i from hj), hz⟩
    · rintro ⟨j, hj, hz⟩
      have hji : j.val < i.val := hj
      exact ⟨⟨j, hji.trans i.isLt⟩, hji, hz⟩
  rw [he]
  exact hf _

theorem Run.append (hf : F.Run ω f) {i : Fin n} (hi : F.First ω (F.total f) i) :
    ∃ g : History n (m+1), F.Run ω g := by
  let g := Fin.snoc (n := m) (α := fun _ => Fin n × Bool) f (i, ω (F.tip i))
  have step (j : Fin m) : g j.castSucc = f j := Fin.snoc_castSucc _ _ _
  have last : g (Fin.last m) = (i, ω (F.tip i)) := Fin.snoc_last _ _
  refine ⟨g, ?_⟩
  intro j
  induction j using Fin.lastCases with
  | last =>
    have he : F.used g (Fin.last m) = F.total f := by
      ext v
      constructor
      · rintro ⟨k, hk, hv⟩
        let b : Fin m := ⟨k, hk⟩
        have h : b.castSucc = k := rfl
        rw [← h, step] at hv
        exact ⟨b, hv⟩
      · rintro ⟨k, hv⟩
        exact ⟨k.castSucc, Fin.castSucc_lt_last _, by rwa [step]⟩
    rw [he, last]
    exact ⟨hi, rfl⟩
  | cast j =>
    have he : F.used g j.castSucc = F.used f j := by
      ext v
      constructor
      · rintro ⟨k, hk, hv⟩
        have hj : k.val < j.val := hk
        let b : Fin m := ⟨k, hj.trans j.isLt⟩
        have h : b.castSucc = k := rfl
        rw [← h, step] at hv
        exact ⟨b, hj, hv⟩
      · rintro ⟨k, hk, hv⟩
        exact ⟨k.castSucc, hk, by rwa [step]⟩
    rw [he, step]
    exact hf j

def overflow (F : Family V n) (m : ℕ) : Set (V → Bool) :=
  {ω | ∃ f : History n m, F.Run ω f}

/-- Termination below the cutoff supplies maximality in the whole
candidate family. No longer crossing can be added disjointly. -/
theorem finish (h : ω ∉ F.overflow m) :
    ∃ k < m, ∃ f : History n k, F.Run ω f ∧
      ∀ i, F.Monochrome ω i → ∃ v ∈ F.path i, v ∈ F.total f := by
  let X := (Finset.range (m+1)).filter (fun k => ω ∈ F.overflow k)
  have hn : X.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨by simp, Fin.elim0, fun i => Fin.elim0 i⟩⟩
  let k := X.max' hn
  obtain ⟨hk, f, hf⟩ := Finset.mem_filter.mp (X.max'_mem hn)
  have hlt : k < m := by
    have hm := Finset.mem_range.mp hk
    have hne : k ≠ m := by
      intro he
      exact h (he ▸ (show ω ∈ F.overflow k from ⟨f, hf⟩))
    unfold k at *
    omega
  refine ⟨k, hlt, f, hf, ?_⟩
  intro i hi
  by_contra! ha
  obtain ⟨b, hb⟩ := first_of_nonempty (F := F) (ω := ω) (B := F.total f) ⟨i, hi, ha⟩
  have hg := hf.append hb
  have hmem : k+1 ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hg⟩
  exact (Nat.not_succ_le_self k) (Finset.le_max' X _ hmem)

end Family

variable {T : PeriodicTriangulation} {n m : ℕ} {ω : T.V → Bool}

abbrev Index (n m : ℕ) := Σ j : Fin m, History n (j.val+1)

def logAt (T : PeriodicTriangulation) (F : Family T.V n) (j : Fin m)
    (a : Index n m) : Trace T where
  seen := F.sites a.2
  test := fun bits => a.1 = j ∧ F.Run (extendFalse (F.sites a.2) bits) a.2
  site := F.tip (a.2 (Fin.last _)).1
  color := (a.2 (Fin.last _)).2

theorem mem_logAt {F : Family T.V n} {j : Fin m} {a : Index n m} :
    ω ∈ (logAt T F j a).event ↔ a.1 = j ∧ F.Run ω a.2 := by
  have he : ∀ v ∈ F.sites a.2,
      extendFalse (F.sites a.2) ((F.sites a.2).restrict ω) v = ω v := by
    intro v hv
    simp [extendFalse, hv]
  exact and_congr_right fun _ => ⟨fun h => Family.Run.stable h he,
    fun h => Family.Run.stable h fun v hv => (he v hv).symm⟩

theorem exclusive (F : Family T.V n) (j : Fin m) :
    Pairwise fun a b : Index n m => Disjoint (logAt T F j a).event (logAt T F j b).event := by
  rintro ⟨a, f⟩ ⟨b, g⟩ h
  refine Set.disjoint_left.mpr ?_
  intro ω hf hg
  obtain ⟨ha, hf⟩ := mem_logAt.mp hf
  obtain ⟨hb, hg⟩ := mem_logAt.mp hg
  change a = j at ha
  change b = j at hb
  subst a
  subst b
  exact h (congrArg (Sigma.mk j) (Family.Run.unique hf hg))

end
end PercolationRSW.ArmSweep
