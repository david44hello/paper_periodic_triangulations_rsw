-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.BulkLift

@[expose] public section

/-!
# Order of endpoints in a closed strip

Poincaré–Miranda applied after extending the curves outside the strip
compares the specified endpoints alone.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.BulkLift

open Set GuardAnnuli Real

variable {a b x y u v : ℝ} {C D : Set (ℝ × ℝ)}

private theorem along (f : ℝ → ℝ × ℝ) (hf : Continuous f) (h : x ≤ y)
    (hs : ∀ t ∈ Icc x y, f t ∈ C) : JoinedIn C (f x) (f y) := by
  have hc := (convex_Icc x y).isPathConnected ⟨x,le_rfl,h⟩
  exact ((hc.joinedIn x ⟨le_rfl,h⟩ y ⟨h,le_rfl⟩).map hf.continuousOn).mono
    (image_subset_iff.mpr hs)

private theorem meet (hp : JoinedIn C (x,a) (y,b)) (hq : JoinedIn D (u,a) (v,b))
    (hc : ∀ z ∈ C, z.2 ∈ Icc a b)
    (hd : ∀ t, (hq.somePath t).1 ∈ Icc x y) : ∃ z, z ∈ C ∧ z ∈ D := by
  let f := hp.somePath.extend
  let g := hq.somePath.extend
  have hf (s : ℝ) (hs : s ∈ Icc 0 1) : f s ∈ C := by
    rw [show f s = hp.somePath ⟨s,hs⟩ from Path.extend_apply _ hs]
    exact hp.somePath_mem _
  have hg (t : ℝ) (ht : t ∈ Icc 0 1) : g t ∈ D ∧ (g t).1 ∈ Icc x y := by
    rw [show g t = hq.somePath ⟨t,ht⟩ from Path.extend_apply _ ht]
    exact ⟨hq.somePath_mem _,hd _⟩
  obtain ⟨⟨s,t⟩,⟨hs,ht⟩,e₁,e₂⟩ := poincare_miranda_2d
    (fun z => (f z.1).1 - (g z.2).1) (fun z => (g z.2).2 - (f z.1).2)
    (by fun_prop) (by fun_prop)
    (fun t ht => sub_nonpos.mpr (by simpa [f] using (hg t ht).2.1))
    (fun t ht => sub_nonneg.mpr (by simpa [f] using (hg t ht).2.2))
    (fun s hs => sub_nonpos.mpr (by simpa [g] using (hc _ (hf s hs)).1))
    (fun s hs => sub_nonneg.mpr (by simpa [g] using (hc _ (hf s hs)).2))
  have e : f s = g t := Prod.ext (sub_eq_zero.mp e₁) (sub_eq_zero.mp e₂).symm
  exact ⟨f s,hf s hs,e.symm ▸ (hg t ht).1⟩

/-- Strict endpoint order is preserved even when the curves have other
contacts with either boundary. Extend both ends vertically before adding
the horizontal segments, so these segments cannot hit a stray contact. -/
theorem strip_order (hp : JoinedIn C (x,a) (y,b)) (hq : JoinedIn D (u,a) (v,b))
    (hc : ∀ z ∈ C, z.2 ∈ Icc a b) (hd : ∀ z ∈ D, z.2 ∈ Icc a b)
    (hdis : Disjoint C D) (hxu : x < u) : y < v := by
  have hab : a ≤ b := (hc _ hp.source_mem).2
  by_contra! hv
  have hvy : v < y := hv.lt_of_ne (by
    rintro rfl
    exact disjoint_left.mp hdis hp.target_mem hq.target_mem)
  let E : Set (ℝ × ℝ) := {z | z ∈ D ∨ (z.1 = u ∧ z.2 < a) ∨ (z.1 = v ∧ b < z.2)}
  have q₀ : JoinedIn E (u,a-1) (u,a) := by
    refine along (fun s => (u,s)) (by fun_prop) (by linarith) ?_
    rintro s ⟨_,hs⟩
    rcases hs.eq_or_lt with rfl|h
    · exact Or.inl hq.source_mem
    exact Or.inr (Or.inl ⟨rfl,h⟩)
  have q₁ : JoinedIn E (v,b) (v,b+1) := by
    refine along (fun s => (v,s)) (by fun_prop) (by linarith) ?_
    rintro s ⟨hs,_⟩
    rcases hs.eq_or_lt with rfl|h
    · exact Or.inl hq.target_mem
    exact Or.inr (Or.inr ⟨rfl,h⟩)
  have q := (q₀.trans (hq.mono (fun _ h => Or.inl h))).trans q₁
  have compact := isCompact_range (continuous_fst.comp q.somePath.continuous)
  obtain ⟨l,hl⟩ := compact.bddBelow
  obtain ⟨r,hr⟩ := compact.bddAbove
  let F : Set (ℝ × ℝ) := {z | z ∉ E ∧ z.2 ∈ Icc (a-1) (b+1)}
  have mid : JoinedIn F (x,a) (y,b) := by
    refine hp.mono ?_
    intro z hz
    obtain ⟨h₁,h₂⟩ := hc z hz
    refine ⟨?_,by constructor <;> linarith⟩
    rintro (h|⟨_,h⟩|⟨_,h⟩)
    · exact disjoint_left.mp hdis hz h
    · exact h₁.not_gt h
    · exact h₂.not_gt h
  have p₀ : JoinedIn F (x,a-1) (x,a) := by
    refine along (fun s => (x,s)) (by fun_prop) (by linarith) ?_
    rintro s ⟨hs,hs'⟩
    rcases hs'.eq_or_lt with rfl|h
    · exact mid.source_mem
    refine ⟨?_,hs,by change s ≤ b+1; linarith⟩
    rintro (h'|⟨e,_⟩|⟨_,h'⟩)
    · exact h.not_ge (hd _ h').1
    · exact hxu.ne e
    · exact h.not_ge (hab.trans h'.le)
  have p₁ : JoinedIn F (y,b) (y,b+1) := by
    refine along (fun s => (y,s)) (by fun_prop) (by linarith) ?_
    rintro s ⟨hs,hs'⟩
    rcases hs.eq_or_lt with rfl|h
    · exact mid.target_mem
    refine ⟨?_,by change a-1 ≤ s; linarith,hs'⟩
    rintro (h'|⟨_,h'⟩|⟨e,_⟩)
    · exact h.not_ge (hd _ h').2
    · exact h.not_ge (h'.le.trans hab)
    · exact hvy.ne' e
  have left : JoinedIn F (min l x,a-1) (x,a-1) := by
    refine along (fun s => (s,a-1)) (by fun_prop) (min_le_right _ _) ?_
    rintro s ⟨_,hs⟩
    refine ⟨?_,le_rfl,by change a-1 ≤ b+1; linarith⟩
    rintro (h|⟨e,_⟩|⟨_,h⟩)
    · exact (show a-1 < a by linarith).not_ge (hd _ h).1
    · exact (hs.trans_lt hxu).ne e
    · exact (show a-1 ≤ b by linarith).not_gt h
  have right : JoinedIn F (y,b+1) (max r y,b+1) := by
    refine along (fun s => (s,b+1)) (by fun_prop) (le_max_right _ _) ?_
    rintro s ⟨hs,_⟩
    refine ⟨?_,by change a-1 ≤ b+1; linarith,le_rfl⟩
    rintro (h|⟨_,h⟩|⟨e,_⟩)
    · exact (show b < b+1 by linarith).not_ge (hd _ h).2
    · exact (show a ≤ b+1 by linarith).not_gt h
    · exact (hvy.trans_le hs).ne' e
  have p := (((left.trans p₀).trans mid).trans p₁).trans right
  obtain ⟨_,hm,hn⟩ := meet p q (fun _ h => h.2) (fun t =>
    ⟨(min_le_left _ _).trans (hl (mem_range_self t)),
      (hr (mem_range_self t)).trans (le_max_left _ _)⟩)
  exact hm.1 hn

end PercolationRSW.ArmSweep.Flat.BulkLift
