-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatBelt

@[expose] public section

/-!
# Detecting a proper leg in a flat strip

Between the free walls the path can come and go as often as it likes.
Only neighbours of its visits to the strip and its shallow collar need
to stay between the walls and below the back of the collar. This local
condition is stable under appending a route inside a target on this face.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Strip

open Reroute Assign

variable {T : PeriodicTriangulation} {H : ℝ} {u v : T.V} {l : List T.V}
  (D : Strip T)

/-- The belt with a collar extending a short way beyond the exit face. -/
def zone (H : ℝ) (v : T.V) : Prop :=
  D.a < (T.pos v).re ∧ (T.pos v).re ≤ H ∧ D.wall (T.pos v)

def reached (H : ℝ) (v : T.V) : Prop :=
  D.b < (T.pos v).re ∧ (T.pos v).re ≤ H ∧ D.wall (T.pos v)

def safe (H : ℝ) (u : T.V) : Prop :=
  ∀ v, T.G.Adj u v → D.zone H v → (T.pos u).re ≤ H ∧ D.wall (T.pos u)

variable {D}

theorem zone.safe (h : D.zone H v) : D.safe H v := fun _ _ _ => h.2

theorem reached.zone (h : D.reached H v) : D.zone H v := by
  have hl : D.a + 20*T.dMax ≤ D.b := D.deep
  exact ⟨by linarith [h.1,T.dMax_pos],h.2⟩

theorem in_zone (hH : D.b ≤ H) (hv : v ∈ D.belt) : D.zone H v :=
  ⟨hv.1,hv.2.1.le.trans hH,hv.2.2⟩

private theorem before_exit (ha : D.safe H u) (e : T.G.Adj u v) (hz : D.zone H v)
    (hn : ¬D.reached H u) : (T.pos u).re < D.b ∧ D.wall (T.pos u) := by
  have hu := ha v e hz
  exact ⟨lt_of_le_of_ne (le_of_not_gt fun h => hn ⟨h,hu⟩) (D.generic u ⟨v,e⟩).2,hu.2⟩

private theorem next_exit (ha : D.safe H u) (e : T.G.Adj u v) (hz : D.reached H v)
    (hn : ¬D.reached H u) : u ∈ D.exitSites := by
  have hl : D.a + 20*T.dMax ≤ D.b := D.deep
  exact ⟨⟨by linarith [hz.1,step e.symm,T.dMax_pos],before_exit ha e hz.zone hn⟩,
    v,e,hz.2.2,hz.1⟩

private def cutDomain (D : Strip T) (H : ℝ) (hH : D.b ≤ H) : Domain T.V where
  G := T.G
  H := D.graph
  region := {u | D.safe H u ∧ ¬D.reached H u}
  belt := D.belt
  entry := D.entry
  outer := D.exitSites
  sub := fun _ _ h => h.1
  inside := fun _ h => ⟨(in_zone hH h).safe,fun h' => h'.1.not_ge h.2.1.le⟩
  entry_mem := fun _ h => h.1
  outer_mem := fun _ h => h.1
  separate := D.domain.separate
  back := by
    intro x y hx e hy hne
    have hw := before_exit hx.1 e (in_zone hH hy) hx.2
    have ha : D.a < (T.pos x).re := by
      rcases lt_or_gt_of_ne (D.generic x ⟨y,e⟩).1 with h|h
      · exact (hne ⟨hy,x,e.symm,hw.2,h⟩).elim
      exact h
    exact ⟨⟨e,⟨ha,hw⟩,hy⟩,ha,hw⟩

private theorem stop_at {V : Type} {p : List V} {S : V → Prop} (h : ∃ v ∈ p, S v) :
    ∃ q x, q ++ [x] <+: p ∧ S x ∧ ∀ z ∈ q, ¬ S z := by
  induction p with
  | nil => simp at h
  | cons a p ih =>
    by_cases ha : S a
    · exact ⟨[],a,⟨p,rfl⟩,ha,by simp⟩
    obtain ⟨v,hv,hv'⟩ := h
    obtain ⟨q,x,⟨b,hb⟩,hx,hq⟩ :=
      ih ⟨v,(List.mem_cons.mp hv).resolve_left (fun e => ha (e ▸ hv')),hv'⟩
    exact ⟨a :: q,x,⟨b,congrArg (a :: ·) hb⟩,hx,by simpa [ha] using hq⟩

theorem leg (hh : l.head? = some u) (hu : ¬ D.zone H u)
    (hw : IsVertexWalk T.G l) (hs : l.Nodup)
    (safe : ∀ v ∈ l, D.safe H v) (endpt : ∃ v ∈ l, D.reached H v) :
    ∃ q ⊆ l, Crossing D.domain q := by
  obtain ⟨v,hv,hv'⟩ := endpt
  have hH := hv'.1.le.trans hv'.2.1
  obtain ⟨p,x,hp,hx,hbefore⟩ :=
    stop_at (S := fun z => z ∈ D.exitSites ∨ D.reached H z) ⟨v,hv,Or.inr hv'⟩
  have chain : l.IsChain T.G.Adj := by rw [List.isChain_iff_getElem]; exact hw
  have walk := chain.prefix hp
  have start : (p ++ [x]).head? = some u := by
    obtain ⟨b,hb⟩ := hp
    rw [← hb] at hh
    cases p <;> exact hh
  have he : x ∈ D.exitSites := by
    rcases hx with h|h
    · exact h
    cases p using List.reverseRecOn with
    | nil =>
      have e : x = u := Option.some.inj start
      exact (hu (e ▸ h.zone)).elim
    | append_singleton p y =>
      have hyn := hbefore y List.mem_concat_self
      have hys := safe y (hp.subset (List.mem_append_left _ List.mem_concat_self))
      rw [List.append_assoc,List.singleton_append,List.isChain_append_cons_cons] at walk
      exact (hyn (.inl (next_exit hys walk.2.1 h (fun hy => hyn (.inr hy))))).elim
  have hf : Full (cutDomain D H hH) u (p ++ [x]) := by
    refine ⟨hs.sublist hp.sublist,fun i h => walk.getElem _ h,?_,start,
      fun h => hu (in_zone hH h),⟨x,he,by simp⟩,?_⟩
    · intro z hz
      refine ⟨safe z (hp.subset hz),?_⟩
      rcases List.mem_append.mp hz with h|h
      · exact fun h' => hbefore z h (.inr h')
      · obtain rfl := List.mem_singleton.mp h
        exact fun h' => h'.1.not_ge he.1.2.1.le
    · intro z hz hz'
      rcases List.mem_append.mp hz with h|h
      · exact (hbefore z h (.inl hz')).elim
      · simp [List.mem_singleton.mp h]
  obtain ⟨q,hq,hc⟩ := hf.final_leg
  exact ⟨q,fun _ h => hp.subset (hq.subset h),
    hc.simple,hc.walk,hc.inside,hc.start,hc.finish,hc.first,hc.last⟩

/-- A target assigned after an arbitrary shared vertex supplies the same
proper-leg test as the original arm. -/
theorem leg_via {S : Set T.V} {w : List T.V}
    (hh : l.head? = some u) (hu : ¬ D.zone H u) (hw : IsVertexWalk T.G l)
    (safe : ∀ x ∈ l, D.safe H x) (ht : ∀ x ∈ S, D.zone H x)
    (hy : D.reached H v) (h : Via T.G S v l w) (hs : w.Nodup) :
    ∃ q ⊆ w, Crossing D.domain q :=
  leg (h.head.trans hh) hu (h.walk hw) hs
    (fun x hx => (h.support x hx).elim (safe x) (fun h' => (ht x h').safe))
    ⟨v,List.mem_of_mem_getLast? h.finish,hy⟩

end PercolationRSW.ArmSweep.Flat.Strip
