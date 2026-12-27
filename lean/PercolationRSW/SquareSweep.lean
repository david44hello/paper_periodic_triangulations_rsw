-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.BufferedSquare
public import PercolationRSW.SweepEnvelope
public import PercolationRSW.ScreenGates

@[expose] public section

/-!
# The buffered graph as a domain for the rightmost sweep

Keep the finite set of nonisolated sites. Both boundary tests involve
an incident edge. The ambient closed half-square may contain isolated
sites without affecting the sweep.
-/

namespace PercolationRSW.ArmSweep.Square

open Reroute
open Envelope (Cells)
open Envelope.Belt (refined)
open Envelope.Subdivision (expand)
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {N ε : ℝ}

def domain (T : PeriodicTriangulation) {N ε : ℝ} (hn : 20*T.dMax ≤ N)
    (he : ε ∈ Set.Icc 0 T.dMax) : Domain T.V where
  G := T.G
  H := graph T N ε
  region := region T N ε
  belt := ↑(sites T N ε)
  entry := entry T N ε
  outer := exitSites T N ε
  sub := graph_le
  inside := fun _ h => (Finset.mem_filter.mp h).2.1
  entry_mem := by
    rintro _ ⟨h, u, hu, _⟩
    exact mem_sites he.1 h hu
  outer_mem := by
    rintro _ ⟨h, u, hu, _⟩
    exact mem_sites he.1 h hu
  separate := separate hn he.2
  back := by
    intro x y hx hadj hy hi
    obtain ⟨h, hb⟩ := back hx hadj (Finset.mem_filter.mp hy).2 hi
    exact ⟨h, mem_sites he.1 hb hadj⟩

variable {hn : 20*T.dMax ≤ N} {he : ε ∈ Set.Icc 0 T.dMax}

theorem fits_of_drawing {n : ℕ} {F : Family T.V n}
    (A : Drawing (domain T hn he) F)
    (hs : ∀ i v, v ∈ F.seen i → v ∈ F.path i ∨ v ∈ A.right i) :
    Fits T N ε F := by
  apply BeltFamily.fits _ he.1
  refine ⟨?_, fun i => (A.proper i).walk, fun i => (A.proper i).start, ?_⟩
  · intro i v hv
    have h : v ∈ (domain T hn he).belt :=
      (hs i v hv).elim ((A.proper i).inside v) (fun h => A.buffered i h)
    exact (Finset.mem_filter.mp h).2
  · intro i
    obtain ⟨v, hv, hl⟩ := (A.proper i).finish
    rw [A.tip] at hl
    exact ⟨(Option.some.inj hl).symm ▸ hv, A.tip i⟩

/-- The remaining input to obtaining the sweep is a cell decomposition
with separation by one proper path. No order or probabilistic hypotheses
are used to build the finite list of candidates. -/
theorem from_crosscuts {X : Type} [TopologicalSpace X]
    (C : Cells (refined (domain T hn he)) X)
    (cut : ∀ p : List (domain T hn he).belt,
      Crossing (domain T hn he) (p.map Subtype.val) →
      ∃ U, C.Crosscut {w | w ∈ expand p} U) :
    ∃ (n : ℕ) (F : Family T.V n) (A : Drawing (domain T hn he) F),
      Fits T N ε F ∧ Function.Injective F.path ∧
      (∀ i v, v ∈ F.seen i ↔ v ∈ F.path i ∨ v ∈ A.right i) ∧
      ∀ {m : ℕ} {ω : T.V → Bool} {f : History n (m+1)}, F.Run ω f →
        F.sites f = F.seen (f (Fin.last m)).1 := by
  have hf : (domain T hn he).belt.Finite := Finset.finite_toSet _
  have hh : ∀ ⦃u v⦄, (domain T hn he).H.Adj u v → v ∈ (domain T hn he).belt →
      u ∈ (domain T hn he).belt := by
    intro u v hadj _
    exact mem_sites he.1 hadj.2.1 hadj.1
  obtain ⟨n, F, A, hi, hs, _, hf'⟩ :=
    Envelope.Belt.exists_geometric_sweep (domain T hn he) hf hh C cut
  exact ⟨n, F, A, fits_of_drawing A (fun i v => (hs i v).mp), hi, hs, hf'⟩

end
end PercolationRSW.ArmSweep.Square
