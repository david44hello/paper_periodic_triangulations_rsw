-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RingArcAPI
public import PercolationRSW.RingBank
public import PercolationRSW.RingAngle

@[expose] public section

/-!
# From window paths to a split of the drawn annulus

The mask tests the original vertex. Its boundary point belongs to the
same piece and is at most one mesh length away. Angles in the split
refer to those boundary points.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.PairColor.Ring

open Annular Annular.Turn ArmSweep.Envelope ArmSweep.Envelope.Subdivision
open ArmSweep.Square
open scoped Classical

variable {T : PeriodicTriangulation} {x : ℂ} {D : Set ℂ} {φ ε r R : ℝ} {j : ℕ} {U : Ends j}
  {i : Fin j} {u : Sites T x r R} {l m : List (Sites T x r R)}

theorem window_start (hp : Proper (windows T x φ D U ε r R i) l) :
    l.head hp.nonempty ∈ (windows T x φ D U ε r R i).inner := by
  obtain ⟨v,hv,hi⟩ := hp.start.1
  have eq : l.head hp.nonempty = v :=
    Option.some.inj ((List.head?_eq_some_head hp.nonempty).symm.trans hv)
  exact eq.symm ▸ hi

namespace ArcPicture

variable (P : ArcPicture T x r R)

/-- The access graph uses the whole annulus, including the pieces
outside the windows of the two selected paths. -/
def picture : RingBank.Picture (board (annulus T x r R)) where
  area := BulkSplit.annulus (fun z => ‖z‖) x P.a P.b
  piece := P.piece
  inside := P.inside
  disjoint := P.disjoint
  connected := P.connected
  incident := P.incident

theorem window_entry (hu : u ∈ (windows T x φ D U ε r R i).inner) :
    P.point u ∈ P.piece (.inl u) ∧ ‖P.point u - x‖ = P.a ∧
    ‖T.pos u.val - P.point u‖ ≤ T.dMax := by
  have h : mask T x φ D U ε r R i u.val := (Finset.mem_filter.mp hu.2).2
  exact P.entry h.1 hu.1

/-- Prescribe the banks before choosing the two paths. The two inner
gaps then control the sides of the union of the actual strokes. -/
theorem split_strokes (hp : Proper (annulus T x r R) l) (hq : Proper (annulus T x r R) m)
    (hd : l.Disjoint m) {s t : ℝ} {bank : Bool → ℂ}
    (ep : (s : Real.Angle) = (P.point (l.head hp.nonempty) - x).arg)
    (eq : (t : Real.Angle) = (P.point (m.head hq.nonempty) - x).arg)
    (lo : s < t) (hi : t < s + 2*Real.pi)
    (ht : bank true ∈ BulkSplit.gap (fun z => ‖z‖) x P.a s t)
    (hf : bank false ∈ BulkSplit.gap (fun z => ‖z‖) x P.a t (s + 2*Real.pi)) :
    ∃ side, Split P.picture.area (P.stroke l ∪ P.stroke m) bank side ∧
      BulkSplit.gap (fun z => ‖z‖) x P.a s t ⊆ side true ∧
      BulkSplit.gap (fun z => ‖z‖) x P.a t (s + 2*Real.pi) ⊆ side false := by
  obtain ⟨p,pArc,hp',p₀,_⟩ := P.arc hp
  obtain ⟨q,qArc,hq',q₀,_⟩ := P.arc hq
  have dis : Disjoint (Set.range p) (Set.range q) := by
    rw [hp',hq']
    exact P.picture.disjoint_stroke hd
  rw [← hp',← hq']
  exact BulkSplit.norm_radial.split_at P.a_pos P.ab pArc qArc dis
    (by rw [p₀]; exact ep) (by rw [q₀]; exact eq) lo hi ht hf

variable {H : Set ℂ} {α : ℝ} {I : Fin j → AngleArc} {k : Fin j}

/-- The two bank points are fixed by the chart and slot indices.
For any admissible pair, every other inner vertex meets the false side
at its own foot on the inner circle. -/
theorem window_splits (g : Chart φ H x α I U) (he : 0 < ε) (hs : ε ≤ 1/128)
    (hw : ε ≤ α/128) (hm : T.dMax ≤ ε*r) (hik : i.val + 1 = k.val) :
    P.picture.Splits (windows T x φ D U ε r R) i k (angleBank x φ I P.a i k) := by
  intro p hp hd
  obtain ⟨s,t,ep,eq,lo,hi,ht,hf,far⟩ := P.bank_gaps g he hs hw hm hik
    (window_start (hp false)) (window_start (hp true))
  obtain ⟨side,split,_,outside⟩ := P.split_strokes
    (proper_within.mp (hp false)).1 (proper_within.mp (hp true)).1 hd ep eq lo hi ht hf
  refine ⟨side,split,?_⟩
  intro n hni hnk v hv
  exact ⟨P.point v,(P.window_entry hv).1,outside (far n hni hnk v hv)⟩

include P in
/-- A single drawing of the annulus suffices for all consecutive cuts.
The chart may come from the upper half-plane. -/
theorem windowCuts (g : Chart φ H x α I U) (he : 0 < ε) (hs : ε ≤ 1/128)
    (hw : ε ≤ α/128) (hm : T.dMax ≤ ε*r) : WindowCuts T x φ U ε r R := by
  apply P.picture.windowCuts
  · exact fun _ v hv => ⟨P.point v,(P.window_entry hv).1⟩
  · exact fun _ _ hik => ⟨_,P.window_splits g he hs hw hm hik⟩

end ArcPicture
end PercolationRSW.PairColor.Ring
