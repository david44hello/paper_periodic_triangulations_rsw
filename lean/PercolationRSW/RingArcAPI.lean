-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairColorWindows
public import PercolationRSW.BulkSplitAnnulus

@[expose] public section

/-!
# A common annular drawing for the window graphs

All paths use the same two radii and the same boundary contacts. The
underlying graph and both endpoint tests use the original radii.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.PairColor.Ring

open ArmSweep.Envelope ArmSweep.Envelope.Subdivision
open ArmSweep.Square.BulkSplit (ProperArc)
open scoped Classical

/-- The radial picture, prior to choosing banks or windows. -/
structure ArcPicture (T : PeriodicTriangulation) (x : ℂ) (r R : ℝ) where
  a : ℝ
  b : ℝ
  a_mem : a ∈ Set.Ioo (low T r) (low T r + T.dMax)
  b_mem : b ∈ Set.Ioo (high T R - T.dMax) (high T R)
  a_pos : 0 < a
  ab : a < b
  point : Sites T x r R → ℂ
  piece : Site (Sites T x r R) → Set ℂ
  vertex_eq : ∀ {u : Sites T x r R}, T.pos u.val ∈ openBand x (low T r) (high T R) →
    piece (.inl u) = closedSeg (T.pos u.val) (point u)
  vertex_empty : ∀ {u : Sites T x r R}, T.pos u.val ∉ openBand x (low T r) (high T R) →
    piece (.inl u) = ∅
  edge_eq : ∀ {u v}, (annulus T x r R).graph.Adj u v →
    piece (.inr s(u,v)) = openSeg (T.pos u.val) (T.pos v.val)
  edge_empty : ∀ {e}, e ∉ (annulus T x r R).graph.edgeSet → piece (.inr e) = ∅
  inside : ∀ i, piece i ⊆ ArmSweep.Square.BulkSplit.annulus (fun z => ‖z‖) x a b
  disjoint : ∀ {i j z}, z ∈ piece i → z ∈ piece j → i = j
  connected : ∀ i, IsPreconnected (piece i)
  incident : ∀ {i j}, (board (annulus T x r R)).graph.Adj i j →
    (piece i).Nonempty ∧ (piece j).Nonempty ∧ IsPreconnected (piece i ∪ piece j)
  active : ∀ i : Candidate (board (annulus T x r R)), ∀ w ∈ i.val, (piece w).Nonempty
  entry : ∀ {u : Sites T x r R}, T.pos u.val ∈ openBand x (low T r) (high T R) →
    u ∈ (annulus T x r R).inner →
    point u ∈ piece (.inl u) ∧ ‖point u - x‖ = a ∧ ‖T.pos u.val - point u‖ ≤ T.dMax
  exit : ∀ {u : Sites T x r R}, T.pos u.val ∈ openBand x (low T r) (high T R) →
    u ∈ (annulus T x r R).outer →
    point u ∈ piece (.inl u) ∧ ‖point u - x‖ = b ∧ ‖T.pos u.val - point u‖ ≤ T.dMax
  parametrize : ∀ {l} (hp : Proper (annulus T x r R) l),
    ∃ f, ProperArc (fun z => ‖z‖) x a b f ∧
      Set.range f = {z | ∃ i ∈ expand l, z ∈ piece i} ∧
      f 0 = point (l.head hp.nonempty) ∧ f 1 = point (l.getLast hp.nonempty)

namespace ArcPicture

variable {T : PeriodicTriangulation} {x : ℂ} {r R : ℝ} (P : ArcPicture T x r R)

def stroke (l : List (Sites T x r R)) : Set ℂ :=
  {z | ∃ i ∈ expand l, z ∈ P.piece i}

theorem arc {l} (hp : Proper (annulus T x r R) l) :
    ∃ f, ProperArc (fun z => ‖z‖) x P.a P.b f ∧ Set.range f = P.stroke l ∧
      f 0 = P.point (l.head hp.nonempty) ∧ f 1 = P.point (l.getLast hp.nonempty) :=
  P.parametrize hp

end ArcPicture

end PercolationRSW.PairColor.Ring
