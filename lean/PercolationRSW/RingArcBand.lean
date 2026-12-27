-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RingArcAPI
public import PercolationRSW.FlatPictureStubs

@[expose] public section

/-!
# Inward perturbation of both annular rims

Use the minimum clearance of every closed segment between sites
contained in the original open band. Diagonal pairs include all
interior sites, even those with no surviving edge.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.PairColor.Ring

open ArmSweep.Envelope
open ArmSweep.Square (blend)
open ArmSweep.Flat.Strip (first_mem collapsed)
open scoped Classical

structure Rims (T : PeriodicTriangulation) (x : ℂ) (r R : ℝ) where
  a : ℝ
  b : ℝ
  a_mem : a ∈ Set.Ioo (low T r) (low T r + T.dMax)
  b_mem : b ∈ Set.Ioo (high T R - T.dMax) (high T R)
  pos : 0 < low T r
  gap : low T r + 3*T.dMax < high T R
  keep : ∀ u v : Sites T x r R,
    closedSeg (T.pos u.val) (T.pos v.val) ⊆ openBand x (low T r) (high T R) →
    closedSeg (T.pos u.val) (T.pos v.val) ⊆ openBand x a b

variable {T : PeriodicTriangulation} {x : ℂ} {r R : ℝ}

private theorem compact_seg (y z : ℂ) : IsCompact (closedSeg y z) := by
  have eq : closedSeg y z = blend y z '' Set.Icc (0 : ℝ) 1 := by
    ext w
    exact ⟨fun ⟨t,a,b,e⟩ => ⟨t,⟨a,b⟩,e.symm⟩,fun ⟨t,⟨a,b⟩,e⟩ => ⟨t,a,b,e.symm⟩⟩
  rw [eq]
  exact isCompact_Icc.image (by unfold blend; fun_prop)

theorem rims (x : ℂ) (hm : T.dMax ≤ r/128) (hR : 256*r ≤ R) :
    Nonempty (Rims T x r R) := by
  let S (p : Sites T x r R × Sites T x r R) := closedSeg (T.pos p.1.val) (T.pos p.2.val)
  let K := {p // S p ⊆ openBand x (low T r) (high T R)}
  let d (z : ℂ) := min (‖z - x‖ - low T r) (high T R - ‖z - x‖)
  have cont : Continuous d := by unfold d; fun_prop
  have minim (p : K) : ∃ z ∈ S p.val, ∀ y ∈ S p.val, d z ≤ d y :=
    (compact_seg _ _).exists_isMinOn ⟨_,first_mem _ _⟩ cont.continuousOn
  choose z hz hmin using minim
  let D := insert T.dMax (Set.range fun p : K => d (z p))
  have cp : IsCompact D := ((Set.finite_range _).insert _).isCompact
  obtain ⟨m,hmem,hle⟩ := cp.exists_isLeast ⟨T.dMax,Set.mem_insert _ _⟩
  have hpos : 0 < m := by
    rcases hmem with rfl | ⟨p,rfl⟩
    · exact T.dMax_pos
    obtain ⟨h₁,h₂⟩ := p.property (hz p)
    exact lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂)
  have hm' : m ≤ T.dMax := hle (Set.mem_insert _ _)
  refine ⟨low T r + m/2,high T R - m/2,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,?_,?_,?_⟩
  · unfold low; linarith
  · unfold low high; linarith
  intro u v h y hy
  let p : K := ⟨(u,v),h⟩
  have hl : m ≤ d y := le_trans (hle (Set.mem_insert_of_mem _ ⟨p,rfl⟩)) (hmin p y hy)
  obtain ⟨hl₁,hl₂⟩ := le_min_iff.mp hl
  exact ⟨by linarith,by linarith⟩

namespace Rims

variable (D : Rims T x r R) {u v : Sites T x r R}

theorem a_pos : 0 < D.a := D.pos.trans D.a_mem.1

theorem ab : D.a < D.b := by
  linarith [D.gap,D.a_mem.2,D.b_mem.1,T.dMax_pos]

theorem vertex (hu : T.pos u.val ∈ openBand x (low T r) (high T R)) :
    T.pos u.val ∈ openBand x D.a D.b :=
  D.keep u u (fun _ h => (collapsed h).symm ▸ hu) (first_mem _ _)

theorem edge (h : (annulus T x r R).graph.Adj u v) :
    closedSeg (T.pos u.val) (T.pos v.val) ⊆ openBand x D.a D.b :=
  D.keep u v h.2

include D in
theorem separate (hi : u ∈ (annulus T x r R).inner) (ho : u ∈ (annulus T x r R).outer) :
    False := by
  have i := inner_bound (T := T) (x := x) (t := low T r) (u := high T R) (v := u.val) hi
  have o := outer_bound (T := T) (x := x) (t := low T r) (u := high T R) (v := u.val) ho
  linarith [D.gap,T.dMax_pos]

include D in
theorem proper_vertices {l} (hp : Proper (annulus T x r R) l) :
    ∀ u ∈ l, T.pos u.val ∈ openBand x (low T r) (high T R) := by
  have h : Proper (region T x (low T r) (high T R)) (l.map Subtype.val) :=
    Belt.proper_map.mpr hp
  exact fun _ hu => vertices (by linarith [D.gap,T.dMax_pos]) h _ (List.mem_map_of_mem hu)

end Rims

end PercolationRSW.PairColor.Ring
