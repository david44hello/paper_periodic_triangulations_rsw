-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.BulkLiftStrip
public import PercolationRSW.ArmRecoding

@[expose] public section

/-!
# Cyclic order of disjoint annular traversals

Apply the strip comparison twice, first to the chosen lifts and then
to a translate by one turn.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.BulkLift

open Set GuardAnnuli Real

variable {a b : ℝ} {p q : unitInterval → ℂ} {θ φ : unitInterval → ℝ}

/-- The image in the universal cover, with radius as second coordinate. -/
def trace (p : unitInterval → ℂ) (θ : unitInterval → ℝ) : Set (ℝ × ℝ) :=
  range fun t => (θ t,box (p t))

namespace Traversal

theorem strip (hp : Traversal a b p) (hθ : Lift p θ) :
    JoinedIn (trace p θ) (θ 0,a) (θ 1,b) := by
  let f : unitInterval → ℝ × ℝ := fun t => (θ t,box (p t))
  have hc : Continuous f := hθ.continuous.prodMk
    ((show Continuous box by unfold box; fun_prop).comp hp.continuous)
  exact ⟨⟨⟨f,hc⟩,Prod.ext rfl hp.start,Prod.ext rfl hp.finish⟩,fun t => mem_range_self t⟩

theorem strip_band (hp : Traversal a b p) : ∀ z ∈ trace p θ, z.2 ∈ Icc a b := by
  rintro _ ⟨t,rfl⟩
  exact hp.band t

theorem strip_disjoint (ha : 0 < a) (hp : Traversal a b p)
    (hd : Disjoint (range p) (range q)) (hθ : Lift p θ) (hφ : Lift q φ) :
    Disjoint (trace p θ) (trace q φ) := by
  apply disjoint_left.mpr
  rintro _ ⟨s,rfl⟩ ⟨t,h⟩
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  have e : p s = q t := eq_of_box_angle (ha.trans_le (hp.band s).1) h₂.symm
    (by rw [← hθ.angle,← hφ.angle,h₁])
  exact disjoint_left.mp hd (mem_range_self s) ⟨t,e.symm⟩

/-- Two disjoint traversals have the same strict order at both ends of
any choice of lifts. The curves may wind and need not be simple. -/
theorem order_iff (ha : 0 < a) (hp : Traversal a b p) (hq : Traversal a b q)
    (hd : Disjoint (range p) (range q)) (hθ : Lift p θ) (hφ : Lift q φ) :
    θ 0 < φ 0 ↔ θ 1 < φ 1 := by
  have d := hp.strip_disjoint ha hd hθ hφ
  refine ⟨strip_order (hp.strip hθ) (hq.strip hφ) hp.strip_band hq.strip_band d,?_⟩
  intro h
  rcases lt_trichotomy (θ 0) (φ 0) with h₀|h₀|h₀
  · exact h₀
  · exact (disjoint_left.mp d (hp.strip hθ).source_mem (h₀.symm ▸ (hq.strip hφ).source_mem)).elim
  · exact (h.not_gt (strip_order (hq.strip hφ) (hp.strip hθ)
      hq.strip_band hp.strip_band d.symm h₀)).elim

/-- Compare also with the next translate. A strict gap of less than
one turn at either rim gives the same bounds on the other rim. -/
theorem gap_iff (ha : 0 < a) (hp : Traversal a b p) (hq : Traversal a b q)
    (hd : Disjoint (range p) (range q)) (hθ : Lift p θ) (hφ : Lift q φ) :
    (θ 0 < φ 0 ∧ φ 0 < θ 0 + 2 * π) ↔ (θ 1 < φ 1 ∧ φ 1 < θ 1 + 2 * π) :=
  and_congr (hp.order_iff ha hq hd hθ hφ) (hq.order_iff ha hp hd.symm hφ hθ.turn)

end Traversal

variable {m : ℕ} {P : Fin m → unitInterval → ℂ}

/-- Outer endpoints are already enumerated in increasing positive angle.
Lifting from that end gives a strictly increasing list at the inner rim
with span less than one turn. -/
theorem ordered_lifts (ha : 0 < a) (hp : ∀ i, Traversal a b (P i))
    (hd : Pairwise fun i j => Disjoint (range (P i)) (range (P j)))
    (ho : StrictMono fun i => posAngle (P i 1)) :
    ∃ θ : Fin m → unitInterval → ℝ, (∀ i, Lift (P i) (θ i)) ∧
      (∀ i, θ i 1 = posAngle (P i 1)) ∧
      ∀ i j, i < j → θ i 0 < θ j 0 ∧ θ j 0 < θ i 0 + 2 * π := by
  choose θ hθ he using fun i => (hp i).lift ha
  refine ⟨θ,hθ,he,fun i j hij => ((hp i).gap_iff ha (hp j) (hd hij.ne) (hθ i) (hθ j)).mpr ?_⟩
  rw [he,he]
  exact ⟨ho hij,by linarith [(angle_bounds (P i 1)).1,(angle_bounds (P j 1)).2]⟩

/-- Cyclic order on the actual endpoints of arbitrary disjoint traversals
of the closed square annulus. No conditions on other rim contacts. -/
theorem cyclic [NeZero m] (ha : 0 < a) (hp : ∀ i, Traversal a b (P i))
    (hd : Pairwise fun i j => Disjoint (range (P i)) (range (P j)))
    (ho : StrictMono fun i => posAngle (P i 1)) :
    ∃ k : Fin m, StrictMono fun i : Fin m => posAngle (P (i + k) 0) := by
  obtain ⟨θ,hθ,_,h⟩ := ordered_lifts ha hp hd ho
  exact ArmRecoding.cyclic_of_lift (b := fun i => P i 0) (t := fun i => θ i 0)
    (fun i => ((hθ i).angle 0).trans (coe_angle _).symm)
    (fun i j hij => (h i j hij).1) (fun i j hij => (h i j hij).2)

end PercolationRSW.ArmSweep.Flat.BulkLift
