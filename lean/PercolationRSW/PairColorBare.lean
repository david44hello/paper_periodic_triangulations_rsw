-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairColorCompare

@[expose] public section

/-!
# One extra scale for a permutation at fixed landings

Keep the access graph in the full annulus even for the half-plane.
Only the graphs of the paths are restricted. The two far intervals of
the upper rim can therefore communicate through the lower half.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.PairColor

open ArmSweep.Envelope Annular Annular.Turn
open scoped Classical

theorem within_inter {V : Type} [DecidableEq V] (D : Rectangle V) (S P : Finset V) :
    within (within D S) P = within D (S ∩ P) := by
  unfold within
  congr 1
  · apply SimpleGraph.ext
    funext v w
    apply propext
    change (D.graph.Adj v w ∧ v ∈ S ∧ w ∈ S) ∧ v ∈ P ∧ w ∈ P ↔
      D.graph.Adj v w ∧ v ∈ S ∩ P ∧ w ∈ S ∩ P
    rw [Finset.mem_inter,Finset.mem_inter]
    tauto
  · ext
    simp [and_assoc]
  · ext
    simp [and_assoc]

variable {T : PeriodicTriangulation} {x : ℂ} {H : Set ℂ} {φ r R ε α : ℝ}
  {j : ℕ} {U : Ends j} {I : Fin j → AngleArc}

/-- The geometry needed in both domains. It has no color or probability
argument. The actual circles are two mesh lengths beyond 6r and R. -/
def WindowCuts (T : PeriodicTriangulation) (x : ℂ) (φ : ℝ) (U : Ends j)
    (ε r R : ℝ) : Prop :=
  Consecutive (Ring.windows T x φ Set.univ U ε r R)

theorem WindowCuts.restrict (h : WindowCuts T x φ U ε r R) (H : Set ℂ) :
    Consecutive (Ring.windows T x φ H U ε r R) := by
  let S := Finset.univ.filter fun v : Ring.Sites T x r R => T.pos v.val ∈ H
  have eq : Ring.windows T x φ H U ε r R =
      fun i => within (Ring.windows T x φ Set.univ U ε r R i) S := by
    funext i
    unfold Ring.windows
    rw [within_inter]
    congr 1
    ext v
    rw [Finset.mem_inter,Finset.mem_filter,Finset.mem_filter]
    unfold S
    rw [Finset.mem_filter]
    exact ⟨fun ⟨hu,lo,dom,hv⟩ =>
      ⟨⟨hu,lo,trivial,fun h => ⟨trivial,(hv h).2⟩⟩,hu,dom⟩,
      fun ⟨⟨hu,lo,_,hv⟩,_,dom⟩ => ⟨hu,lo,dom,fun h => ⟨dom,(hv h).2⟩⟩⟩
  rw [eq]
  exact Consecutive.within h (fun _ => S)

/-- The same cut problem for the same axes. In particular a change of
the area field to a half-plane sector has no effect on the cut test. -/
theorem WindowCuts.axes {W : Ends j} (h : WindowCuts T x φ U ε r R)
    (hw : U.axis = W.axis) : WindowCuts T x φ W ε r R := by
  have eq : Ring.windows T x φ Set.univ U ε r R =
      Ring.windows T x φ Set.univ W ε r R := by
    funext i
    unfold Ring.windows
    congr 1
    ext v
    rw [Finset.mem_filter,Finset.mem_filter]
    simp only [Ring.mask,apertures,hw]
  unfold WindowCuts at *
  rwa [← eq]

/-- Uniform comparison on the same chart and at the same precision.
Input full radii r and R become r/4 and 4R. -/
theorem bare_permutation (br : BollobasRiordanLR T) (he : 0 < ε) (hs : ε ≤ 1/128)
    (hw : ε ≤ α/128) (j : ℕ) :
    ∃ s K : ℝ, 1 ≤ s ∧ 1 ≤ K ∧
      ∀ {φ : ℝ} {H : Set ℂ} {x : ℂ} {I : Fin j → AngleArc} {U : Ends j},
        Chart φ H x α I U → ∀ (w : Fin j → Bool) (π : Equiv.Perm (Fin j)) (r R : ℝ),
        s ≤ r → 256*r ≤ R → WindowCuts T x φ U ε (r/4) ((4*R)/6) →
        T.critMeasure.real (bare T H x (w ∘ π) U ε r (R/6)) ≤
          K * T.critMeasure.real (bare T H x w U ε (r/4) ((4*R)/6)) := by
  obtain ⟨s,K,h₁,h₂,cost⟩ := Ring.bare_reorder br he hs
  refine ⟨4*s,K^j,by linarith,one_le_pow₀ h₂,?_⟩
  intro φ H x I U g w π r R hr hR hc
  have h := cost hw g (r/4) ((4*R)/6) (by linarith) (by linarith)
    (hc.restrict H) (w ∘ π) w (.inl ⟨π,rfl⟩)
  rwa [show 4*(r/4) = r by ring, show 4*R/6/4 = R/6 by ring] at h

end PercolationRSW.PairColor
