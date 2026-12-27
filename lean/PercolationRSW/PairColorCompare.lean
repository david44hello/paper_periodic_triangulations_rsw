-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairColorGrow

@[expose] public section

/-!
# Reordering bare landings at a uniform price

Use the switch after routing to fixed sectors in geometric order. Reserve
one factor of four at each end for the radial extension and switch.
The only cut condition below concerns uncolored pairs of proper paths
in the final circular annulus. In particular it is independent of the
original angular order, grid, and path labels.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.PairColor.Ring

open MeasureTheory Annular Annular.Turn PeriodicTriangulation
open ArmSweep.Envelope ArmSweep.Envelope.Subdivision
open scoped Classical

variable {T : PeriodicTriangulation} {x : ℂ} {H : Set ℂ} {φ r R ε α : ℝ} {j : ℕ}
  {U : Ends j} {I : Fin j → AngleArc} {v w : Fin j → Bool}

/-- The single geometric test at one pair of consecutive windows. The
bank in the gap is true. All other starts must lie on the false side. -/
theorem consecutive_of_crosscuts
    (h : ∀ a b : Fin j, a.val + 1 = b.val →
      ∃ (X : Type) (_ : TopologicalSpace X)
        (C : Cells (board (annulus T x r R)) X),
        ∀ p : Bool → List (Sites T x r R),
        (∀ k, Proper (windows T x φ H U ε r R (pick a b k)) (p k)) →
        (p false).Disjoint (p true) →
        ∃ sides, C.Crosscut (wall p) sides ∧
          ∀ i, i ≠ a → i ≠ b → ∀ y ∈ (windows T x φ H U ε r R i).inner,
            ∃ z ∈ sides false, C.label z = .inl y) :
    Consecutive (windows T x φ H U ε r R) := by
  intro a b hab
  obtain ⟨X,inst,C,hc⟩ := h a b hab
  exact ⟨_,C.banks,adjacent_of_crosscuts C (fun _ => board_within _ _) hc⟩

theorem fixed_eq (h : Consecutive (windows T x φ H U ε r R))
    (words : (∃ π : Equiv.Perm (Fin j), v = w ∘ π) ∨ (Polychromatic v ∧ Polychromatic w)) :
    T.critMeasure.real (fixed T x φ H U ε r R v) =
      T.critMeasure.real (fixed T x φ H U ε r R w) := by
  rcases words with ⟨π,rfl⟩|⟨hv,hw⟩
  · exact (prob_perm (inclusion T x r R) h w π).symm
  · exact prob_polychromatic (inclusion T x r R) h hv hw

/-- The parameters r and R below are those of bare. Its actual terminal
radii are 6r and R. The price does not depend on the annulus ratio. -/
theorem bare_reorder (br : BollobasRiordanLR T) (he : 0 < ε) (hs : ε ≤ 1/128) :
    ∃ s K : ℝ, 1 ≤ s ∧ 1 ≤ K ∧
      ∀ {α : ℝ}, ε ≤ α/128 →
      ∀ {j : ℕ} {φ : ℝ} {H : Set ℂ} {x : ℂ} {I : Fin j → AngleArc} {U : Ends j},
        Chart φ H x α I U → ∀ (r R : ℝ), s ≤ r → 4096*r ≤ 6*R →
        Consecutive (windows T x φ H U ε r R) → ∀ v w : Fin j → Bool,
        ((∃ π : Equiv.Perm (Fin j), v = w ∘ π) ∨ (Polychromatic v ∧ Polychromatic w)) →
        T.critMeasure.real (bare T H x v U ε (4*r) (R/4)) ≤
          K^j * T.critMeasure.real (bare T H x w U ε r R) := by
  let δ := ε/128
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/128 := by unfold δ; linarith
  obtain ⟨q,s,hq,hs₀,hcost⟩ := rates br hd hd' (le_refl (ε/128))
  obtain ⟨d,m,hg,hguard⟩ := guard_price br he
  let c := (q*q)*(d*d)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨2 * max s (max m (T.dMax/ε)),max 1 c⁻¹,by linarith [le_max_left s (max m (T.dMax/ε))],
    le_max_left _ _,?_⟩
  intro α hw j φ H x I U g r R hr hR cuts v w words
  have hbase : max s (max m (T.dMax/ε)) ≤ 3*r/4 := by
    linarith [le_max_left s (max m (T.dMax/ε))]
  simp only [max_le_iff] at hbase
  obtain ⟨hr,hm,ht⟩ := hbase
  have hp : 0 < r := by linarith
  have hmesh : T.dMax ≤ ε*(3*r/4) := by rw [mul_comm]; exact (div_le_iff₀ he).mp ht
  have p : Grow.Span T ε (3*r/4) (6*R/5) (4*r) (R/4) :=
    ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,hmesh,he,hs⟩
  have hlow := p.mesh_le
  have margins : Margins T r R (4*r) (R/4) (3*r/4) (6*R/5) := by
    constructor <;> first | linarith | unfold low; linarith | unfold high; linarith
  obtain ⟨e,price⟩ := corridors margins p g hw hcost hq hd' hr hguard hg hm v
  have inst : IsProbabilityMeasure T.critMeasure := by
    unfold critMeasure percMeasure
    infer_instance
  have endsub := to_bare (word := w) g he (by linarith) hp margins.far margins.mesh
    (hmesh.trans (mul_le_mul_of_nonneg_left (by linarith) he.le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((fixed_eq cuts words).le.trans (measureReal_mono endsub)) (by positivity))
  apply e.cost halfParam (by positivity)
  have hK : 1 ≤ (max 1 c⁻¹)^j * c^j := by
    rw [← mul_pow]
    exact one_le_pow₀ ((inv_mul_cancel₀ hc.ne').symm.le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hc.le))
  exact hK.trans (mul_le_mul_of_nonneg_left price (by positivity))

end PercolationRSW.PairColor.Ring
