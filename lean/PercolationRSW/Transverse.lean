-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.CircuitContact
public import PercolationRSW.RadialArm
public import PercolationRSW.ArmBlockOrder

@[expose] public section

/-!
# Paths meeting every radial crossing

In the plane a circuit suffices. For an open half-plane the transverse
path may start and end outside the domain, with all its internal sites
in the domain. Only its contacts with the radial crossings are used.
-/

namespace PercolationRSW.Annular

open MeasureTheory PeriodicTriangulation
open RadialArm (event)

variable {T : PeriodicTriangulation} {H U V : Set ℂ} {x : ℂ} {r R : ℝ}
  {c : Bool} {ω : T.V → Bool} {word : Fin 1 → Bool}

def transverse (T : PeriodicTriangulation) (H : Set ℂ) (c : Bool)
    (x : ℂ) (r : ℝ) : Event T :=
  {ω | ∃ l : List T.V, 2 ≤ l.length ∧ IsVertexWalk T.G l ∧
    (∀ z ∈ l, ω z = c ∧ r ≤ ‖T.pos z - x‖ ∧ ‖T.pos z - x‖ < 2 * r) ∧
    (∀ i : ℕ, 0 < i → ∀ hi : i + 1 < l.length, T.pos l[i] ∈ H) ∧
    ∀ (k : List T.V) (hk : 2 ≤ k.length), IsVertexWalk T.G k →
      (∀ z ∈ k, T.pos z ∈ H) → ‖T.pos k[0] - x‖ < r →
      2 * r ≤ ‖T.pos k[k.length - 1] - x‖ → ∃ z ∈ k, z ∈ l}

theorem circuit_transverse :
    AnnulusCircuitEvent T c x r (2 * r) ⊆ transverse T Set.univ c x r := by
  intro ω h
  obtain ⟨l, hn, hw, hc, hit⟩ := circuit_contacts h
  exact ⟨l, hn, hw, hc, fun _ _ _ => trivial, fun k hk hw _ => hit k hk hw⟩

theorem transverse_dep :
    DependsOnFinset (transverse T H c x r) (T.annulusVertsFinset x r (2 * r)) := by
  have imp : ∀ σ τ : T.V → Bool, (∀ z ∈ T.annulusVertsFinset x r (2*r), σ z = τ z) →
      σ ∈ transverse T H c x r → τ ∈ transverse T H c x r := by
    rintro σ τ he ⟨l, hn, hw, hc, hH, hh⟩
    refine ⟨l, hn, hw, ?_, hH, hh⟩
    intro z hz
    obtain ⟨h, hi, ho⟩ := hc z hz
    have ha : ∃ w, T.G.Adj z w := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      by_cases he : i + 1 < l.length
      · exact ⟨_, hw i he⟩
      · refine ⟨l[i - 1]'(by omega), ?_⟩
        simpa only [show i - 1 + 1 = i by omega] using (hw (i - 1) (by omega)).symm
    obtain ⟨w, hw⟩ := ha
    exact ⟨(he z (Finset.mem_filter.mpr ⟨T.mem_ballVertsFinset_of_adj x _ hw ho.le,
      hi, ho⟩)).symm.trans h, hi, ho⟩
  exact fun σ τ he => ⟨imp σ τ he, imp τ σ fun v hv => (he v hv).symm⟩

theorem transverse_bound {q : ℝ} {p : unitInterval} (hq : 0 ≤ q)
    (h : q ≤ (T.percMeasure p).real (transverse T H c x r)) :
    Bound p c (transverse T H c x r) q := by
  refine ⟨?_, ⟨_, transverse_dep⟩, hq, h⟩
  rintro σ τ he ⟨l, hn, hw, hc, hH, hh⟩
  exact ⟨l, hn, hw, fun z hz => ⟨he z (hc z hz).1, (hc z hz).2⟩, hH, hh⟩

theorem radial_bound {q : ℝ} {p : unitInterval} (hrR : r ≤ R) (hq : 0 ≤ q)
    (h : q ≤ (T.percMeasure p).real (event T H c x r R)) :
    Bound p c (event T H c x r R) q :=
  ⟨fun _ _ he => RadialArm.preserves he, ⟨_, RadialArm.depends hrR⟩, hq, h⟩

end PercolationRSW.Annular
