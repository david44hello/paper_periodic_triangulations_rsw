-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ComparableArms
public import PercolationRSW.LandingGaps

@[expose] public section

/-!
# Closing both end blocks when the total ratio is small

If the full annulus has room for disjoint tubes there is no need to
preserve parts of an earlier crossing. Give both prepared ends empty
supports, and use the direct crossing construction as the bridge.
-/

namespace PercolationRSW.Annular

open MeasureTheory
open ArmSeparation (Corridors Window)
open RadialArm (Prepared)

noncomputable section

variable {T : PeriodicTriangulation} {p : unitInterval} {x : ℂ} {A : Family T}
  {E F : Event T} {θ : Parameters} {q r R m : ℝ}

def Parameters.cap (θ : Parameters) {q : ℝ} (hq : 0 < q) : Parameters :=
  { θ with mass := min θ.mass (min 1 q), pos := lt_min θ.pos (lt_min zero_lt_one hq) }

def Long (p : unitInterval) (θ : Parameters) (r R : ℝ) (E F : Event T) : Prop :=
  ∀ k d, Window r R k d → Nonempty (CentralRoute p θ E F)

theorem Long.cap (h : Long p θ r R E F) (hq : 0 < q) :
    Long p (θ.cap hq) r R E F := by
  intro k d hw
  obtain ⟨z⟩ := h k d hw
  exact ⟨{ z with mass := (min_le_left _ _).trans z.mass }⟩

theorem Long.landing (h : Long p θ r R E F) (hq : 0 < q)
    (hshort : R < 256 * r → Prepared T p q F) : Landing p (θ.cap hq) r R E F := by
  refine ⟨?_, h.cap hq⟩
  intro hu
  obtain ⟨e, he⟩ := hshort hu
  exact ⟨e, (min_le_right _ _).trans ((min_le_right _ _).trans he)⟩

theorem Landing.cap (h : Landing p θ r R E F) (hq : 0 < q) :
    Landing p (θ.cap hq) r R E F := by
  refine ⟨?_, Long.cap h.long hq⟩
  intro hu
  obtain ⟨e, he⟩ := h.short hu
  exact ⟨e, (min_le_left _ _).trans he⟩

def Gap.cap (g : Gap p θ x A r R m) (hq : 0 < q) : Gap p (θ.cap hq) x A r R m :=
  { g with inner := g.inner.cap hq, outer := g.outer.cap hq,
           mass := (min_le_left _ _).trans g.mass }

private def certain (T : PeriodicTriangulation) : Corridors T Set.univ Set.univ where
  black := Set.univ
  white := Set.univ
  oldSites := ∅
  blackSites := ∅
  whiteSites := ∅
  old_dep := fun _ _ _ => Iff.rfl
  black_dep := fun _ _ _ => Iff.rfl
  white_dep := fun _ _ _ => Iff.rfl
  disjoint := by simp
  upper := fun _ _ _ _ => trivial
  lower := fun _ _ _ _ => trivial
  locally_upper := fun _ _ _ _ _ => trivial
  locally_lower := fun _ _ _ _ _ => trivial
  glue := Set.subset_univ _

theorem Landing.short_certain (hu : R < 256 * r) (hθ : θ.mass ≤ 1) :
    Landing p θ r R E Set.univ := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  exact ⟨fun _ => ⟨certain T, by simpa [certain] using hθ⟩,
    fun _ _ hw => (hu.not_ge hw.large).elim⟩

theorem short_gap (hu : R < 256 * r) (hr : 0 < r) (ha : r/2 ≤ m) (hb : m ≤ 2*R)
    (hθ : θ.mass ≤ 1) (hq : θ.mass ≤ q) (h : Prepared T p q (A r R)) :
    Nonempty (Gap p θ x A r R m) := by
  obtain ⟨e, he⟩ := h
  let bridge : Corridors T (Set.univ ∩ Set.univ) (A r R) :=
    { e with old_dep := fun _ _ _ => Iff.rfl,
             locally_upper := fun _ _ _ _ _ => ⟨trivial, trivial⟩,
             locally_lower := fun _ _ _ _ _ => ⟨trivial, trivial⟩,
             glue := fun _ h => e.glue ⟨⟨trivial, h.1.2⟩, h.2⟩ }
  have hm : θ.mass ≤ (T.percMeasure p).real bridge.black * (T.percMeasure p).real bridge.white :=
    hq.trans he
  exact ⟨⟨Set.univ, Set.univ, ∅, ∅, by simp, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
    Landing.short_certain (by linarith) hθ, Landing.short_certain (by linarith) hθ,
    bridge, hm⟩⟩

theorem fill_gap (hr : 0 < r) (ha : r/2 ≤ m) (hb : m ≤ 2*R)
    (hq : 0 < q) (hs : R < 256*r → Prepared T p q (A r R))
    (hl : 256*r ≤ R → Nonempty (Gap p θ x A r R m)) :
    Nonempty (Gap p (θ.cap hq) x A r R m) := by
  rcases lt_or_ge R (256*r) with hu | hu
  · exact short_gap hu hr ha hb ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)) (hs hu)
  · obtain ⟨g⟩ := hl hu
    exact ⟨g.cap hq⟩

end

end PercolationRSW.Annular
