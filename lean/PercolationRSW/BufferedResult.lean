-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ColouringResult
public import PercolationRSW.BufferedLong
public import PercolationRSW.BufferedShort
public import PercolationRSW.BufferedOne
public import PercolationRSW.SeparateExtensions

@[expose] public section

/-!
# Theorem 1.1 with terminal bands and separate extensions

For a fixed number of arms, the landing depth, comparison factor and
scale threshold can be chosen before the colour word. Use full tubes for
bounded ratios. On long annuli use transverse connections for a single
arm and simultaneous guarded landings for two or more arms.
-/

namespace PercolationRSW

theorem buffered_separation {T : PeriodicTriangulation} (br : BollobasRiordanLR T)
    (re : ReimerInequality T PeriodicTriangulation.halfParam) : BufferedSeparation T := by
  intro j hj η η' hp hη hp' hη'
  apply buffered_uniform
  intro word
  obtain ⟨e,q,a,he,hq,ha,short⟩ := buffered_short br word hp hp'
  have hlong : ∃ δ c s : ℝ, 0 < δ ∧ 0 < c ∧ 1 ≤ s ∧ ∀ r R : ℝ,
      s ≤ r → 256*r ≤ R → BufferedAt T word η η' δ c r R := by
    rcases eq_or_lt_of_le (show 1 ≤ j from hj) with h | h
    · subst j
      exact buffered_one br word hp hp'
    · exact buffered_many br re h word hp hη hp' hη'
  obtain ⟨d,p,b,hd,hp₀,hb,long⟩ := hlong
  refine ⟨min e d,min q p,max a b,lt_min he hd,lt_min hq hp₀,ha.trans (le_max_left _ _),?_⟩
  intro r R hr hR
  obtain ⟨hra,hrb⟩ := max_le_iff.mp hr
  have r₀ : 0 ≤ r := by linarith
  have R₀ : 0 ≤ R := by linarith
  rcases le_total R (256*r) with h | h
  · exact (short r R hra hR h).mono (min_le_left _ _) (min_le_left _ _) r₀ R₀
  · exact (long r R hrb h).mono (min_le_right _ _) (min_le_right _ _) r₀ R₀

/-- Theorem 1.1 for a periodic planar triangulation at probability one half.
Assume the large-rectangles property for continuous black crossings of an
auxiliary colouring, its local face data and Reimer's inequality for events
depending on finitely many sites. The conclusion includes positive-depth
landing corridors and the separate extensions at each end. -/
theorem theorem_1_1_with_corridors (T : PeriodicTriangulation) (C : (T.V → Bool) → Set ℂ)
    (lr : ColouringLR T C) (corr : ColouringCorrespondence T C)
    (re : ReimerInequality T PeriodicTriangulation.halfParam) :
    Theorem_1_1_Statement T ∧ BufferedSeparation T ∧ SeparateExtensions T := by
  have h := theorem_1_1_from_colouring T C lr corr re
  exact ⟨h,buffered_separation (vertexLR_of_colouring lr corr) re,
    separate_extensions h.2.2.2.2⟩

end PercolationRSW
