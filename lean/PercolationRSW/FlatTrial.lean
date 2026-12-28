-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatServe
public import PercolationRSW.FlatPicture
public import PercolationRSW.FlatChoiceRates
public import PercolationRSW.FlatInput

@[expose] public section

/-!
# A localized separation trial in either direction

No slit or auxiliary independence assumption is used. All eight sweeps
and the protections at the corners and midpoints are paid by a union
bound. On success every collection of arriving arms can be served.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat

open MeasureTheory GuardAnnuli ArmSeparation PeriodicTriangulation
open scoped Classical

variable {T : PeriodicTriangulation} {out : Bool} {R s L h η δ : ℝ}
  {ω : T.V → Bool} {p : unitInterval} {profile : ℝ → ℝ} {l m : ℕ}

def thickness (h R : ℝ) := h*(8*R)

/-- A single test is enough for every word, number of arms and incoming
path collection. Its support is measured in the original coordinates. -/
structure Test (T : PeriodicTriangulation) (p : unitInterval) (out : Bool)
    (R h η δ : ℝ) where
  event : Event T
  support : Finset T.V
  dep : DependsOnFinset event support
  localize : ∀ v ∈ support, 7*R/8 ≤ box (T.pos v) ∧ box (T.pos v) ≤ 9*R/8
  fail : (T.percMeasure p).real eventᶜ ≤ δ
  ready : ∀ ω ∈ event, ω ∈ outerGood T h R ∧ Nonempty (Panels T out R (thickness h R) η ω)
  input : InputProtection T p R h (δ/2)

theorem assemble (hR : HasUniformEuclideanRSW T p s L profile)
    (base : InputProtection T p R h (δ/2)) (he : 0 < η)
    (hp : ∀ {f : Face} (P : Panel T out R (thickness h R) f), P.Trial p s L η (δ/16) m l) :
    Nonempty (Test T p out R h η δ) := by
  let P := fun f => Classical.choice (panel_nonempty T out R (thickness h R) f base.size)
  let K := fun f => Classical.choice (P f).D.catalogue
  let B : Face → Event T := fun f => (K f).good m η
  let E := outerGood T h R ∩ ⋂ f, B f
  obtain ⟨S,hs,hsub⟩ := base.support
  choose V hv hV using fun f => (hp (P f)).support (K f)
  let U := S ∪ Finset.univ.biUnion V
  refine ⟨⟨E,U,?_,?_,?_,?_,base⟩⟩
  · intro ω σ heq
    exact and_congr (hs _ _ (fun v h => heq v (Finset.mem_union_left _ h)))
      (by
        simp only [Set.mem_iInter]
        apply forall_congr'
        intro f
        exact hv f ω σ fun v h => heq v (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,h⟩)))
  · intro v hv'
    rcases Finset.mem_union.mp hv' with a|a
    · exact hsub v a
    obtain ⟨f,_,hf⟩ := Finset.mem_biUnion.mp a
    have hi := hV f v hf
    have hl : 1000 * thickness h R ≤ R := base.size.small
    constructor <;> linarith [hi.1,hi.2,base.size.rp]
  · have inst : IsProbabilityMeasure (T.percMeasure p) := by unfold percMeasure; infer_instance
    have hb : (T.percMeasure p).real (⋂ f, B f)ᶜ ≤ δ/2 := by
      rw [Set.compl_iInter]
      refine (prob_le_card_mul p (fun f => (B f)ᶜ) (Set.Subset.refl _)
        (fun f => (hp (P f)).prob (K f))).trans ?_
      rw [show Fintype.card Face = 8 by decide]
      push_cast
      linarith
    unfold E
    rw [Set.compl_inter]
    exact (measureReal_union_le _ _).trans ((add_le_add base.prob hb).trans (by linarith))
  · intro ω hω
    exact ⟨hω.1,⟨base.size,he,P,fun f => Classical.choice
      ((hp (P f)).launch (K f) hR (Set.mem_iInter.mp hω.2 f))⟩⟩

/-- The thickness is chosen before the finer gate scale. Both choices
precede the lower cutoff, and are independent of the triangulation. -/
theorem uniform_test (hδ : 0 < δ) (hf : ∀ a, 0 < a → 0 < profile a ∧ profile a ≤ 1/2) :
    ∃ (h η : ℝ) (l : ℕ), 0 < h ∧ h ≤ 1/10000 ∧ 0 < η ∧ η < (2 : ℝ)^(-(48 : ℤ)) ∧
      η^(1/16 : ℝ) ≤ h/100 ∧ ∀ s : ℝ, ∃ a : ℝ, 1 ≤ a ∧
        ∀ {T : PeriodicTriangulation} {p : unitInterval} {R L : ℝ},
          HasUniformEuclideanRSW T p s L profile → ReimerInequality T p →
          a ≤ R → 16*R ≤ L → Size T R (thickness h R) ∧ Scales s L η (8*R) l ∧
          rad η (8*R) (1/16) ≤ thickness h R/10 ∧
          ∀ out : Bool, Nonempty (Test T p out R h η δ) := by
  obtain ⟨h,hh,hb,hi⟩ := uniform_input (by positivity : 0 < δ/2) hf
  obtain ⟨m,l,η,_,_,he,hu,hfit,hp⟩ := uniform_panel_trial hh (by positivity : 0 < δ/16) hf
  refine ⟨h,η,l,hh,hb,he,hu,hfit,fun s => ?_⟩
  obtain ⟨a,ha,hA⟩ := hi s
  obtain ⟨b,_,hB⟩ := hp s
  refine ⟨max a b,ha.trans (le_max_left _ _),?_⟩
  intro T p R L hR hre hr hL
  obtain ⟨ha',hb'⟩ := max_le_iff.mp hr
  have pos : 0 < R := by linarith
  have b₀ := hA hR ha' (by linarith)
  obtain ⟨ht,sc,gap,hq⟩ := hB hR hre (t := thickness h R)
    ((le_div_iff₀ (by positivity : 0 < 8*R)).mpr le_rfl) b₀.size.small (by linarith) hL
  exact ⟨ht,sc,gap,fun _ => assemble hR b₀ he hq⟩

end PercolationRSW.ArmSweep.Flat
