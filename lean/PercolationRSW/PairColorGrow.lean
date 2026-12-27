-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairColorWindows

@[expose] public section

/-!
# Buying the two proper window crossings

Extend a bare witness a little past the two circles before trimming.
The new radial pieces lie in the narrow apertures. The old middle is
too far from either end to spoil that confinement. The price is the
same product of radial and guard costs as for ordinary bare growth.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.PairColor.Ring

open Annular Annular.Turn Annular.Turn.Grow PeriodicTriangulation
open scoped Classical

variable {T : PeriodicTriangulation} {x : ℂ} {H : Set ℂ} {φ r R a b t u ε α : ℝ} {j : ℕ}
  {U : Ends j} {I : Fin j → AngleArc} {word : Fin j → Bool} {ω : T.V → Bool}
  {P M Q : Fin j → Set T.V}

/-- The extension reaches radii 6t and u. The switch uses the intermediate
radii low T r and high T R. The desired bare radii are 6r and R. -/
structure Margins (T : PeriodicTriangulation) (r R a b t u : ℝ) : Prop where
  pos : 0 < r
  mesh : T.dMax ≤ r/128
  far : 6*r ≤ R
  inner : 6*t ≤ low T r
  outer : high T R ≤ u
  before : 9*r < 4*a
  after : 5*b/4 < 2*R/3

theorem from_join (m : Margins T r R a b t u)
    (p : Span T ε t u a b) (g : Chart φ H x α I U) (hw : ε ≤ α/128)
    (h : Central T ω H x word U ε a b M)
    (hp : ∀ i, Radial T ω φ H x U ε (6*t) (6*a) word i (P i))
    (hq : ∀ i, Radial T ω φ H x U ε b u word i (Q i)) :
    ω ∈ fixed T x φ H U ε r R word := by
  have joined := Grow.join p g hw h hp hq
  have paths (i) : ∃ l, ArmSweep.Envelope.Proper (region T x (low T r) (high T R)) l ∧
      ∀ v ∈ l, v ∈ total P M Q i :=
    of_linked (joined.cross i).linked
      ((joined.cross i).near.imp fun _ h => ⟨h.1,h.2.le.trans m.inner⟩)
      ((joined.cross i).far.imp fun _ h => ⟨h.1,m.outer.trans h.2⟩)
  choose L hl sub using paths
  refine fixed_iff.mpr ⟨L,hl,?_,fun i k ne v hv hv' =>
    Set.disjoint_left.mp (joined.apart ne) (sub i v hv) (sub k v hv')⟩
  intro i v hv
  have gap : low T r + 2*T.dMax < high T R := by
    unfold low high
    linarith [m.far,T.dMax_pos]
  have z := vertices gap (hl i) v hv
  have ha := sub i v hv
  refine ⟨?_,⟨z,(joined.cross i).inside v ha,?_⟩,(joined.cross i).color v ha⟩
  · have adj : ∃ w, T.G.Adj v w := by
      obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hv
      cases k with
      | zero =>
        have hin : (L i)[0] ∈ (raw T x (low T r) (high T R)).inner := by
          obtain ⟨y,hy,hy'⟩ := (hl i).start.1
          have eq : (L i)[0] = y := by
            rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hk] at hy
            exact Option.some.inj hy
          rwa [eq]
        rcases hin with hin | ⟨w,e,_⟩
        · exact (z.1.not_ge hin).elim
        exact ⟨w,e⟩
      | succ k => exact ⟨_,((hl i).walk k hk).1.symm⟩
    obtain ⟨w,e⟩ := adj
    obtain ⟨lo,hi⟩ := z
    unfold low at lo
    unfold high at hi
    have hu : ‖T.pos v-x‖ < 2*R := by linarith [m.mesh,m.pos,m.far]
    exact Finset.mem_filter.mpr ⟨T.mem_ballVertsFinset_of_adj _ _ e hu.le,
      by linarith [m.mesh,m.pos],hu⟩
  · intro hz
    rcases ha with (h'|h')|h'
    · exact (Finset.mem_filter.mp ((hp i).inside v h')).2
    · obtain ⟨hl',hu'⟩ := h.2 i v h'
      rcases hz with hz|hz
      · exact (m.before.not_ge (hl'.trans hz)).elim
      · exact (m.after.not_ge (hz.trans hu')).elim
    · exact (Finset.mem_filter.mp ((hq i).inside v h')).2

/-- Use the radial and guard estimates on the original support sets,
with the proper window event as the conclusion of the Harris step. -/
theorem corridors {d c s q δ : ℝ} (m : Margins T r R a b t u)
    (p : Span T ε t u a b) (g : Chart φ H x α I U) (hw : ε ≤ α/128)
    (h : Rates T ε δ q s) (hq : 0 < q) (hs : δ ≤ 1/128) (ht : s ≤ t)
    (cost : GuardPrice T ε d c) (hd : 0 < d) (hc : c ≤ t) (word : Fin j → Bool) :
    ∃ e : ArmSeparation.Corridors T (bare T H x word U ε a b)
        (fixed T x φ H U ε r R word),
      ((q*q)*(d*d))^j ≤ T.critMeasure.real e.black * T.critMeasure.real e.white := by
  have h₀ := p.pos
  have h₁ := p.left
  have h₂ := p.outer
  have h₃ := p.right
  have h₄ := p.mesh_le
  have hα : 2*ε ≤ α := by linarith [p.prec]
  have f := p.ends g hw
  let W := apertures φ H x U ε
  let E := fun i => RadialArm.event T (W.area i) (word i) x (6*t) (6*a)
  let F := fun i => RadialArm.event T (W.area i) (word i) x b u
  let Z := guards T U x word ε a b
  have bound (i) : Bound halfParam (word i) ((E i ∩ F i) ∩ Z i) ((q*q)*(d*d)) := by
    have hl : Bound halfParam (word i) (E i) q :=
      crossing_cost g p.prec hα (by positivity) (by linarith) (by linarith [p.left'])
        h hq hs (by linarith)
    have hr' : Bound halfParam (word i) (F i) q :=
      crossing_cost g p.prec hα (h₀.trans_le h₂) (by linarith) p.right' h hq hs (ht.trans h₂)
    exact (hl.inter hr').inter ((cost (by linarith : c ≤ 6*a) x _ _).inter
      (cost (hc.trans h₂) x _ _))
  refine combine (p := fun i => (E i ∩ F i) ∩ Z i) (by positivity) bound ?_
    (disjoint f.toConnect) ⟨_,bare_dep⟩ (bare_stable f.toConnect) ?_
  · intro i ω σ he
    refine and_congr (and_congr ?_ ?_) (guard_dep f i ω σ he)
    · exact RadialArm.depends (by linarith : 6*t ≤ 6*a) ω σ fun v hv =>
        he v (left_sites p g hw hv)
    · exact RadialArm.depends (by linarith : b ≤ u) ω σ fun v hv =>
        he v (right_sites p g hw hv)
  · rintro ω ⟨hbare,hE⟩
    obtain ⟨M,hM⟩ := add_guards f (word := word) (show
      ω ∈ bare T H x word U ε a b ∩ (⋂ i, Z i) from
        ⟨hbare,Set.mem_iInter.mpr fun i => (Set.mem_iInter.mp hE i).2⟩)
    have hl : T.dMax ≤ ε*(6*t) := by linarith [p.mesh,mul_pos p.prec h₀]
    have hr' := p.mesh.trans (mul_le_mul_of_nonneg_left h₂ p.prec.le)
    choose A hA using fun i => radial_of_event (i := i) (word := word) (by positivity)
      (by linarith : 6*t + T.dMax ≤ 6*a) p.prec hl (Set.mem_iInter.mp hE i).1.1
    choose C hC using fun i => radial_of_event (i := i) (word := word) (h₀.trans_le h₂)
      (by linarith : b + T.dMax ≤ u) p.prec hr' (Set.mem_iInter.mp hE i).1.2
    exact from_join m p g hw hM hA hC

end PercolationRSW.PairColor.Ring
