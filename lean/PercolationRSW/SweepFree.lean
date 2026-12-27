-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SweepBranch
public import PercolationRSW.SweepPass

@[expose] public section

/-!
# Free landings without full-domain placement

All arms, of any colours and in any initial order, are treated by the
same trial. The catalogue is built in a single buffered slab. No side
or turning relation on a full arm is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Square

open Reroute Assign GuardAnnuli ScreenGates SweepPass

variable {T : PeriodicTriangulation} {N ε η r R s L : ℝ}
  {hn : 20*T.dMax ≤ N} {he : ε ∈ Set.Icc 0 T.dMax}
  {K : Catalogue T hn he} {ω : T.V → Bool} {l k j m : ℕ}
  {run : History K.n k} {p : unitInterval} {profile : ℝ → ℝ}
  {E : GateTrees K ω η run} {starts : Set (Fin j → T.V)} {word : Fin j → Bool}
  {B : Bundle T starts r} {original : Fin j → List T.V}

namespace GateTrees

theorem landing (sc : Scales s L η (2*N) l) (hr : r ≤ N)
    (hpre : ∀ i, original i <+: B.path i)
    (src : Arms (Square.domain T hn he) ω B.start word original)
    (A : ∀ i, E.Anchor i) {index : Fin j → Fin k} {out : Fin j → List T.V}
    (ha : Extensions T.G ω B.start word (fun i => (A i).tree)
      (fun i => (A i).site) original index out) :
    ω ∈ free T starts word r η (2*N) := by
  let paths := followed A index out
  have hpaths := followed_paths ha sc src
  have head i := (followed_walk ha i).2.1
  have dom (i) (v) (hv : v ∈ paths i) : 0 < (T.pos v).im ∧ r - T.dMax ≤ box (T.pos v) := by
    rcases followed_support ha i v hv with h|h
    · exact B.domain i v ((hpre i).subset h)
    · have hu := E.domain sc (index i) v h
      exact ⟨hu.1,by linarith [hu.2,he.1,T.dMax_pos]⟩
  have interior' (i) (v) (hv : v ∈ paths i) (hne : v ≠ B.start i) : r < box (T.pos v) := by
    rcases followed_support ha i v hv with h|h
    · exact B.interior i v ((hpre i).subset h) hne
    · linarith [(E.domain sc (index i) v h).2, he.1, T.dMax_pos]
  let C : Bundle T starts r := ⟨B.start,B.permitted,B.close,paths,head,
    fun i => (followed_walk ha i).1,hpaths.simple,dom,interior',hpaths.disjoint⟩
  have below (i) (v) (hv : v ∈ original i) : box (T.pos v) ≤ 2*N - 4*T.dMax := by
    have h := K.geometry.region v ((src.arm i).inside _ hv)
    unfold outer at h
    linarith [he.1]
  have bound (i) (v) (hv : v ∈ paths i) : box (T.pos v) ≤ 2*N + η*(2*N) + T.dMax := by
    rcases followed_support ha i v hv with h|h
    · linarith [below i v h, mul_pos sc.pos sc.M_pos, T.dMax_pos]
    · exact E.bound _ _ h
  have cap (i) (v) (hv : v ∈ paths i) (hh : 2*N - 4*T.dMax < box (T.pos v)) :
      ‖T.pos v - E.endpoint (index i)‖ < 2 * rad η (2*N) (3/4) :=
    E.cap _ _ ((followed_support ha i v hv).resolve_left (fun h => hh.not_ge (below _ _ h))) hh
  exact ⟨⟨C,E.angle ∘ index,E.endpoint ∘ index,fun i => (E.patch _).frame,
    fun i => (E.actual _).face,fun i => (E.actual _).boundary,fun i => (E.actual _).height,
    fun i => E.marked _,fun _ _ h => E.spaced _ _ (ha.injective.ne h),
    fun i => ⟨_,(followed_walk ha i).2.2,(A _).across,(A _).ball,(A _).edge⟩,bound,cap⟩,
    followed_color ha⟩

end GateTrees

theorem Catalogue.separate (K : Catalogue T hn he) (sh : K.family.Shield)
    (hr : r ≤ N) (hR : 4*N ≤ R) (sc : Scales s L η (2*N) l)
    (hrsw : HasUniformEuclideanRSW T p s L profile) :
    source T starts word r R ∩ trial T K.family m N ε η ⊆ free T starts word r η (2*N) := by
  rintro ω ⟨⟨B,reach,paint⟩,ho⟩
  obtain ⟨original,hpre,src⟩ := trim_bundle hn he hr hR reach paint
  obtain ⟨k,hk,f,hf,stop⟩ := ArmSweep.finish ho
  obtain ⟨E⟩ := K.trial_trees sc hrsw ho hf hk.le
  obtain ⟨A⟩ := E.anchors
  obtain ⟨index,out,ha⟩ := GateTrees.routes A sc sh hf stop src
  exact GateTrees.landing sc hr hpre src A ha

/-- The geometric hypothesis for one trial only involves uncoloured,
individual, proper crossings of its buffered slab. -/
def HasCuts (T : PeriodicTriangulation) (N : ℝ) : Prop :=
  ∃ hn : 20*T.dMax ≤ N, ∃ ε : ℝ, ∃ g : Generic T N ε,
    ∃ P : Attachments T hn g.range, P.PolygonCuts

/-- One fixed choice suffices for all words, start sets and incoming
radii. In particular, the catalogue is independent of the configuration. -/
theorem HasCuts.test (h : HasCuts T N) :
    ∃ C : Test T N, ∀ {s L η : ℝ} {p : unitInterval} {profile : ℝ → ℝ} {l m j : ℕ}
      {starts : Set (Fin j → T.V)} {word : Fin j → Bool} {r R : ℝ},
      r ≤ N → 4*N ≤ R → Scales s L η (2*N) l → HasUniformEuclideanRSW T p s L profile →
      source T starts word r R ∩ C.good m η ⊆ free T starts word r η (2*N) := by
  obtain ⟨hn,ε,g,P,hcut⟩ := h
  obtain ⟨K,_,sh⟩ := P.shield_catalogue g hcut
  exact ⟨⟨_,K.family,ε,g.range,K.fits⟩,fun hr hR sc h => K.separate sh hr hR sc h⟩

end PercolationRSW.ArmSweep.Square
