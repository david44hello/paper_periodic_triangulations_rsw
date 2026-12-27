-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RouteTubeChain
public import PercolationRSW.RouteTubeGeometry

@[expose] public section

/-!
# A uniformly paid route from an actual transverse bar

For fixed normalized curves, first choose a mesh and finite samples. At
scale R buy the two runs of crosses in the original plane. Only the initial
trace is read in the moved frame. The event has finite support in the
dilated open set and can be combined with any choice of bar using realize.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Grid.RouteTube

open MeasureTheory GuardAnnuli

variable {T : PeriodicTriangulation} {out c : Bool} {R B η b s L : ℝ} {m : ℕ}
  {u : Index m η} {i : Fin m} {U V : Set ℂ} {D : Data out u i U V}
  {ω : T.V → Bool} {p : unitInterval} {profile : ℝ → ℝ}

/-- Geometry fixed at scale one, before the RSW parameters are chosen. -/
structure Plan (D : Data out u i U V) where
  B : ℝ
  positive : 0 < B
  b : ℝ
  clear : Clearance D B b
  N : ℕ
  t : ℕ → unitInterval
  first : t 0 = 0
  join_p : t N = 1
  step_p : ∀ j < N, ‖D.p (t (j+1)) - D.p (t j)‖ ≤ b
  M : ℕ
  r : ℕ → unitInterval
  join_q : r 0 = 0
  last : r M = 1
  step_q : ∀ j < M, ‖D.q (r (j+1)) - D.q (r j)‖ ≤ b

theorem Data.plan (D : Data out u i U V) : Nonempty (Plan D) := by
  obtain ⟨B,hB,b,H⟩ := D.clearance
  obtain ⟨N,t,hf,hp,ht⟩ := sample D.continuous_p H.pos
  obtain ⟨M,r,hq,hl,hr⟩ := sample D.continuous_q H.pos
  exact ⟨⟨B,hB,b,H,N,t,hf,hp,ht,M,r,hq,hl,hr⟩⟩

namespace Plan

variable (A : Plan D)

def initial (R : ℝ) (j : ℕ) := (R : ℂ)*D.p (A.t j)
def onward (R : ℝ) (j : ℕ) := (R : ℂ)*D.q (A.r j)

def price (profile : ℝ → ℝ) : ℝ :=
  (profile 4 * profile 4)^(A.N+1) * (profile 4 * profile 4)^(A.M+1)

theorem price_pos (h : 0 < profile 4) : 0 < A.price profile := by
  unfold price
  positivity

theorem start {P : Set T.V} (hR : 0 < R)
    (hp : Trace T ω c (R*A.b) (A.initial R) A.N P) : Start T out R u i P := by
  refine ⟨hp.linked,?_,?_,?_⟩
  · obtain ⟨v,hv,h⟩ := hp.first
    rw [initial,A.first] at h
    obtain ⟨z,hz,hd⟩ := normalize hR h
    refine ⟨v,hv,?_⟩
    rw [hz,view_scale,Complex.re_ofReal_mul]
    exact (mul_lt_mul_of_pos_left (A.clear.left z hd) hR).trans_eq (by ring)
  · obtain ⟨v,hv,h⟩ := hp.last
    rw [initial,A.join_p] at h
    obtain ⟨z,hz,hd⟩ := normalize hR h
    refine ⟨v,hv,?_⟩
    rw [hz,view_scale,Complex.re_ofReal_mul]
    exact lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_left (A.clear.right z hd) hR)
  · intro v hv
    obtain ⟨_,_,j,_,h⟩ := hp.info v hv
    obtain ⟨z,hz,hd⟩ := normalize hR (y := D.p (A.t j)) h
    rw [hz,view_scale,Complex.im_ofReal_mul,tangent_scale,← mul_sub,
      abs_mul,abs_of_pos hR,rad_scale]
    exact mul_le_mul_of_nonneg_left (A.clear.tube_p _ z hd).2.2 hR.le

/-- The two finite crossing events imply the local witness event. -/
theorem of_along (hR : 0 < R) (hb : T.dMax ≤ R*A.b)
    (h : ω ∈ along T c (R*A.b) (A.initial R) A.N ∩ along T c (R*A.b) (A.onward R) A.M) :
    ω ∈ event T out R A.B u i U V c := by
  have hf (j) (hj : j < A.N) : ‖A.initial R (j+1) - A.initial R j‖ ≤ R*A.b := by
    rw [initial,initial,norm_scale hR]
    exact mul_le_mul_of_nonneg_left (A.step_p j hj) hR.le
  have hg (j) (hj : j < A.M) : ‖A.onward R (j+1) - A.onward R j‖ ≤ R*A.b := by
    rw [onward,onward,norm_scale hR]
    exact mul_le_mul_of_nonneg_left (A.step_q j hj) hR.le
  have he : ‖A.initial R A.N - A.onward R 0‖ ≤ R*A.b := by
    rw [initial,onward,A.join_p,A.join_q,D.join,sub_self,norm_zero]
    exact T.dMax_nonneg.trans hb
  obtain ⟨P,Q,hp,hq,hm⟩ := joined hb hf hg he h
  refine ⟨P ∪ Q,hp.linked.union hq.linked hm,?_,?_,P,Set.subset_union_left,A.start hR hp⟩
  · rintro v (hv|hv)
    · obtain ⟨hc,⟨w,hw⟩,j,_,hd⟩ := hp.info v hv
      obtain ⟨z,hz,hn⟩ := normalize hR (y := D.p (A.t j)) hd
      obtain ⟨hu,hB,_⟩ := A.clear.tube_p _ z hn
      exact ⟨sites_of_scale hR hw hz hu hB,hc⟩
    · obtain ⟨hc,⟨w,hw⟩,j,_,hd⟩ := hq.info v hv
      obtain ⟨z,hz,hn⟩ := normalize hR (y := D.q (A.r j)) hd
      obtain ⟨hu,hB⟩ := A.clear.tube_q _ z hn
      exact ⟨sites_of_scale hR hw hz hu hB,hc⟩
  · obtain ⟨v,hv,hd⟩ := hq.last
    rw [onward,A.last] at hd
    obtain ⟨z,hz,hn⟩ := normalize hR hd
    exact ⟨v,Or.inr hv,z,A.clear.finish z hn,hz.symm⟩

theorem bound (hR : 0 < R) (h : HasUniformEuclideanRSW T p s L profile)
    (hs : s ≤ R*A.b) (hL : 4*(R*A.b) ≤ L) (c : Bool) :
    Annular.Bound p c (event T out R A.B u i U V c) (A.price profile) := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure
    infer_instance
  have H := (along_bound h hs hL c (A.initial R) A.N).inter
    (along_bound h hs hL c (A.onward R) A.M)
  exact ⟨preserves,⟨_,depends⟩,H.nn,
    H.lower.trans (measureReal_mono (fun _ hw => A.of_along hR (mesh h hs) hw))⟩

end Plan

/-- A fixed ball factor, scale threshold and strictly positive price
work simultaneously for either color and all larger scales. It suffices
to have RSW up to 4R at each such scale. -/
theorem Data.uniform_of_cutoff (D : Data out u i U V) (h4 : 0 < profile 4) (s : ℝ) :
    ∃ B > 0, ∃ R₀ > 0, ∃ a > 0, ∀ R ≥ R₀, ∀ {T : PeriodicTriangulation}
      {p : unitInterval} {L : ℝ}, HasUniformEuclideanRSW T p s L profile → 4*R ≤ L →
      ∀ c, Annular.Bound p c (event T out R B u i U V c) a := by
  obtain ⟨A⟩ := D.plan
  refine ⟨A.B,A.positive,max 1 (s/A.b),lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    A.price profile,A.price_pos h4,?_⟩
  intro R hR T p L h hL c
  obtain ⟨h1,h2⟩ := max_le_iff.mp hR
  have hr := zero_lt_one.trans_le h1
  exact A.bound hr h ((div_le_iff₀ A.clear.pos).mp h2)
    (by linarith [mul_le_mul_of_nonneg_left A.clear.small hr.le]) c

theorem Data.uniform (D : Data out u i U V) (h : ∀ L, HasUniformEuclideanRSW T p s L profile) :
    ∃ B > 0, ∃ R₀ > 0, ∃ a > 0, ∀ R ≥ R₀, ∀ c,
      Annular.Bound p c (event T out R B u i U V c) a := by
  obtain ⟨B,hB,R₀,hR₀,a,ha,H⟩ := D.uniform_of_cutoff ((h 1).2.1 4 (by norm_num)).1 s
  exact ⟨B,hB,R₀,hR₀,a,ha,fun R hR => H R hR (h (4*R)) le_rfl⟩

end PercolationRSW.ArmSweep.Flat.Grid.RouteTube
