-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RingArcAPI

@[expose] public section

/-!
# Fixed inner banks for a consecutive pair of windows

An inner site and any foot within one mesh length of it lie in the disk
controlled by the chart at radius 6r. Lift the foot in that chart, so
all slots share the same cut even when the axes are rotated.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.PairColor.Ring

open Annular Annular.Turn
open RadialArm (coord rayFoot norm_rayFoot)
open ArmSweep.Square
open scoped Classical

variable {T : PeriodicTriangulation} {x z : ℂ} {H D : Set ℂ} {φ α ε r R a : ℝ}
  {n : ℕ} {I : Fin n → AngleArc} {U : Ends n} {i j k : Fin n} {v w : Sites T x r R}

private theorem chart_arg (φ : ℝ) (hz : z ≠ 0) :
    ((φ + posAngle (coord φ z) : ℝ) : Real.Angle) = z.arg := by
  rw [Real.Angle.coe_add, ArmSweep.Flat.BulkLift.coe_angle, coord, ← neg_mul,
    ← Complex.ofReal_neg, Complex.arg_mul_coe_angle (Complex.exp_ne_zero _) hz,
    Complex.arg_exp_mul_I, ← Real.Angle.toReal_coe, Real.Angle.coe_toReal,
    Real.Angle.coe_neg, add_neg_cancel_left]

/-- One mesh length of freedom in placing the foot still leaves its
argument strictly inside the original chart arc. The domain used in
the window may differ from the domain of the chart. -/
theorem inner_foot_lift (g : Chart φ H x α I U) (he : 0 < ε) (hs : ε ≤ 1/128)
    (hw : ε ≤ α/128) (hm : T.dMax ≤ ε*r)
    (hv : v ∈ (windows T x φ D U ε r R i).inner) (hz : ‖T.pos v.val - z‖ ≤ T.dMax) :
    ∃ θ ∈ Set.Ioo (φ + (I i).lo) (φ + (I i).hi), (θ : Real.Angle) = (z-x).arg := by
  have hr : 0 < r := pos_of_mul_pos_right (T.dMax_pos.trans_le hm) he.le
  have hm' := hm.trans (mul_le_mul_of_nonneg_right hs hr.le)
  have hmask : mask T x φ D U ε r R i v.val := (Finset.mem_filter.mp hv.2).2
  have hl : low T r < ‖T.pos v.val - x‖ := hmask.1.1
  have hu := inner_bound (T := T) (x := x) (t := low T r) (u := high T R) (v := v.val) hv.1
  unfold low at hl hu
  have hnear := near_ray (t := 6*r) (by positivity) he
    (hmask.2.2 (.inl (by linarith [T.dMax_pos]))) (by
      rw [abs_le]
      constructor <;> linarith [T.dMax_pos])
  have hd : ‖z - rayFoot (U.axis i) x (6*r)‖ ≤ 8*ε*(6*r) := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (T.pos v.val) _).trans
    rw [norm_sub_rev z]
    linarith [T.dMax_pos]
  have harea := g.disk (by positivity) (by linarith : 0 < α) hs hw hd
  obtain ⟨_,lo,hi⟩ := (g.area i z).mp harea
  refine ⟨φ + posAngle (coord φ (z-x)), ⟨by linarith, by linarith⟩, chart_arg φ ?_⟩
  apply norm_pos_iff.mp
  linarith [norm_sub_le_norm_sub_add_norm_sub (T.pos v.val) z x]

/-- A point on the chosen circle close to an inner site belongs to
the corresponding open gap in the sense used by the annulus split. -/
theorem inner_foot_gap (g : Chart φ H x α I U) (he : 0 < ε) (hs : ε ≤ 1/128)
    (hw : ε ≤ α/128) (hm : T.dMax ≤ ε*r)
    (hv : v ∈ (windows T x φ D U ε r R i).inner)
    (ha : ‖z-x‖ = a) (hz : ‖T.pos v.val - z‖ ≤ T.dMax) :
    z ∈ BulkSplit.gap (fun y => ‖y‖) x a (φ + (I i).lo) (φ + (I i).hi) :=
  ⟨ha, inner_foot_lift g he hs hw hm hv hz⟩

/-- The true point bisects the inter-arc gap. The false point is at
the cut of the chart, even when the first or last arc abuts that cut.
Neither point depends on which two feet will be used. -/
def angleBank (x : ℂ) (φ : ℝ) (I : Fin n → AngleArc) (a : ℝ) (i j : Fin n) :
    Bool → ℂ
  | true => rayFoot (φ + ((I i).hi + (I j).lo)/2) x a
  | false => rayFoot (φ + 2*Real.pi) x a

theorem angleBank_norm (x : ℂ) (φ : ℝ) (I : Fin n → AngleArc) (ha : 0 ≤ a)
    (i j : Fin n) (b : Bool) : ‖angleBank x φ I a i j b - x‖ = a := by
  cases b <;> exact norm_rayFoot _ _ ha

private theorem ray_gap {θ s t : ℝ} (ha : 0 < a) (h : θ ∈ Set.Ioo s t) :
    rayFoot θ x a ∈ BulkSplit.gap (fun y => ‖y‖) x a s t := by
  refine ⟨norm_rayFoot _ _ ha.le, θ, h, ?_⟩
  rw [rayFoot, add_sub_cancel_left, mul_comm _ (a : ℂ), Complex.arg_ofReal_mul ha,
    Complex.arg_exp_mul_I, ← Real.Angle.toReal_coe, Real.Angle.coe_toReal]

private theorem in_turn {s : ℝ}
    (h : s ∈ Set.Ioo (φ + (I i).lo) (φ + (I i).hi)) :
    φ < s ∧ s < φ + 2*Real.pi :=
  ⟨by linarith [h.1, (I i).lo_nonneg], by linarith [h.2, (I i).hi_le]⟩

/-- The same banks work simultaneously for all real lifts in the two
open chart intervals. Only the ordering of these slots is needed here. -/
theorem angleBank_gaps (g : Chart φ H x α I U) (ha : 0 < a) (hij : i < j)
    {s t : ℝ} (hi : s ∈ Set.Ioo (φ + (I i).lo) (φ + (I i).hi))
    (hj : t ∈ Set.Ioo (φ + (I j).lo) (φ + (I j).hi)) :
    s < t ∧ t < s + 2*Real.pi ∧
      angleBank x φ I a i j true ∈ BulkSplit.gap (fun y => ‖y‖) x a s t ∧
      angleBank x φ I a i j false ∈ BulkSplit.gap (fun y => ‖y‖) x a t (s + 2*Real.pi) := by
  have ordered := g.order i j hij
  have left := (in_turn hi).1
  have right := (in_turn hj).2
  exact ⟨by linarith [hi.2, hj.1], by linarith,
    ray_gap ha ⟨by linarith [hi.2], by linarith [hj.1]⟩, ray_gap ha ⟨right, by linarith⟩⟩

/-- Every other slot lies in the complementary gap. A slot preceding
the first foot must be lifted by one full turn. -/
theorem other_slot_gap (g : Chart φ H x α I U) (hij : i.val + 1 = j.val)
    {s t : ℝ} (hi : s ∈ Set.Ioo (φ + (I i).lo) (φ + (I i).hi))
    (hj : t ∈ Set.Ioo (φ + (I j).lo) (φ + (I j).hi))
    (hki : k ≠ i) (hkj : k ≠ j) :
    BulkSplit.gap (fun y => ‖y‖) x a (φ + (I k).lo) (φ + (I k).hi) ⊆
      BulkSplit.gap (fun y => ‖y‖) x a t (s + 2*Real.pi) := by
  rintro z ⟨hz, θ, hθ, e⟩
  rcases show k < i ∨ j < k by omega with h | h
  · refine ⟨hz, θ + 2*Real.pi, ⟨?_, ?_⟩, ?_⟩
    · linarith [(in_turn hj).2, (in_turn hθ).1]
    · linarith [hθ.2, g.order k i h, hi.1]
    · rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero, e]
  · exact ⟨hz, θ, ⟨by linarith [hj.2, g.order j k h, hθ.1],
      by linarith [(in_turn hθ).2, (in_turn hi).1]⟩, e⟩

/-- Choose the lifts for any two specific feet on the same circle.
The last conclusion applies to every possible choice of foot at each
remaining start. No condition on the outer radius enters the proof. -/
theorem inner_bank_gaps (g : Chart φ H x α I U) (he : 0 < ε) (hs : ε ≤ 1/128)
    (hw : ε ≤ α/128) (hm : T.dMax ≤ ε*r) (ha : 0 < a) (hij : i.val + 1 = j.val)
    (hv : v ∈ (windows T x φ D U ε r R i).inner)
    (hw' : w ∈ (windows T x φ D U ε r R j).inner) {p q : ℂ}
    (hp : ‖p-x‖ = a) (dp : ‖T.pos v.val - p‖ ≤ T.dMax)
    (hq : ‖q-x‖ = a) (dq : ‖T.pos w.val - q‖ ≤ T.dMax) :
    ∃ s t : ℝ, (s : Real.Angle) = (p-x).arg ∧ (t : Real.Angle) = (q-x).arg ∧
      s < t ∧ t < s + 2*Real.pi ∧
      angleBank x φ I a i j true ∈ BulkSplit.gap (fun y => ‖y‖) x a s t ∧
      angleBank x φ I a i j false ∈ BulkSplit.gap (fun y => ‖y‖) x a t (s + 2*Real.pi) ∧
      ∀ k, k ≠ i → k ≠ j → ∀ u ∈ (windows T x φ D U ε r R k).inner,
        ∀ z : ℂ, ‖z-x‖ = a → ‖T.pos u.val - z‖ ≤ T.dMax →
          z ∈ BulkSplit.gap (fun y => ‖y‖) x a t (s + 2*Real.pi) := by
  obtain ⟨_,s,hi,ep⟩ := inner_foot_gap g he hs hw hm hv hp dp
  obtain ⟨_,t,hj,eq⟩ := inner_foot_gap g he hs hw hm hw' hq dq
  obtain ⟨lo,upper,ht,hf⟩ := angleBank_gaps g ha (by omega) hi hj
  refine ⟨s,t,ep,eq,lo,upper,ht,hf,?_⟩
  intro k hki hkj u hu z hz dz
  exact other_slot_gap g hij hi hj hki hkj (inner_foot_gap g he hs hw hm hu hz dz)

/-- Specialization to the common drawing. The first six conclusions
after the two lifts are the angular inputs for splitting the strokes.
All other inner points are on the false side of the pair. -/
theorem ArcPicture.bank_gaps (P : ArcPicture T x r R)
    (g : Chart φ H x α I U) (he : 0 < ε) (hs : ε ≤ 1/128)
    (hw : ε ≤ α/128) (hm : T.dMax ≤ ε*r) (hij : i.val + 1 = j.val)
    (hv : v ∈ (windows T x φ D U ε r R i).inner)
    (hw' : w ∈ (windows T x φ D U ε r R j).inner) :
    ∃ s t : ℝ, (s : Real.Angle) = (P.point v-x).arg ∧ (t : Real.Angle) = (P.point w-x).arg ∧
      s < t ∧ t < s + 2*Real.pi ∧
      angleBank x φ I P.a i j true ∈ BulkSplit.gap (fun y => ‖y‖) x P.a s t ∧
      angleBank x φ I P.a i j false ∈ BulkSplit.gap (fun y => ‖y‖) x P.a t (s + 2*Real.pi) ∧
      ∀ k, k ≠ i → k ≠ j → ∀ u ∈ (windows T x φ D U ε r R k).inner,
        P.point u ∈ BulkSplit.gap (fun y => ‖y‖) x P.a t (s + 2*Real.pi) := by
  have foot {k : Fin n} {u : Sites T x r R} (hu : u ∈ (windows T x φ D U ε r R k).inner) :
      ‖P.point u-x‖ = P.a ∧ ‖T.pos u.val - P.point u‖ ≤ T.dMax := by
    have h : mask T x φ D U ε r R k u.val := (Finset.mem_filter.mp hu.2).2
    exact (P.entry h.1 hu.1).2
  obtain ⟨s,t,ep,eq,lo,hi,ht,hf,other⟩ := inner_bank_gaps g he hs hw hm P.a_pos hij hv hw'
    (foot hv).1 (foot hv).2 (foot hw').1 (foot hw').2
  exact ⟨s,t,ep,eq,lo,hi,ht,hf,fun k hki hkj u hu =>
    other k hki hkj u hu (P.point u) (foot hu).1 (foot hu).2⟩

end PercolationRSW.PairColor.Ring
