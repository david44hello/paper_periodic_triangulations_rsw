-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.BareMain

@[expose] public section

/-!
# A priori probability of the bare central landing

No pass is used. In a narrower angular window, concatenate as many
ratio-six pieces as needed by positive association. Different windows
have disjoint supports. This gives a quantitative seed at every span,
including the long spans in the separation problem.
-/

namespace PercolationRSW.Annular.Turn

open MeasureTheory RadialArm RadialArm.ArcTubes PeriodicTriangulation
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {j : ℕ} {φ a b s R r t η δ ε : ℝ} {x z : ℂ}
  {H : Set ℂ} {I J : Fin j → AngleArc} {U V W : Ends j} {i : Fin j}
  {ω : T.V → Bool} {word : Fin j → Bool} {c : Bool}

variable {A : Fin j → AngleArc} {L P Q : Fin j → Set T.V} {q : ℝ}
  {θ : Parameters} {D : Event T}
  {α : ℝ} {S : Set T.V} {v : T.V} {ψ : ℝ}

def trimmed (I : Fin j → AngleArc) (h : 0 < ε)
    (hI : ∀ i, 2*ε ≤ (I i).hi - (I i).lo) (i : Fin j) : AngleArc :=
  ⟨mid (I i)-ε,mid (I i)+ε,
    by unfold mid; linarith [hI i,(I i).lo_nonneg],
    by unfold mid; linarith [hI i,(I i).hi_le],by linarith⟩

def apertures (φ : ℝ) (H : Set ℂ) (x : ℂ) (U : Ends j) (ε : ℝ) : Ends j where
  area i := {z | z ∈ H ∧ |φ + posAngle (coord φ (z-x)) - U.axis i| < ε}
  axis := U.axis

theorem Chart.shrink (g : Chart φ H x α I U) (he : 0 < ε) (hh : 2*ε ≤ α) :
    ∃ J : Fin j → AngleArc, Chart φ H x ε J (apertures φ H x U ε) ∧
      ∀ i, (apertures φ H x U ε).area i ⊆ U.area i := by
  let J := trimmed I he (fun i => hh.trans (g.width i))
  have h₁ (i) : (I i).lo ≤ mid (I i) - ε := by unfold mid; linarith [g.width i]
  have h₂ (i) : mid (I i) + ε ≤ (I i).hi := by unfold mid; linarith [g.width i]
  have point (i) (z : ℂ) : z ∈ (apertures φ H x U ε).area i ↔ z ∈ H ∧
      (J i).lo < posAngle (coord φ (z-x)) ∧ posAngle (coord φ (z-x)) < (J i).hi := by
    change (_ ∧ |φ + posAngle (coord φ (z-x)) - U.axis i| < ε) ↔ _
    rw [g.axis,abs_lt]
    dsimp only [J,trimmed]
    exact and_congr_right fun _ => by constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
  refine ⟨J, ⟨?_,?_,?_,?_,point⟩,?_⟩
  · intro i
    dsimp only [J,trimmed]
    linarith
  · exact fun i k hik => (h₂ i).trans_lt ((g.order i k hik).trans_le (h₁ k))
  · intro hn
    obtain ⟨hh,hx,hi⟩ := g.plane hn
    exact ⟨hh,hx,fun i => (h₂ i).trans (hi i)⟩
  · intro i
    change U.axis i = φ + mid (J i)
    rw [g.axis]
    unfold mid
    simp only [J,trimmed,mid]
    ring
  · intro i z hz
    obtain ⟨h,hlo,hhi⟩ := (point _ _).mp hz
    exact (g.area _ _).mpr ⟨h,(h₁ i).trans_lt hlo,hhi.trans_le (h₂ i)⟩

theorem near_ray (ht : 0 < t) (he : 0 < ε)
    (hz : z ∈ (apertures φ H x U ε).area i) (hd : |‖z-x‖-t| ≤ ε*t) :
    ‖z-rayFoot (U.axis i) x t‖ < 4*ε*t := by
  let w := coord φ (z-x)
  let α := U.axis i - φ
  have ha : |posAngle w - α| < ε := by
    rw [show posAngle w - α = φ + posAngle w - U.axis i by unfold α; ring]
    exact hz.2
  have hb := Garban.Grid.Ports.radial_error 0 w (8*t)
  have hc := Garban.Grid.Ports.point_lipschitz 0 (by positivity : 0 ≤ 8*t) (posAngle w) α
  rw [sub_zero, show 8*t/8 = t by ring,show ‖w‖ = ‖z-x‖ from norm_coord φ _] at hb
  rw [show 8*t/8 = t by ring] at hc
  have hrot : coord φ (z-rayFoot (U.axis i) x t) =
      w - Garban.Grid.Ports.point 0 (8*t) α := by
    unfold coord rayFoot w Garban.Grid.Ports.point α
    rw [← sub_sub, mul_sub, ← mul_assoc, ← Complex.exp_add, Complex.ofReal_sub,
      show 8*t/8 = t by ring, zero_add]
    unfold coord
    ring_nf
  rw [← norm_coord φ,hrot]
  apply lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (Garban.Grid.Ports.point 0 (8*t) (posAngle w)) _)
  linarith [mul_pos he ht,mul_lt_mul_of_pos_right ha ht]

def chainEvents (T : PeriodicTriangulation) (φ : ℝ) (H : Set ℂ) (x : ℂ)
    (I : Fin j → AngleArc) (U : Ends j) (word : Fin j → Bool)
    (δ : ℝ) (i : Fin j) (a : ℝ) : ℕ → Event T
  | 0 => paid T φ H x I I U U word δ a i
  | n+1 => paid T φ H x I I U U word δ a i ∩
      chainEvents T φ H x I U word δ i (6*a) n

theorem chain_bound (g : Chart φ H x η I U) (hp : 0 < a) (ha : s ≤ a)
    (h : Rates T η δ q s) (n : ℕ) :
    Bound halfParam (word i) (chainEvents T φ H x I U word δ i a n) (q^(n+1)) := by
  induction n generalizing a with
  | zero => simpa only [chainEvents,Nat.zero_add,pow_one] using h ⟨g,g⟩ ha word i
  | succ n ih =>
    rw [chainEvents,pow_succ' q (n+1)]
    exact (h ⟨g,g⟩ ha word i).inter (ih (by positivity) (by linarith))

theorem chain_sets (g : Chart φ H x η I U) (hp : 0 < a)
    (hs : δ ≤ 1/128) (n : ℕ) (h : ω ∈ chainEvents T φ H x I U word δ i a n) :
    ∃ L : Set T.V, CrossingSet T ω (U.area i) x (word i) a (6^(n+1)*a) L ∧
      Guard T L (U.axis i) x δ a := by
  have step {t : ℝ} {S : Set T.V} (e : LaneSection T ω H x (word i) (U.axis i) (U.axis i) δ t
      (lane T φ H x I I t i) S) :
      CrossingSet T ω (U.area i) x (word i) t (6*t) S := by
    refine {e.cross with inside := ?_}
    intro v hv
    have hz := (info (e.inside v hv)).2.2
    rw [g.area]
    simpa only [zone, Set.mem_ofPred_eq, window, blend_const] using hz
  induction n generalizing a with
  | zero =>
    rw [chainEvents] at h
    obtain ⟨S,e⟩ := h
    exact ⟨S,by simpa only [Nat.zero_add,pow_one] using step e,e.first⟩
  | succ n ih =>
    rw [chainEvents] at h
    obtain ⟨⟨S,e⟩,hh⟩ := h
    obtain ⟨L,hl,hg⟩ := ih (by positivity) hh
    rw [pow_succ (6:ℝ) (n+1),mul_assoc]
    exact ⟨S ∪ L,(step e).append hl (e.fromOutside δ le_rfl hs L hg),
      e.first.mono (fun _ hv => Or.inl hv)⟩

theorem single_prior (g : Chart φ H x η I U) (hp : 0 < a)
    (ha : s ≤ a) (hs : δ ≤ 1/128) (h : Rates T η δ q s)
    (n : ℕ) (hab : a ≤ b) (hu : b ≤ 6^(n+1)*a) :
    q^(n+1) ≤ T.critMeasure.real (event T (U.area i) (word i) x a b) := by
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  refine (chain_bound (i := i) (word := word) g hp ha h n).lower.trans
    (measureReal_mono (μ := T.critMeasure) ?_)
  intro ω hω
  obtain ⟨L,he,_⟩ := chain_sets g hp hs n hω
  obtain ⟨l,hl,_,hf,ht⟩ := he.path (hab.trans hu)
  exact RadialArm.restrict le_rfl hab hu ⟨l,hl,hf,ht⟩

theorem bare_of_narrow (g : Chart φ H x α I U) (he : 0 < ε) (hh : 2*ε ≤ α)
    (hp : 0 < a) (hb : 12*a ≤ b) (hm : T.dMax ≤ a) (hδ : T.dMax ≤ ε*(6*a)) :
    (⋂ i, event T ((apertures φ H x U ε).area i) (word i) x (6*a) b) ⊆
      bare T H x word U ε a b := by
  intro ω hw
  obtain ⟨_,_,hsub⟩ := g.shrink he hh
  choose l n hl hs ht using fun i => witness (Set.mem_iInter.mp hw i)
  let M := fun i => {z | z ∈ l i}
  have col (i) (z) (hz : z ∈ M i) := (hl i).choose_spec.2.2.1 z hz
  have zone' (i) (z) (hz : z ∈ M i) : T.pos z ∈ U.area i := hsub i (col _ _ hz).2
  have hm' (i) (z) (hz : z ∈ M i) : z ∈ collar T x (6*a) b :=
    ArmLanding.mem_annulus_of_arm (isArmInWithDefects_empty_iff.mpr (hl i)) (by linarith) hz
  refine ⟨M,?_,?_,?_,?_,fun i z hz _ => zone' i z hz,fun i z hz _ => zone' i z hz,?_,?_⟩
  · intro i
    have := n i
    exact ⟨Linked.list (hl i).choose_spec.2.1,fun z hz => (col i _ hz).1,
      fun z hz => ((g.area i _).mp (zone' i z hz)).1,
      ⟨(l i)[0],List.getElem_mem _,hs i⟩,
      ⟨(l i)[(l i).length-1],List.getElem_mem _,ht i⟩⟩
  · exact fun i k hik => Set.disjoint_left.mpr fun z hi hk =>
      Set.disjoint_left.mp (g.disjoint hik) (zone' i z hi) (zone' k z hk)
  · intro i z hz
    have h := collar_subset (T := T) (x := x) (r := 6*a) (R := b)
      (a := 6*a/2+T.dMax) (b := 2*b-T.dMax) (by linarith) (by linarith) (hm' i z hz)
    simpa only [collar,band,add_sub_cancel_right,sub_add_cancel] using h
  · intro i z hz
    obtain ⟨hh₁,hh₂⟩ := mem_collar (hm' i z hz)
    constructor <;> linarith
  · intro i
    have := n i
    have hz : (l i)[0] ∈ M i := List.getElem_mem _
    refine ⟨_,hz,near_ray (i := i) (by positivity) he (col i _ hz).2 ?_⟩
    rw [abs_le]
    constructor <;> linarith [(mem_collar (hm' i _ hz)).1,hs i,T.dMax_pos]
  · intro i
    have := n i
    have hz : (l i)[(l i).length-1] ∈ M i := List.getElem_mem _
    refine ⟨_,hz,near_ray (i := i) (by linarith : 0 < b) he (col i _ hz).2 ?_⟩
    rw [abs_le]
    have hε := mul_le_mul_of_nonneg_left (by linarith : 6*a ≤ b) he.le
    constructor <;> linarith [(mem_collar (hm' i _ hz)).2,ht i,T.dMax_pos]

/-- One uniform exponential lower estimate in the number of doublings
for the exact endpoint event used by the two passes. -/
theorem bare_prior (hBR : BollobasRiordanLR T) (he : 0 < ε) (hh : 2*ε ≤ α) :
    ∃ q s : ℝ, 0 < q ∧ 1 ≤ s ∧
      ∀ {j : ℕ} {φ : ℝ} {H : Set ℂ} {x : ℂ} {I : Fin j → AngleArc} {U : Ends j},
        Chart φ H x α I U → ∀ (word : Fin j → Bool) {r R : ℝ} {k d : ℕ}, s ≤ r →
        ArmSeparation.Window r R k d →
          (q^(d+1))^j ≤ T.critMeasure.real (bare T H x word U ε r (R/6)) := by
  let δ := min (1/128 : ℝ) (ε/128)
  have hd : 0 < δ := by unfold δ; positivity
  have hs : δ ≤ 1/128 := min_le_left _ _
  obtain ⟨q,s,hq,hs₀,hcost⟩ := rates hBR hd hs (min_le_right _ _)
  have : IsProbabilityMeasure T.critMeasure := by unfold critMeasure percMeasure; infer_instance
  refine ⟨q,max s (max T.dMax (T.dMax/ε)),hq,hs₀.trans (le_max_left _ _),?_⟩
  intro j φ H x I U g w r R k d hr hw
  simp only [max_le_iff] at hr
  obtain ⟨h₁,h₂,h₃⟩ := hr
  have hr' := zero_lt_one.trans_le (hs₀.trans h₁)
  have ht : T.dMax ≤ ε*(6*r) := by
    linarith [(div_le_iff₀ he).mp h₃,mul_pos he hr']
  have hR := hw.large
  have hspan : R/6 ≤ 6^(d+1)*(6*r) := by
    have hx := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 6) d
    have hy := mul_le_mul_of_nonneg_left hw.near.2.le (by positivity : 0 ≤ (2:ℝ)^d)
    rw [pow_succ]
    linarith [hw.far.1,mul_le_mul_of_nonneg_right hx hr'.le,show 0 ≤ (6:ℝ)^d*r by positivity]
  obtain ⟨J,g',_⟩ := g.shrink he hh
  refine le_trans ?_ (measureReal_mono (bare_of_narrow g he hh hr' (by linarith) h₂ ht))
  exact iInter_lower (p := halfParam) (by positivity) (by linarith) g'.disjoint
    (fun i => single_prior (word := w) (i := i) g' (by positivity) (by linarith)
      hs hcost d (by linarith) hspan)

end

end PercolationRSW.Annular.Turn
