-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.BulkSplitPeriod
public import PercolationRSW.BulkLift

@[expose] public section

/-!
# Two disjoint proper arcs in a closed annulus

The radial coordinate may be the box norm or the Euclidean norm.
Lift both arcs starting at angles specified on the inner boundary.
The open gaps are labelled counterclockwise, including gaps crossing
the branch cut.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Square.BulkSplit

open Set GuardAnnuli Real Flat.BulkLift

/-- Positive, continuous, homogeneous radial coordinate. -/
structure Radial (ρ : ℂ → ℝ) : Prop where
  cont : Continuous ρ
  pos : ∀ z, 0 < ρ z ↔ z ≠ 0
  scale : ∀ (u : ℝ), 0 < u → ∀ z, ρ ((u : ℂ)*z) = u * ρ z

theorem box_radial : Radial box := by
  refine ⟨by unfold box; fun_prop,fun z => ⟨ne_zero_of_box_pos,?_⟩,?_⟩
  · intro hn
    by_contra! h
    exact hn (Complex.ext (abs_nonpos_iff.mp (max_le_iff.mp h).1)
      (abs_nonpos_iff.mp (max_le_iff.mp h).2))
  · intro u hu z
    simp only [box,Complex.re_ofReal_mul,Complex.im_ofReal_mul,abs_mul,
      abs_of_pos hu,mul_max_of_nonneg _ _ hu.le]

theorem norm_radial : Radial (fun z => ‖z‖) :=
  ⟨continuous_norm,fun _ => norm_pos_iff,fun u hu z => by
    simp [Complex.norm_real,abs_of_pos hu]⟩

variable {ρ : ℂ → ℝ} {c z w : ℂ} {a b α β : ℝ} {p q : unitInterval → ℂ}

def annulus (ρ : ℂ → ℝ) (c : ℂ) (a b : ℝ) : Set ℂ :=
  {z | a ≤ ρ (z-c) ∧ ρ (z-c) ≤ b}

/-- An open interval of directions on the inner rim, in real lifts. -/
def gap (ρ : ℂ → ℝ) (c : ℂ) (a α β : ℝ) : Set ℂ :=
  {z | ρ (z-c) = a ∧ ∃ θ ∈ Ioo α β, (θ : Real.Angle) = (z-c).arg}

/-- A proper simple arc directed from the inner to the outer rim. -/
structure ProperArc (ρ : ℂ → ℝ) (c : ℂ) (a b : ℝ) (p : unitInterval → ℂ) : Prop where
  cont : Continuous p
  inj : Function.Injective p
  start : ρ (p 0 - c) = a
  finish : ρ (p 1 - c) = b
  interior : ∀ t, t ≠ 0 → t ≠ 1 → a < ρ (p t - c) ∧ ρ (p t - c) < b

def point (ρ : ℂ → ℝ) (c : ℂ) (a b : ℝ) (x : Strip) : ℂ :=
  let v := Complex.exp (x.1 * Complex.I)
  c + ((SlabSplit.radius a b x.2 / ρ v : ℝ) : ℂ) * v

private theorem radius_bounds (h : a < b) (t : unitInterval) :
    a ≤ SlabSplit.radius a b t ∧ SlabSplit.radius a b t ≤ b := by
  unfold SlabSplit.radius
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.le) t.property.1),
    by linarith [mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr h.le)]⟩

def height (a b r : ℝ) : unitInterval :=
  projIcc 0 1 zero_le_one ((r-a)/(b-a))

private theorem radius_height (h : a < b) {r} (hr : a ≤ r ∧ r ≤ b) :
    SlabSplit.radius a b (height a b r) = r := by
  have hm : (r-a)/(b-a) ∈ unitInterval :=
    ⟨div_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr h.le),
      (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right hr.2 _)⟩
  simp only [height,projIcc_of_mem _ hm,SlabSplit.radius,
    mul_div_cancel₀ _ (sub_pos.mpr h).ne',add_sub_cancel]

namespace Radial

variable (R : Radial ρ)

include R

theorem unique (hz : 0 < ρ z) (he : ρ z = ρ w)
    (ha : (z.arg : Real.Angle) = w.arg) : z = w := by
  have hn := (R.pos z).mp hz
  have hw := (R.pos w).mp (hz.trans_eq he)
  have hm := (Complex.arg_eq_arg_iff hn hw).mp (Complex.arg_coe_angle_eq_iff.mp ha)
  let u := ‖w‖ / ‖z‖
  have hu : 0 < u := div_pos (norm_pos_iff.mpr hw) (norm_pos_iff.mpr hn)
  have eq : (u : ℂ) * z = w := by simpa [u] using hm
  have h := R.scale u hu z
  rw [eq,← he] at h
  have e : u = 1 := mul_right_cancel₀ hz.ne' (h.symm.trans (one_mul _).symm)
  simpa [e] using eq

theorem coordinates (ha : 0 < a) (h : a < b) (c : ℂ) (x : Strip) :
    ρ (point ρ c a b x - c) = SlabSplit.radius a b x.2 ∧
    ((point ρ c a b x - c).arg : Real.Angle) = x.1 := by
  have hp := (R.pos _).mpr (Complex.exp_ne_zero (x.1 * Complex.I))
  have hs := div_pos (ha.trans_le (radius_bounds h x.2).1) hp
  simp only [point,add_sub_cancel_left,R.scale _ hs,div_mul_cancel₀ _ hp.ne',
    Complex.arg_ofReal_mul hs,Complex.arg_exp_mul_I,← Real.Angle.toReal_coe,
    Real.Angle.coe_toReal,and_self]

theorem restore (ha : 0 < a) (h : a < b) (hz : z ∈ annulus ρ c a b)
    (he : (α : Real.Angle) = (z-c).arg) :
    point ρ c a b (α,height a b (ρ (z-c))) = z := by
  obtain ⟨hr,ht⟩ := R.coordinates ha h c (α,height a b (ρ (z-c)))
  change ρ _ = SlabSplit.radius a b (height a b (ρ (z-c))) at hr
  rw [radius_height h hz] at hr
  exact sub_left_inj.mp (R.unique ((ha.trans_le hz.1).trans_eq hr.symm) hr (ht.trans he))

theorem range_point (ha : 0 < a) (h : a < b) (c : ℂ) :
    range (point ρ c a b) = annulus ρ c a b := by
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    change a ≤ ρ _ ∧ ρ _ ≤ b
    rw [(R.coordinates ha h c x).1]
    exact radius_bounds h _
  · exact fun z hz => ⟨_,R.restore ha h hz (α := (z-c).arg) rfl⟩

theorem projection (ha : 0 < a) (h : a < b) (c : ℂ) :
    Projection (point ρ c a b) (2*π) := by
  refine ⟨two_pi_pos,?_,?_,?_⟩
  · let v := fun x : Strip => Complex.exp (x.1 * Complex.I)
    have cv : Continuous v := by unfold v; fun_prop
    have hc : Continuous (fun x : Strip => SlabSplit.radius a b x.2 / ρ (v x)) :=
      Continuous.div (by unfold SlabSplit.radius; fun_prop) (R.cont.comp cv)
        (fun x => ((R.pos _).mpr (Complex.exp_ne_zero _)).ne')
    exact continuous_const.add ((Complex.continuous_ofReal.comp hc).mul cv)
  · intro x
    obtain ⟨hr,ht⟩ := R.coordinates ha h c x
    obtain ⟨hr',ht'⟩ := R.coordinates ha h c (shift (2*π) x)
    apply sub_left_inj.mp
    apply R.unique ((ha.trans_le (radius_bounds h x.2).1).trans_eq hr'.symm)
      (hr'.trans hr.symm)
    rw [ht',ht]
    change ((x.1 + 2*π : ℝ) : Real.Angle) = _
    rw [Real.Angle.coe_add,Real.Angle.coe_two_pi,add_zero]
  · intro x y he
    obtain ⟨hx,tx⟩ := R.coordinates ha h c x
    obtain ⟨hy,ty⟩ := R.coordinates ha h c y
    rw [he,hy] at hx
    rw [he,ty] at tx
    have e : x.2 = y.2 := Subtype.ext
      (mul_left_cancel₀ (sub_pos.mpr h).ne' (add_left_cancel hx.symm))
    obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp tx
    cases k with
    | ofNat n =>
      refine ⟨n,Or.inl (Prod.ext ?_ e)⟩
      change x.1 + n * (2*π) = y.1
      change y.1 - x.1 = 2 * π * ((n : ℤ) : ℝ) at hk
      rw [Int.cast_natCast] at hk
      linarith
    | negSucc n =>
      refine ⟨n+1,Or.inr (Prod.ext ?_ e.symm)⟩
      change y.1 + ↑(n+1 : ℕ) * (2*π) = x.1
      rw [Int.cast_negSucc] at hk
      linarith

theorem gap_iff (ha : 0 < a) (h : a < b) :
    z ∈ gap ρ c a α β ↔ ∃ t ∈ Ioo α β, point ρ c a b (t,0) = z := by
  constructor
  · rintro ⟨e,t,ht,he⟩
    have hr : z ∈ annulus ρ c a b := ⟨e.ge,e.le.trans h.le⟩
    refine ⟨t,ht,?_⟩
    have hp := R.restore ha h hr he
    simpa [height,e] using hp
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨hr,he⟩ := R.coordinates ha h c (t,0)
    exact ⟨by simpa [SlabSplit.radius] using hr,t,ht,he.symm⟩

end Radial

namespace ProperArc

variable (hp : ProperArc ρ c a b p)

include hp

theorem inside (h : a < b) (t) : p t ∈ annulus ρ c a b := by
  change a ≤ ρ (p t - c) ∧ ρ (p t - c) ≤ b
  by_cases h₀ : t = 0
  · rw [h₀,hp.start]
    exact ⟨le_rfl,h.le⟩
  by_cases h₁ : t = 1
  · rw [h₁,hp.finish]
    exact ⟨h.le,le_rfl⟩
  exact ⟨(hp.interior t h₀ h₁).1.le,(hp.interior t h₀ h₁).2.le⟩

/-- Lift from any representative of the inner foot. Injectivity of the
original parametrization implies injectivity of this lift. -/
theorem lift (R : Radial ρ) (ha : 0 < a) (h : a < b)
    (e : (α : Real.Angle) = (p 0 - c).arg) :
    ∃ γ, Arc γ ∧ (γ 0).1 = α ∧ point ρ c a b ∘ γ = p := by
  have hc : Continuous (fun t => p t - c) := hp.cont.sub continuous_const
  obtain ⟨θ,hθ,h₀⟩ := lift_start hc
    (fun t => (R.pos _).mp (ha.trans_le (hp.inside h t).1)) e
  let γ : unitInterval → Strip := fun t => (θ t,height a b (ρ (p t - c)))
  have eq : point ρ c a b ∘ γ = p :=
    funext fun t => R.restore ha h (hp.inside h t) (hθ.angle t)
  have hr (t) : SlabSplit.radius a b (γ t).2 = ρ (p t - c) :=
    radius_height h (hp.inside h t)
  refine ⟨γ,⟨?_,?_,?_,?_⟩,h₀,eq⟩
  · exact hθ.continuous.prodMk (continuous_projIcc.comp
      (((R.cont.comp hc).sub continuous_const).div_const _))
  · exact Function.Injective.of_comp (f := point ρ c a b) (eq.symm ▸ hp.inj)
  · intro t
    constructor
    · intro ht
      have er := hr t
      rw [ht] at er
      have ez : a = ρ (p t - c) := by simpa [SlabSplit.radius] using er
      by_contra ne
      have h₁ : t ≠ 1 := by rintro rfl; exact h.ne (ez.trans hp.finish)
      exact (hp.interior t ne h₁).1.ne ez
    · rintro rfl
      simp [γ,height,hp.start]
  · intro t
    constructor
    · intro ht
      have er := hr t
      rw [ht] at er
      have ez : b = ρ (p t - c) := by simpa [SlabSplit.radius] using er
      by_contra ne
      have h₀ : t ≠ 0 := by rintro rfl; exact h.ne (hp.start.symm.trans ez.symm)
      exact (hp.interior t h₀ ne).2.ne' ez
    · rintro rfl
      simp [γ,height,hp.finish,(sub_pos.mpr h).ne']

end ProperArc

/-- The true side is incident to the counterclockwise inner gap from
the first foot to the second. The false side takes the remaining gap.
The two bank points can be prescribed anywhere in the respective gaps. -/
theorem Radial.split_at (R : Radial ρ) (ha : 0 < a) (h : a < b)
    (hp : ProperArc ρ c a b p) (hq : ProperArc ρ c a b q)
    (hd : Disjoint (range p) (range q))
    (ep : (α : Real.Angle) = (p 0 - c).arg) (eq : (β : Real.Angle) = (q 0 - c).arg)
    (lo : α < β) (hi : β < α + 2*π) {bank : Bool → ℂ}
    (ht : bank true ∈ gap ρ c a α β) (hf : bank false ∈ gap ρ c a β (α + 2*π)) :
    ∃ U, Split (annulus ρ c a b) (range p ∪ range q) bank U ∧
      gap ρ c a α β ⊆ U true ∧ gap ρ c a β (α + 2*π) ⊆ U false := by
  obtain ⟨γ,g,hγ,eg⟩ := hp.lift R ha h ep
  obtain ⟨δ,d,hδ,ed⟩ := hq.lift R ha h eq
  have e := (R.projection ha h c).split g d (by rw [eg]; exact hp.inj)
    (by rw [eg,ed]; exact hd) (by rwa [hγ,hδ]) (by rwa [hγ,hδ]) (bank := bank)
    (by rw [hγ,hδ]; exact (R.gap_iff ha h).mp ht)
    (by rw [hγ,hδ]; exact (R.gap_iff ha h).mp hf)
  rw [eg,ed,hγ,hδ,R.range_point ha h] at e
  obtain ⟨U,hu,lt,lf⟩ := e
  refine ⟨U,hu,?_,?_⟩
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := (R.gap_iff ha h).mp hz
    exact lt t ht
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := (R.gap_iff ha h).mp hz
    exact lf t ht

/-- Existence form. No angular branch, lift or bank data are required. -/
theorem Radial.split (R : Radial ρ) (ha : 0 < a) (h : a < b)
    (hp : ProperArc ρ c a b p) (hq : ProperArc ρ c a b q)
    (hd : Disjoint (range p) (range q)) :
    ∃ (α β : ℝ) (bank : Bool → ℂ) (U : Bool → Set ℂ),
      (α : Real.Angle) = (p 0 - c).arg ∧ (β : Real.Angle) = (q 0 - c).arg ∧
      α < β ∧ β < α + 2*π ∧
      bank true ∈ gap ρ c a α β ∧ bank false ∈ gap ρ c a β (α + 2*π) ∧
      Split (annulus ρ c a b) (range p ∪ range q) bank U ∧
      gap ρ c a α β ⊆ U true ∧ gap ρ c a β (α + 2*π) ⊆ U false := by
  let α := posAngle (p 0 - c)
  let t := posAngle (q 0 - c)
  have ep : (α : Real.Angle) = (p 0 - c).arg := coe_angle _
  have et : (t : Real.Angle) = (q 0 - c).arg := coe_angle _
  have ne : α ≠ t := by
    intro e
    have eq := R.unique (ha.trans_eq hp.start.symm) (hp.start.trans hq.start.symm)
      (ep.symm.trans ((congrArg Real.Angle.coe e).trans et))
    exact Set.disjoint_left.mp hd (mem_range_self 0) ⟨0,(sub_left_inj.mp eq).symm⟩
  obtain ⟨β,eq,lo,hi⟩ : ∃ β : ℝ, (β : Real.Angle) = (q 0 - c).arg ∧
      α < β ∧ β < α + 2*π := by
    have ap : 0 ≤ α ∧ α < 2*π := angle_bounds _
    have at' : 0 ≤ t ∧ t < 2*π := angle_bounds _
    rcases ne.lt_or_gt with lt|gt
    · exact ⟨t,et,lt,by linarith⟩
    · exact ⟨t + 2*π,by rw [Real.Angle.coe_add,Real.Angle.coe_two_pi,add_zero,et],
        by linarith,by linarith⟩
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr lo
  obtain ⟨y,hy⟩ := nonempty_Ioo.mpr hi
  let bank := fun i : Bool => point ρ c a b (if i then x else y,0)
  have ht : bank true ∈ gap ρ c a α β := (R.gap_iff ha h).mpr ⟨x,hx,rfl⟩
  have hf : bank false ∈ gap ρ c a β (α + 2*π) := (R.gap_iff ha h).mpr ⟨y,hy,rfl⟩
  obtain ⟨U,H⟩ := R.split_at ha h hp hq hd ep eq lo hi ht hf
  exact ⟨α,β,bank,U,ep,eq,lo,hi,ht,hf,H⟩

/-- Specialization to the full square annulus. -/
theorem split_box (ha : 0 < a) (h : a < b)
    (hp : ProperArc box 0 a b p) (hq : ProperArc box 0 a b q)
    (hd : Disjoint (range p) (range q)) :
    ∃ bank U, Split {z : ℂ | a ≤ box z ∧ box z ≤ b} (range p ∪ range q) bank U := by
  obtain ⟨_,_,bank,U,_,_,_,_,_,_,hs,_⟩ := box_radial.split ha h hp hq hd
  exact ⟨bank,U,by simpa only [annulus,sub_zero] using hs⟩

/-- Exact inner-rim traces. Normalize an arbitrary direction into one
turn beginning at the first foot. The complement omits both feet. -/
theorem Radial.inner_gaps (R : Radial ρ) (ha : 0 < a) (h : a < b)
    (hp : ProperArc ρ c a b p) (hq : ProperArc ρ c a b q)
    (ep : (α : Real.Angle) = (p 0 - c).arg) (eq : (β : Real.Angle) = (q 0 - c).arg)
    {bank : Bool → ℂ} {U : Bool → Set ℂ}
    (H : Split (annulus ρ c a b) (range p ∪ range q) bank U)
    (lt : gap ρ c a α β ⊆ U true) (lf : gap ρ c a β (α + 2*π) ⊆ U false) :
    {z | ρ (z-c) = a} ∩ U true = gap ρ c a α β ∧
    {z | ρ (z-c) = a} ∩ U false = gap ρ c a β (α + 2*π) := by
  have cover {z} (hz : ρ (z-c) = a) (hu : z ∈ U true ∪ U false) :
      z ∈ gap ρ c a α β ∨ z ∈ gap ρ c a β (α + 2*π) := by
    have miss := (H.complement z ⟨hz.ge,hz.le.trans h.le⟩).mpr hu
    let t := toIcoMod two_pi_pos α (z-c).arg
    have ht : t ∈ Ico α (α + 2*π) := toIcoMod_mem_Ico _ _ _
    have et : (t : Real.Angle) = (z-c).arg := Real.Angle.coe_toIcoMod _ _
    have pos := ha.trans_eq hz.symm
    have left : α < t := lt_of_le_of_ne ht.1 (by
      intro he
      have e := R.unique pos (hz.trans hp.start.symm)
        (et.symm.trans ((congrArg Real.Angle.coe he.symm).trans ep))
      exact miss (Or.inl ⟨0,(sub_left_inj.mp e).symm⟩))
    rcases lt_trichotomy t β with l|e|r
    · exact Or.inl ⟨hz,t,⟨left,l⟩,et⟩
    · have he := R.unique pos (hz.trans hq.start.symm)
        (et.symm.trans ((congrArg Real.Angle.coe e).trans eq))
      exact (miss (Or.inr ⟨0,(sub_left_inj.mp he).symm⟩)).elim
    · exact Or.inr ⟨hz,t,⟨r,ht.2⟩,et⟩
  constructor
  · refine Subset.antisymm ?_ (fun _ hz => ⟨hz.1,lt hz⟩)
    exact fun _ hz => (cover hz.1 (Or.inl hz.2)).resolve_right
      fun hf => Set.disjoint_left.mp H.disjoint hz.2 (lf hf)
  · refine Subset.antisymm ?_ (fun _ hz => ⟨hz.1,lf hz⟩)
    exact fun _ hz => (cover hz.1 (Or.inr hz.2)).resolve_left
      fun ht => Set.disjoint_left.mp H.disjoint (lt ht) hz.2

/-- Square annulus with both sides identified on the entire inner rim. -/
theorem split_box_gaps (ha : 0 < a) (h : a < b)
    (hp : ProperArc box 0 a b p) (hq : ProperArc box 0 a b q)
    (hd : Disjoint (range p) (range q)) :
    ∃ (α β : ℝ) (bank : Bool → ℂ) (U : Bool → Set ℂ),
      (α : Real.Angle) = (p 0).arg ∧ (β : Real.Angle) = (q 0).arg ∧
      α < β ∧ β < α + 2*π ∧
      bank true ∈ gap box 0 a α β ∧ bank false ∈ gap box 0 a β (α + 2*π) ∧
      Split {z : ℂ | a ≤ box z ∧ box z ≤ b} (range p ∪ range q) bank U ∧
      {z | box z = a} ∩ U true = gap box 0 a α β ∧
      {z | box z = a} ∩ U false = gap box 0 a β (α + 2*π) := by
  obtain ⟨α,β,bank,U,ep,eq,lo,hi,ht,hf,H,lt,lf⟩ := box_radial.split ha h hp hq hd
  have gaps := box_radial.inner_gaps ha h hp hq ep eq H lt lf
  refine ⟨α,β,bank,U,by simpa only [sub_zero] using ep,by simpa only [sub_zero] using eq,
    lo,hi,ht,hf,by simpa only [annulus,sub_zero] using H,?_⟩
  simpa only [sub_zero] using gaps

end PercolationRSW.ArmSweep.Square.BulkSplit
