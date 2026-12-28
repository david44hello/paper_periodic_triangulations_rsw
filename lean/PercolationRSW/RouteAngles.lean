-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RouteSafe
public import PercolationRSW.PairOrderArcs

@[expose] public section

/-!
# Angular interpolation from the normalized grid

The gap between two ordered headings stays strictly between zero and one
turn. We may check the gaps in any enumeration, while keeping the labels
of the layout fixed. In the upper half-plane both endpoints of each
interpolation lie in the open interval from zero to π.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Road

open GuardAnnuli RadialArm.ArcTubes PairOrder
open Grid.Both (Valid)
open Real (pi)

variable {m n k : ℕ} {α ε a b R h η s L : ℝ} {A : Fin m → AngleArc}
  {X : Fin m → ℂ} {θ : Fin m → ℝ} {half out : Bool} {σ : Equiv.Perm (Fin m)}
  {T : PeriodicTriangulation} {u v : Grid.Index m η} {word : Fin m → Bool} {ω : T.V → Bool}

theorem Layout.reindex (g : Layout half X θ) (σ : Equiv.Perm (Fin m)) :
    Layout half (X ∘ σ) (θ ∘ σ) :=
  ⟨fun i => g.unit (σ i),fun t ht => (g.injective t ht).comp σ.injective,
    fun hh i => g.upper hh (σ i)⟩

/-- Return to grid labels after constructing a layout in slot order. -/
theorem Layout.unpermute (g : Layout half (X ∘ σ) θ) :
    Layout half X (θ ∘ σ.symm) := by
  simpa only [Function.comp_def,Equiv.apply_symm_apply] using g.reindex σ.symm

theorem ray_ne_of_gap (hab : a < b) (hba : b < a + 2*pi) : ray a ≠ ray b := by
  intro he
  have e : Complex.exp (((b-a : ℝ) : ℂ) * Complex.I) = 1 := by
    unfold ray at he
    rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub,he]
    exact div_self (Complex.exp_ne_zero _)
  obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp e
  have eq : b-a = (z : ℝ)*(2*pi) := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hz]
    push_cast
    ring
  have hp : 0 < 2*pi := by positivity
  have h₀ : (0 : ℝ) < z := pos_of_mul_pos_left (eq ▸ sub_pos.mpr hab) hp.le
  have h₁ : (z : ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith : (z : ℝ)*(2*pi) < 1*(2*pi)) hp.le
  norm_cast at h₀ h₁
  omega

theorem ray_im_pos (ha : 0 < a) (hb : a < pi) : 0 < (ray a).im := by
  rw [ray,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,mul_one,mul_zero,add_zero,zero_add] using Real.sin_pos_of_pos_of_lt_pi ha hb

theorem mid_bounds (g : Pattern A α ε) (i : Fin m) :
    0 < RadialArm.mid (A i) ∧ RadialArm.mid (A i) < pi := by
  unfold RadialArm.mid
  constructor <;> linarith [g.upper.1,g.upper.2.1 i,(A i).lo_lt_hi]

theorem mid_strict (g : Pattern A α ε) : StrictMono (RadialArm.mid ∘ A) := by
  intro i j hij
  simp only [Function.comp_apply,RadialArm.mid]
  linarith [ordered g.upper.1 g.upper.2.2 i j hij,(A i).lo_lt_hi,(A j).lo_lt_hi]

theorem mid_gap (g : Pattern A α ε) {i j : Fin m} (hij : i < j) :
    RadialArm.mid (A i) < RadialArm.mid (A j) ∧
    RadialArm.mid (A j) < RadialArm.mid (A i) + 2*pi :=
  ⟨mid_strict g hij,by linarith [mid_bounds g i,mid_bounds g j,Real.pi_pos]⟩

/-- The same permutation is used at every interpolation time, including
both endpoints. Only differences of the destination angles are bounded. -/
theorem injective_of_gaps
    (hb : ∀ i, 0 < posAngle (X i) ∧ posAngle (X i) < 2*pi)
    (hs : StrictMono fun i => posAngle (X (σ i)))
    (hd : ∀ i j, i < j → θ (σ i) < θ (σ j) ∧ θ (σ j) < θ (σ i) + 2*pi)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Function.Injective fun i => ray (blend t (posAngle (X i)) (θ i)) := by
  have distinct (i j : Fin m) (hij : i < j) :
      ray (blend t (posAngle (X (σ i))) (θ (σ i))) ≠
      ray (blend t (posAngle (X (σ j))) (θ (σ j))) := by
    apply ray_ne_of_gap (blend_lt ht (hs hij) (hd i j hij).1)
    have hu : posAngle (X (σ j)) < posAngle (X (σ i)) + 2*pi := by
      linarith [(hb (σ j)).2,(hb (σ i)).1]
    refine (blend_lt ht hu (hd i j hij).2).trans_eq ?_
    unfold blend
    ring
  intro p q
  obtain ⟨i,rfl⟩ := σ.surjective p
  obtain ⟨j,rfl⟩ := σ.surjective q
  intro he
  rcases lt_trichotomy i j with h|h|h
  · exact (distinct i j h he).elim
  · exact congrArg σ h
  · exact (distinct j i h he.symm).elim

/-- Sorted starts go straight to the prescribed midpoint angles. -/
theorem layout_mid (g : Pattern A α ε) (hx : ∀ i, box (X i) = 1)
    (hb : ∀ i, 0 < posAngle (X i) ∧ posAngle (X i) < 2*pi)
    (hs : StrictMono (posAngle ∘ X))
    (hu : half = true → ∀ i, posAngle (X i) < pi) :
    Layout half X (RadialArm.mid ∘ A) := by
  refine ⟨hx,injective_of_gaps (σ := Equiv.refl _) hb hs (fun _ _ hij => mid_gap g hij),?_⟩
  intro hh i t ht
  apply ray_im_pos
  · exact (blend_const t 0).symm.trans_lt (blend_lt ht (hb i).1 (mid_bounds g i).1)
  · exact (blend_lt ht (hu hh i) (mid_bounds g i).2).trans_eq (blend_const t pi)

theorem grid_layout_mid (g : Pattern A α ε) (hr : Valid T R h η s L n)
    (hg : Grid.Admissible out R (thickness h R) u)
    (hs : StrictMono (gridAngle out u ∘ σ))
    (hu : half = true → ∀ i, 0 < (gridPoint out 1 u i).im) :
    Layout half (gridPoint out 1 u ∘ σ) (RadialArm.mid ∘ A) :=
  layout_mid g (fun i => gridPoint_box hr hg (σ i)) (fun i => gridPoint_angle hr hg (σ i))
    hs (fun hh i => (gridPoint_half_angle hr hg (σ i) (hu hh _)).2)

/-- One common order of the original paths on the two upper half-squares. -/
theorem joined_layout_mid (g : Pattern A α ε) (ha : Valid T a h η s L n)
    (hb : Valid T b h η s L k) (hab : a < b) (e : Grid.Both.Joined T true a b h word u v ω) :
    Layout true (gridPoint false 1 u ∘ gridSort v) (RadialArm.mid ∘ A) ∧
    Layout true (gridPoint true 1 v ∘ gridSort v) (RadialArm.mid ∘ A) := by
  have c := compatible_of_joined ha hb hab e
  exact ⟨grid_layout_mid g ha (e.inside.admissible ha.sc) c.inner (fun _ => c.inner_upper),
    grid_layout_mid g hb (e.outer.onGrid.admissible hb.sc) c.outer (fun _ => c.outer_upper)⟩

end PercolationRSW.ArmSweep.Flat.Road
