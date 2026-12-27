-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RouteSafe

@[expose] public section

/-!
# Open tubes around the center paths

Use distance to the finite family of compact traces to choose mutually
disjoint neighbourhoods. The bound near the final circle is relative to
the actual radius, so it scales with the entire construction.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Road

open GuardAnnuli Metric

variable {out half : Bool} {m : ℕ} {ε η : ℝ} {i j : Fin m}
  {x y z : ℂ} {X : Fin m → ℂ} {θ : Fin m → ℝ}

def nearRay (out : Bool) (a ε : ℝ) (z : ℂ) : Prop :=
  (if out then ‖z‖ < 32/9 else 9/32 < ‖z‖) ∨
    ‖z - (‖z‖ : ℂ)*ray a‖ < ε*‖z‖

def sizes (out : Bool) (z : ℂ) : Prop :=
  if out then 1 < ‖z‖ ∧ ‖z‖ < 20/3 else 1/8 < ‖z‖ ∧ ‖z‖ < 3/2

def allowed (half out : Bool) (a ε : ℝ) : Set ℂ :=
  {z | InDomain half z ∧ 0 < level out 1 z ∧ sizes out z ∧ nearRay out a ε z}

def endZone (out : Bool) (a ε : ℝ) : Set ℂ :=
  if out then {z | 16/3 < ‖z‖ ∧ ‖z - (16/3 : ℂ)*ray a‖ < 4*ε*(16/3)}
  else {z | ‖z‖ < 3/16 ∧ ‖z - (3/16 : ℂ)*ray a‖ < 4*ε*(3/16)}

def tube (half out : Bool) (X : Fin m → ℂ) (θ : Fin m → ℝ) (η ε : ℝ) (i : Fin m) : Set ℂ :=
  allowed half out (θ i) ε ∩ ⋂ j : Fin m, {z | i ≠ j →
    3*rad η 8 (3/4) < ‖z-X j‖ ∧
    infDist z (trace out (X i) (θ i) η ε) < infDist z (trace out (X j) (θ j) η ε)}

theorem open_end (out : Bool) (a ε : ℝ) : IsOpen (endZone out a ε) := by
  unfold endZone
  split <;> rw [Set.ofPred_and] <;> apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop

theorem open_allowed (half out : Bool) (a ε : ℝ) : IsOpen (allowed half out a ε) := by
  have hh : IsOpen {z | InDomain half z} := by
    cases half
    · simp [InDomain]
    · simp only [InDomain,true_implies]
      exact isOpen_lt continuous_const Complex.continuous_im
  have hl : Continuous (level out 1) := by
    cases out <;> unfold level sign box <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
  have hs : IsOpen {z | sizes out z} := by
    cases out <;> simp only [sizes,Bool.false_eq_true,↓reduceIte] <;>
      rw [Set.ofPred_and] <;> apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop
  have hn : IsOpen {z | nearRay out a ε z} := by
    cases out <;> simp only [nearRay,Bool.false_eq_true,↓reduceIte] <;>
      rw [Set.ofPred_or] <;> apply IsOpen.union <;> apply isOpen_lt <;> fun_prop
  exact hh.inter ((isOpen_lt continuous_const hl).inter (hs.inter hn))

theorem open_tube (half out : Bool) (X : Fin m → ℂ) (θ : Fin m → ℝ) (η ε : ℝ) (i) :
    IsOpen (tube half out X θ η ε i) := by
  apply (open_allowed _ _ _ _).inter
  apply isOpen_iInter_of_finite
  intro j
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij,ne_eq,not_false_eq_true,true_implies]
    rw [Set.ofPred_and]
    apply IsOpen.inter
    · apply isOpen_lt <;> fun_prop
    · exact isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)

theorem disjoint (half out : Bool) (X : Fin m → ℂ) (θ : Fin m → ℝ) (η ε : ℝ) :
    Pairwise fun i k => Disjoint (tube half out X θ η ε i) (tube half out X θ η ε k) := by
  intro i k hik
  apply Set.disjoint_left.mpr
  intro z hz hw
  exact ((Set.mem_iInter.mp hz.2 k hik).2).asymm (Set.mem_iInter.mp hw.2 i hik.symm).2

theorem end_mem (h : Small η ε) (out : Bool) (a : ℝ) :
    (finish out ε : ℂ)*ray a ∈ endZone out a ε := by
  have he := h.eps
  have hp : 0 < finish out ε := by cases out <;> simp [finish] <;> linarith [h.small]
  have dist (r : ℝ) : ‖(finish out ε : ℂ)*ray a - (r : ℂ)*ray a‖ = |finish out ε-r| := by
    rw [← sub_mul,norm_mul,ray_norm,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  cases out
  · change ‖(finish false ε : ℂ)*ray a‖ < _ ∧ _
    rw [scaled _ hp.le,ray_norm,mul_one]
    have d := dist (3/16)
    push_cast at d
    simp only [finish,Bool.false_eq_true,↓reduceIte] at d ⊢
    rw [d,abs_lt]
    constructor <;> try constructor
    all_goals linarith
  · change 16/3 < ‖(finish true ε : ℂ)*ray a‖ ∧ _
    rw [scaled _ hp.le,ray_norm,mul_one]
    have d := dist (16/3)
    push_cast at d
    simp only [finish,↓reduceIte] at d ⊢
    rw [d,abs_lt]
    constructor <;> try constructor
    all_goals linarith

theorem Layout.inside (g : Layout half X θ) (h : Small η ε)
    (hd : 3*rad η 8 (3/4) ≤ 1/4)
    (sep : ∀ i j, i ≠ j → 30*rad η 8 (3/4) < ‖X i-X j‖)
    (hz : z ∈ trace out (X i) (θ i) η ε) : z ∈ tube half out X θ η ε i := by
  have hx := g.unit i
  refine ⟨⟨g.domain h hz,beyond h hx hz,radii h hx hz,?_⟩,Set.mem_iInter.mpr ?_⟩
  · by_cases near : if out then 32/9 ≤ ‖z‖ else ‖z‖ ≤ 9/32
    · right
      rw [sub_eq_zero.mpr (final_ray h hx hz near),norm_zero]
      exact mul_pos h.eps (trace_angle h hx hz).1
    · left
      cases out <;> simp at near ⊢ <;> assumption
  · intro j hij
    refine ⟨clearance h hx hz (g.unit j) hd
      (by linarith [sep i j hij,show 0 < rad η 8 (3/4) by unfold rad; have := h.eta; positivity]),
      ?_⟩
    rw [infDist_zero_of_mem hz]
    have hn : (trace out (X j) (θ j) η ε).Nonempty :=
      ⟨_,Or.inl ⟨η,⟨le_rfl,by linarith [h.eta]⟩,rfl⟩⟩
    exact ((compact _ _ _ _ _).isClosed.notMem_iff_infDist_pos hn).mp
      (Set.disjoint_left.mp (g.apart h out hij) hz)

end PercolationRSW.ArmSweep.Flat.Road
