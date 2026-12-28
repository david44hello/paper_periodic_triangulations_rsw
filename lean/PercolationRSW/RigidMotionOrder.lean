-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RigidMotion
public import PercolationRSW.ArmRecoding
public import PercolationRSW.AnnularBlocks

@[expose] public section

/-!
# Rotation of the ordered bulk event and transport of buffered restrictions

Keep every list intact. A change of the angular origin cyclically permutes
the lists and shifts the color word by the same amount. In a block we do
this on the witnessing continuation, before restricting to the collar.
-/

namespace PercolationRSW

noncomputable section

variable {T : PeriodicTriangulation} {j : ℕ}

theorem IsArmIn.last_ne_center {x : ℂ} {r R : ℝ} {ω : T.V → Bool}
    {U : Set ℂ} {c : Bool} {l : List T.V}
    (h : IsArmIn T U c x r R ω l) (hR : T.dMax < R)
    {v : T.V} (hv : v ∈ l.getLast?) : T.pos v ≠ x := by
  obtain ⟨_, _, _, _, _, _, w, hw, hfar⟩ := h
  obtain ⟨_, rfl⟩ := List.mem_getLast?_eq_getLast hv
  rw [List.getLast_eq_getElem]
  intro heq
  rw [← heq] at hfar
  apply hR.not_ge
  refine hfar.trans ?_
  rcases hw with rfl | ha
  · rw [sub_self, norm_zero]
    exact T.dMax_nonneg
  · exact T.edge_dist_le_dMax ha

namespace PeriodicTriangulation

open Annular

private theorem angle_range (z : ℂ) : 0 ≤ posAngle z ∧ posAngle z < 2 * Real.pi := by
  unfold posAngle
  split <;> constructor <;> linarith [z.arg_le_pi, z.neg_pi_lt_arg, Real.pi_pos]

private theorem angle_coe (z : ℂ) : (posAngle z : Real.Angle) = z.arg := by
  unfold posAngle
  split <;> simp [Real.Angle.coe_add, Real.Angle.coe_two_pi]

/-- Change only the angular coordinate used to sort the outer ends. -/
private def angular (T : PeriodicTriangulation) (word : Fin j → Bool)
    (x : ℂ) (r R : ℝ) (c : ℂ) : Set (T.V → Bool) :=
  {ω | ∃ (a : Fin j → List T.V) (shift : Fin j),
    (∀ i, IsArmIn T Set.univ (word (i + shift)) x r R ω (a i)) ∧
    (∀ i k, i ≠ k → ∀ v ∈ a i, v ∉ a k) ∧
    (∀ i k : Fin j, i.val < k.val →
      ∀ v ∈ (a i).getLast?, ∀ w ∈ (a k).getLast?,
        posAngle (c * (T.pos v - x)) < posAngle (c * (T.pos w - x)))}

private theorem change_angle {word : Fin j → Bool} {x : ℂ} {r R : ℝ}
    {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0)
    (h : T.dMax < R ∨ ∀ v, T.pos v ≠ x) :
    angular T word x r R c ⊆ angular T word x r R d := by
  rintro σ ⟨a,shift,ha,hdis,ho⟩
  let : NeZero j := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt shift.isLt)⟩
  have hne (i) : a i ≠ [] := by
    obtain ⟨hn,_⟩ := ha i
    exact List.ne_nil_of_length_pos (by omega)
  let v i := (a i).getLast (hne i)
  have hv (i) : v i ∈ (a i).getLast? := List.getLast?_eq_some_getLast (hne i)
  let z i := T.pos (v i) - x
  have hz (i) : z i ≠ 0 := sub_ne_zero.mpr
    (h.elim (fun hR => (ha i).last_ne_center hR (hv i)) (fun he => he _))
  let t i := posAngle (c * z i) - c.arg + d.arg
  have he (i) : (t i : Real.Angle) = posAngle (d * z i) := by
    dsimp only [t]
    rw [Real.Angle.coe_add, Real.Angle.coe_sub, angle_coe, angle_coe,
      Complex.arg_mul_coe_angle hc (hz i), Complex.arg_mul_coe_angle hd (hz i)]
    abel
  have ht : StrictMono t := by
    intro i k hik
    exact add_lt_add_left (sub_lt_sub_right (ho i k hik _ (hv i) _ (hv k)) _) _
  have hs (i k : Fin j) (_ : i < k) : t k < t i + 2 * Real.pi := by
    dsimp only [t]
    linarith [(angle_range (c * z i)).1, (angle_range (c * z k)).2]
  obtain ⟨k,hk⟩ := ArmRecoding.cyclic_of_lift he ht hs
  refine ⟨fun i => a (i + k), k + shift, ?_, ?_, ?_⟩
  · intro i
    rw [← add_assoc]
    exact ha _
  · exact fun i u hiu => hdis _ _ fun e => hiu (add_right_cancel e)
  · intro i u hiu v₁ hv₁ v₂ hv₂
    obtain ⟨_,rfl⟩ := List.mem_getLast?_eq_getLast hv₁
    obtain ⟨_,rfl⟩ := List.mem_getLast?_eq_getLast hv₂
    exact hk (show i < u from hiu)

variable (T) (θ : ℝ) (x y : ℂ) (word : Fin j → Bool) (r R : ℝ)

/-- At small radii one can instead exclude a site exactly at the center.
This avoids assigning a direction to the zero displacement. -/
theorem reframe_armEvent_of_ne
    (h : T.dMax < R ∨ ∀ v, T.pos v ≠ unframe θ x y) :
    armEvent (T.reframe θ x) word y r R =
      armEvent T word (unframe θ x y) r R := by
  let c := Complex.exp (-(θ * Complex.I))
  have e (z : ℂ) : frame θ x z - y = c * (z - unframe θ x y) := by
    change _ = frame θ (unframe θ x y) z
    rw [← frame_sub_frame θ x (unframe θ x y) z, frame_unframe]
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  calc
    _ = angular T word (unframe θ x y) r R c := by
      simp only [armEvent, reframe_isArmIn, Set.preimage_univ, reframe_embedding, e]
      rfl
    _ = angular T word (unframe θ x y) r R 1 :=
      Set.Subset.antisymm (change_angle hc one_ne_zero h) (change_angle one_ne_zero hc h)
    _ = _ := by simp only [angular, one_mul, armEvent]

theorem reframe_armEvent (hR : T.dMax < R) :
    armEvent (T.reframe θ x) word y r R =
      armEvent T word (unframe θ x y) r R :=
  T.reframe_armEvent_of_ne θ x y word r R (.inl hR)

theorem reframe_armEvent_origin (hR : T.dMax < R) :
    armEvent (T.reframe θ x) word 0 r R = armEvent T word x r R := by
  rw [reframe_armEvent, unframe_zero]
  exact hR

/-! ## Buffered events -/

theorem reframe_collar :
    collar (T.reframe θ x) y r R = collar T (unframe θ x y) r R := by
  rw [collar, reframe_annulusVertsFinset, reframe_dMax]
  rfl

/-- Only continuations enclosing the buffered annulus have to agree. -/
theorem reframe_block (A : Family (T.reframe θ x)) (B : Family T)
    (h : ∀ a b, a ≤ r → R ≤ b → A a b = B a b) :
    block (T := T.reframe θ x) y A r R = block (T := T) (unframe θ x y) B r R := by
  ext ω
  have hm (v : T.V) : v ∈ collar (T.reframe θ x) y r R ↔ v ∈ collar T (unframe θ x y) r R :=
    Finset.ext_iff.mp (T.reframe_collar θ x y r R) v
  constructor
  · intro hw hle
    obtain ⟨a,b,ha,hb,σ,hσ,he⟩ := hw hle
    exact ⟨a,b,ha,hb,σ,(Set.ext_iff.mp (h a b ha hb) σ).mp hσ,
      fun v hv => he v ((hm v).mpr hv)⟩
  · intro hw hle
    obtain ⟨a,b,ha,hb,σ,hσ,he⟩ := hw hle
    exact ⟨a,b,ha,hb,σ,(Set.ext_iff.mp (h a b ha hb) σ).mpr hσ,
      fun v hv => he v ((hm v).mp hv)⟩

theorem reframe_block_armEvent (hR : T.dMax < R) :
    block (T := T.reframe θ x) y (armEvent (T.reframe θ x) word y) r R =
      block (T := T) (unframe θ x y) (armEvent T word (unframe θ x y)) r R :=
  T.reframe_block θ x y r R _ _ fun a b _ hb =>
    T.reframe_armEvent θ x y word a b (hR.trans_le hb)

theorem reframe_block_zero_armEvent :
    block (T := T.reframe 0 x) 0 (armEvent (T.reframe 0 x) word 0) r R =
      block (T := T) x (armEvent T word x) r R := by
  have hb := T.reframe_block 0 x 0 r R (armEvent (T.reframe 0 x) word 0)
    (armEvent T word x) (fun a b _ _ => T.reframe_zero_armEvent x word a b)
  rwa [unframe_zero] at hb

theorem reframe_block_halfPlaneArmEvent (hx : (Complex.exp (-(θ * Complex.I)) * x).im = 0) :
    block (T := T.reframe θ x) 0 (halfPlaneArmEvent (T.reframe θ x) 0 word 0) r R =
      block (T := T) x (halfPlaneArmEvent T θ word x) r R := by
  have hb := T.reframe_block θ x 0 r R (halfPlaneArmEvent (T.reframe θ x) 0 word 0)
    (halfPlaneArmEvent T θ word x) (fun a b _ _ => T.reframe_halfPlaneArmEvent θ x word a b hx)
  rwa [unframe_zero] at hb

end PeriodicTriangulation

end

end PercolationRSW
