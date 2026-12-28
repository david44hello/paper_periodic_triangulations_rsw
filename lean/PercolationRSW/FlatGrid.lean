-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatArrival
public import PercolationRSW.SweepPassLanding

@[expose] public section

/-!
# Finite rounding of free ends on either square boundary

Use one bin in the moved coordinates of each arm. Different arms may use
the same half-side. The optional predicate on tuples can record arbitrary
geometric information, including the other end of the arms.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Grid

open GuardAnnuli ScreenGates
open SweepPass (width width_pos)
open ArmSeparation (gridSize grid_covers)

variable {T : PeriodicTriangulation} {out : Bool} {R t η s L : ℝ} {m l : ℕ}
  {paths : Fin m → List T.V} {f : Fin m → Face} {z : Fin m → ℂ}
  {word : Fin m → Bool} {ω : T.V → Bool}

abbrev Index (m : ℕ) (η : ℝ) := Fin m → Face × Fin (gridSize (width η))

theorem card (m : ℕ) (η : ℝ) :
    Fintype.card (Index m η) = (8 * gridSize (width η)) ^ m := by
  have hf : Fintype.card Face = 8 := by decide
  simp [Index, hf]

def faces (u : Index m η) (i : Fin m) : Face := (u i).1

def rounded (R : ℝ) (u : Index m η) (i : Fin m) : ℂ :=
  ⟨8*R, ArmSeparation.center (width η) (u i).2 * (8*R)⟩

structure Free (T : PeriodicTriangulation) (out : Bool) (R t η : ℝ)
    (paths : Fin m → List T.V) (f : Fin m → Face) (z : Fin m → ℂ) : Prop where
  walk : ∀ i, IsVertexWalk T.G (paths i)
  disjoint : ∀ i k, i ≠ k → (paths i).Disjoint (paths k)
  window : ∀ i, FreeEnd T out R t η (f i) (z i) (paths i)
  spaced : ∀ i k, i ≠ k → f i = f k → rad η (8*R) (1/2) < |(z i).im - (z k).im|

structure OnGrid (T : PeriodicTriangulation) (out : Bool) (R t η : ℝ)
    (paths : Fin m → List T.V) (z : Fin m → ℂ) (u : Index m η) : Prop
    extends Free T out R t η paths (faces u) z where
  near : ∀ i, ‖z i - rounded R u i‖ ≤ rad η (8*R) (3/4) / 4

def Paint (T : PeriodicTriangulation) (word : Fin m → Bool) (paths : Fin m → List T.V)
    (ω : T.V → Bool) : Prop := ∀ i, ∀ v ∈ paths i, ω v = word i

theorem of_served {original : Fin m → List T.V}
    (h : Served T out R t η ω word original paths f z) :
    Free T out R t η paths f z ∧ Paint T word paths ω :=
  ⟨⟨h.walk,h.disjoint,h.window,h.spaced⟩,h.color⟩

theorem Free.round (h : Free T out R t η paths f z) (sc : Scales s L η (8*R) l)
    (ht : Size T R t) : ∃ u : Index m η, faces u = f ∧ OnGrid T out R t η paths z u := by
  have hp := sc.M_pos
  have hy (i : Fin m) : (z i).im / (8*R) ∈ Set.Icc (0 : ℝ) 2 := by
    obtain ⟨a,b⟩ := (h.window i).margin
    obtain ⟨c,d,_⟩ := (f i).interval out R ht.rp
    exact ⟨div_nonneg (by linarith [ht.tp, sc.rad_pos (1/8)]) hp.le,
      (div_le_iff₀ hp).mpr (by linarith [ht.tp, sc.rad_pos (1/8)])⟩
  choose a ha using fun i => grid_covers (width_pos sc.pos) (hy i)
  refine ⟨fun i => (f i,a i),rfl,h,?_⟩
  intro i
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im,rounded,(h.window i).face,sub_self,abs_zero,zero_add]
  have hh := mul_le_mul_of_nonneg_right (ha i).2 hp.le
  rw [← abs_of_pos hp, ← abs_mul, sub_mul, abs_of_pos hp, div_mul_cancel₀ _ hp.ne'] at hh
  exact hh.trans_eq (by unfold rad width; ring)

variable {u : Index m η} {i k : Fin m} {v : T.V}

theorem OnGrid.near_im (h : OnGrid T out R t η paths z u) (i : Fin m) :
    |(z i).im - (rounded R u i).im| ≤ rad η (8*R) (3/4) / 4 :=
  (Complex.abs_im_le_norm _).trans (h.near i)

theorem OnGrid.cap (h : OnGrid T out R t η paths z u) (hv : v ∈ paths i)
    (ho : -T.dMax < level out R (T.pos v)) :
    Side R t (faces u i) (T.pos v) ∧
      ‖(faces u i).view out R (T.pos v) - rounded R u i‖ < 9*rad η (8*R) (3/4)/4 := by
  obtain ⟨hs,hv'⟩ := (h.window i).cap v hv ho
  have hn := norm_add_le ((faces u i).view out R (T.pos v) - z i) (z i - rounded R u i)
  rw [sub_add_sub_cancel] at hn
  exact ⟨hs,by linarith [h.near i]⟩

structure Admissible (out : Bool) (R t : ℝ) (u : Index m η) : Prop where
  spaced : ∀ i k, i ≠ k → faces u i = faces u k →
    rad η (8*R) (1/2) / 2 < |(rounded R u i).im - (rounded R u k).im|
  margin : ∀ i,
    (faces u i).lo out R + 12*t + rad η (8*R) (1/8) / 4 < (rounded R u i).im ∧
    (rounded R u i).im < (faces u i).hi out R - 12*t - rad η (8*R) (1/8) / 4

theorem gap (sc : Scales s L η (8*R) l) :
    rad η (8*R) (3/4) ≤ rad η (8*R) (1/2) / 64 := by
  linarith [rad_gap sc (by norm_num : (1/2 : ℝ) + 1/32 ≤ 5/8),
    rad_gap sc (by norm_num : (5/8 : ℝ) + 1/32 ≤ 3/4)]

theorem OnGrid.admissible (h : OnGrid T out R t η paths z u) (sc : Scales s L η (8*R) l) :
    Admissible out R t u := by
  constructor
  · intro i k hik hf
    have hh := h.spaced i k hik hf
    have hi := abs_le.mp (h.near_im i)
    have hk := abs_le.mp (h.near_im k)
    rcases lt_abs.mp hh with hh | hh
    · exact lt_abs.mpr (Or.inl (by linarith [gap sc, sc.rad_pos (3/4)]))
    · exact lt_abs.mpr (Or.inr (by linarith [gap sc, sc.rad_pos (3/4)]))
  · intro i
    have hi := abs_le.mp (h.near_im i)
    obtain ⟨a,b⟩ := (h.window i).margin
    constructor <;> linarith [sc.rad_mono (by norm_num : (1/8 : ℝ) ≤ 3/4)]

/-- The transverse box can test this crossing with just the path itself
painted black. No configuration or labels on the other arms are needed. -/
theorem OnGrid.crossing (h : OnGrid T out R t η paths z u) (sc : Scales s L η (8*R) l)
    (i : Fin m) {c : Bool} (hc : ∀ v ∈ paths i, ω v = c) :
    let y := center 0 η (8*R) (rounded R u i)
    HasColorCrossing ((faces u i).moved out R T) c
      (rotatedRect 0 y (η*(8*R)) (3*rad η (8*R) (3/4)))
      (rectLeftSide 0 y (η*(8*R)) (3*rad η (8*R) (3/4)))
      (rectRightSide 0 y (η*(8*R)) (3*rad η (8*R) (3/4))) ω := by
  intro y
  let x := center 0 η (8*R) (z i)
  have rel (p : ℂ) : normal 0 (p-y) = normal 0 (p-x) ∧
      (|tangent 0 (p-x)| ≤ 2*rad η (8*R) (3/4) / 2 →
        |tangent 0 (p-y)| ≤ 3*rad η (8*R) (3/4) / 2) := by
    have hd := (coord_bounds 0 (z i - rounded R u i)).2.1.trans (h.near i)
    rw [tangent_sub,abs_le] at hd
    unfold y x
    rw [normal_sub,normal_sub,tangent_sub,tangent_sub,(center_coord _ _ _ _).1,
      (center_coord _ _ _ _).1,(center_coord _ _ _ _).2,(center_coord _ _ _ _).2]
    refine ⟨rfl, ?_⟩
    intro hh
    rw [abs_le] at hh ⊢
    constructor <;> linarith
  obtain ⟨w,hw,ha,_⟩ := (h.window i).suffix
  have hw' : (paths i).IsChain T.G.Adj := by rw [List.isChain_iff_getElem]; exact h.walk i
  obtain ⟨q,hq,hqw,hqc,hqi,⟨a,ha',hL⟩,b,hb,hR⟩ :=
    ha.crossing (T := (faces u i).moved out R T) (ω := ω) (c := c)
      (fun k hk => (hw'.suffix hw).getElem k hk)
      (fun v hv => hc v (hw.subset hv)) (mul_pos sc.pos sc.M_pos).le
  exact ⟨q,hq,hqw,hqc,fun k hk hk' =>
    ⟨(congrArg abs (rel _).1).le.trans (hqi k hk hk').1, (rel _).2 (hqi k hk hk').2⟩,
    ⟨a,ha',(rel _).1.trans hL.1,(rel _).2 hL.2⟩,
    b,hb,(rel _).1.trans hR.1,(rel _).2 hR.2⟩

abbrev Keep (T : PeriodicTriangulation) (m : ℕ) :=
  (Fin m → List T.V) → (Fin m → Face) → (Fin m → ℂ) → Prop

def free (T : PeriodicTriangulation) (out : Bool) (R t η : ℝ) (word : Fin m → Bool)
    (K : Keep T m) : ArmSeparation.Event T :=
  {ω | ∃ paths f z, Free T out R t η paths f z ∧ Paint T word paths ω ∧ K paths f z}

def grid (T : PeriodicTriangulation) (out : Bool) (R t : ℝ) (word : Fin m → Bool)
    (K : Keep T m) (u : Index m η) : ArmSeparation.Event T :=
  {ω | ∃ paths z, OnGrid T out R t η paths z u ∧ Paint T word paths ω ∧ K paths (faces u) z}

theorem free_eq_union (sc : Scales s L η (8*R) l) (ht : Size T R t)
    (word : Fin m → Bool) (K : Keep T m) :
    free T out R t η word K = ⋃ u : Index m η, grid T out R t word K u := by
  ext ω
  constructor
  · rintro ⟨paths,f,z,h,hc,hK⟩
    obtain ⟨u,rfl,hu⟩ := h.round sc ht
    exact Set.mem_iUnion.mpr ⟨u,paths,z,hu,hc,hK⟩
  · intro h
    obtain ⟨u,paths,z,hu,hc,hK⟩ := Set.mem_iUnion.mp h
    exact ⟨paths,faces u,z,hu.toFree,hc,hK⟩

end PercolationRSW.ArmSweep.Flat.Grid
