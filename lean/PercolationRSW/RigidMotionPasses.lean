-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.RigidMotionOrder
public import PercolationRSW.BareLandings

@[expose] public section

/-!
# Moving localized passes back to the original triangulation

The source is a buffered ordered event. The target keeps the connected
sets, angular windows and approach distances. The two passes keep their
original supports, scale function, probabilities and numerical parameters.
-/

namespace PercolationRSW.PeriodicTriangulation

open Annular Annular.Turn RadialArm

noncomputable section

variable (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ)
  {j : ℕ} (word : Fin j → Bool) (A : Fin j → AngleArc) (ε a b : ℝ)

theorem reframe_band :
    band (T.reframe θ x) 0 a b = band T x a b := by
  rw [band, reframe_annulusVertsFinset, unframe_zero]
  rfl

theorem reframe_crossingSet (ω : T.V → Bool) (H : Set ℂ) (c : Bool) (S : Set T.V) :
    CrossingSet (T.reframe θ x) ω H 0 c a b S ↔
      CrossingSet T ω (frame θ x ⁻¹' H) x c a b S := by
  constructor <;> intro h <;> refine ⟨h.linked,h.color,?_,?_,?_⟩
  all_goals
    first
    | simpa only [reframe_embedding, Set.mem_preimage] using! h.inside
    | simpa only [sub_zero, reframe_embedding, norm_frame] using! h.near
    | simpa only [sub_zero, reframe_embedding, norm_frame] using! h.far

theorem unframe_rayFoot (ψ t : ℝ) :
    unframe θ x (rayFoot ψ 0 t) = rayFoot (θ + ψ) x t := by
  rw [unframe, rayFoot, rayFoot, zero_add, ← mul_assoc, ← Complex.exp_add,
    Complex.ofReal_add, add_mul]

theorem reframe_close (S : Set T.V) (ψ t : ℝ) :
    Close (T.reframe θ x) S ψ 0 ε t ↔ Close T S (θ + ψ) x ε t := by
  simp only [Close, reframe_embedding, norm_frame_sub, unframe_rayFoot]
  rfl

/-- Transfer all fields of the central landing, with the same sets of vertices. -/
theorem reframe_bare (H K : Set ℂ) (V W : Ends j)
    (hH : frame θ x ⁻¹' H = K)
    (hV : ∀ i, frame θ x ⁻¹' V.area i = W.area i)
    (hψ : ∀ i, θ + V.axis i = W.axis i) :
    bare (T.reframe θ x) H 0 word V ε a b = bare T K x word W ε a b := by
  have hs (v : T.V) : v ∈ band (T.reframe θ x) 0 (6*a) b ↔ v ∈ band T x (6*a) b :=
    Finset.ext_iff.mp (T.reframe_band θ x (6*a) b) v
  have hn (v : T.V) : ‖(T.reframe θ x).pos v - 0‖ = ‖T.pos v - x‖ := by
    rw [sub_zero, reframe_norm_pos]
  have hv (i) (v : T.V) : (T.reframe θ x).pos v ∈ V.area i ↔ T.pos v ∈ W.area i := by
    rw [reframe_pos_eq_frame, ← hV, Set.mem_preimage]
  have hp (i) (S : Set T.V) (t : ℝ) :
      Close (T.reframe θ x) S (V.axis i) 0 ε t ↔ Close T S (W.axis i) x ε t := by
    rw [← hψ]
    exact T.reframe_close θ x ε S (V.axis i) t
  subst K
  ext ω
  have hc (i) (S : Set T.V) := T.reframe_crossingSet θ x (6*a) b ω H (word i) S
  constructor
  · rintro ⟨L,g⟩
    refine ⟨L,fun i => (hc i _).mp (g.cross i),g.apart,
      fun i v h => (hs v).mp (g.support i v h),?_,?_,?_,
      fun i => (hp i _ _).mp (g.near i),fun i => (hp i _ _).mp (g.far i)⟩
    · intro i v h
      rw [← hn]
      exact g.bounds i v h
    · intro i v h hd
      exact (hv i v).mp (g.first i v h ((hn v).trans_le hd))
    · intro i v h hd
      exact (hv i v).mp (g.last i v h (hd.trans_eq (hn v).symm))
  · rintro ⟨L,g⟩
    refine ⟨L,fun i => (hc i _).mpr (g.cross i),g.apart,
      fun i v h => (hs v).mpr (g.support i v h),?_,?_,?_,
      fun i => (hp i _ _).mpr (g.near i),fun i => (hp i _ _).mpr (g.far i)⟩
    · intro i v h
      exact ⟨(g.bounds i v h).1.trans_eq (hn v).symm, (hn v).trans_le (g.bounds i v h).2⟩
    · intro i v h hd
      exact (hv i v).mpr (g.first i v h ((hn v).symm.trans_le hd))
    · intro i v h hd
      exact (hv i v).mpr (g.last i v h (hd.trans_eq (hn v)))

theorem reframe_bare_bulk :
    bare (T.reframe 0 x) Set.univ 0 word (bulkEnds 0 A) ε a b =
      bare T Set.univ x word (bulkEnds x A) ε a b := by
  apply reframe_bare
  · exact Set.preimage_univ
  · intro i
    ext z
    simp [bulkEnds, sector, frame]
  · intro i
    exact zero_add _

theorem reframe_bare_halfPlane (hx : (Complex.exp (-(θ * Complex.I)) * x).im = 0) :
    bare (T.reframe θ x) (rotHalfPlane 0) 0 word (halfEnds 0 0 A) ε a b =
      bare T (rotHalfPlane θ) x word (halfEnds θ x A) ε a b := by
  have h : frame θ x ⁻¹' rotHalfPlane 0 = rotHalfPlane θ := by
    simpa only [add_zero] using frame_preimage_rotHalfPlane θ x 0 (by rwa [add_zero])
  apply reframe_bare
  · exact h
  · intro i
    simp only [halfEnds, halfSector, Set.preimage_inter, h]
    congr 1
    ext z
    simp [frame]
  · intro i
    simp [halfEnds]

/-! ## The same two passes in both coordinate systems -/

/-- Every field of a pass depends only on the vertex type and the product measure.
In particular the localization function `ρ` does not change. -/
theorem reframe_pass {p : unitInterval} {ι : Type*} {cost : ArmSeparation.Costs}
    {side : ArmSeparation.Side} {ρ : T.V → ℝ} {r : ℝ} {d : ℕ} {E F : Event T} :
    Nonempty (ArmSeparation.Pass (T.reframe θ x) p ι cost side ρ r d E F) ↔
      Nonempty (ArmSeparation.Pass T p ι cost side ρ r d E F) := by
  constructor <;> rintro ⟨g⟩ <;>
    exact ⟨⟨g.good,g.free,g.landing,g.fixed,g.S,g.U,g.location,g.good_dep,g.free_dep,
      g.fail,g.separate,g.cover,g.rebox,g.extend,g.seed,g.target⟩⟩

variable (params : Parameters) (r R : ℝ)

theorem reframe_passes (E F : Event T) :
    Passes (T.reframe θ x) params r R E F ↔ Passes T params r R E F := by
  constructor
  · intro h k d hw
    obtain ⟨ρ,S,B,he,outward,inward⟩ := h k d hw
    exact ⟨ρ,S,B,he,(T.reframe_pass θ x).mp outward,(T.reframe_pass θ x).mp inward⟩
  · intro h k d hw
    obtain ⟨ρ,S,B,he,outward,inward⟩ := h k d hw
    exact ⟨ρ,S,B,he,(T.reframe_pass θ x).mpr outward,(T.reframe_pass θ x).mpr inward⟩

/-- The bulk clause of `BareData` can be constructed at the origin by translation.
All angular windows remain unchanged. -/
theorem reframe_passes_bulk :
    Passes (T.reframe 0 x) params r R
      (block (T := T.reframe 0 x) 0 (armEvent (T.reframe 0 x) word 0) r R)
      (bare (T.reframe 0 x) Set.univ 0 word (bulkEnds 0 A) ε r (R/6)) ↔
    Passes T params r R (block x (armEvent T word x) r R)
      (bare T Set.univ x word (bulkEnds x A) ε r (R/6)) := by
  rw [reframe_block_zero_armEvent, reframe_bare_bulk]
  exact T.reframe_passes 0 x params r R _ _

/-- The half-plane clause of `BareData` can be constructed at angle zero
and the origin with exactly the same parameters and the same arcs. -/
theorem reframe_passes_halfPlane (hx : (Complex.exp (-(θ * Complex.I)) * x).im = 0) :
    Passes (T.reframe θ x) params r R
      (block (T := T.reframe θ x) 0 (halfPlaneArmEvent (T.reframe θ x) 0 word 0) r R)
      (bare (T.reframe θ x) (rotHalfPlane 0) 0 word (halfEnds 0 0 A) ε r (R/6)) ↔
    Passes T params r R (block x (halfPlaneArmEvent T θ word x) r R)
      (bare T (rotHalfPlane θ) x word (halfEnds θ x A) ε r (R/6)) := by
  rw [T.reframe_block_halfPlaneArmEvent θ x word r R hx,
    T.reframe_bare_halfPlane θ x word A ε r (R/6) hx]
  exact T.reframe_passes θ x params r R _ _

end

end PercolationRSW.PeriodicTriangulation
