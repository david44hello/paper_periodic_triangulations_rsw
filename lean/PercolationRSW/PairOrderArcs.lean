-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairOrderRays
public import PercolationRSW.PairOrderCenters

@[expose] public section

/-!
# Separated angular windows for the finite grid

Take the angular extrema over each closed disk in normalized coordinates.
A common positive margin works for every realizable grid pair, independently
of the lattice, the two radii, the word and the configuration.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.PairOrder

open Set GuardAnnuli
open Grid.Both (Valid)

variable {T : PeriodicTriangulation} {m n k : ℕ} {a b h η s L R : ℝ} {out : Bool}
  {u v : Grid.Index m η} {i : Fin m} {x : ℂ} {σ : Equiv.Perm (Fin m)}
  {paths : Fin m → List T.V} {z : Fin m → ℂ} {ω : T.V → Bool} {word : Fin m → Bool}

theorem disk_eq (out : Bool) (R : ℝ) (u : Grid.Index m η) (i : Fin m) :
    disk out R u i = Metric.closedBall (gridPoint out R u i) (3*rad η (8*R) (3/4)) := by
  ext x
  rw [disk,Set.mem_ofPred_eq,← gridPoint_view out R u i,Face.view,Face.view,
    Annular.norm_frame_sub_frame,Metric.mem_closedBall,dist_eq_norm]

theorem scale_disk (hr : 0 < R) :
    (R : ℂ) * x ∈ disk out R u i ↔ x ∈ disk out 1 u i := by
  rw [disk_eq,disk_eq,Metric.mem_closedBall,Metric.mem_closedBall,dist_eq_norm,dist_eq_norm,
    gridPoint_eq out R,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,
    rad_scale,mul_one,show 3*(R * rad η 8 (3/4)) = R*(3*rad η 8 (3/4)) by ring]
  exact mul_le_mul_iff_right₀ hr

theorem disk_upper (hr : Valid T R h η s L n) (hu : Grid.Admissible out R (thickness h R) u)
    (hi : 0 < (gridPoint out 1 u i).im) (hx : x ∈ disk out 1 u i) : 0 < x.im := by
  have hs := normalized_thickness hr
  have hc := (gridPoint_axes hr hu i).2
  rw [abs_of_pos hi] at hc
  have hm : rad η 8 (3/4) ≤ rad η 8 (1/16) := by
    have he := hr.sc.rad_mono (by norm_num : (1/16 : ℝ) ≤ 3/4)
    rw [rad_scale,rad_scale] at he
    exact le_of_mul_le_mul_left he hr.size.rp
  rw [disk_eq,Metric.mem_closedBall,dist_eq_norm,mul_one] at hx
  have he := (Complex.abs_im_le_norm _).trans hx
  rw [Complex.sub_im,abs_le] at he
  linarith [hs.1,hs.2.2]

/-- Geometry on the unit square, in the order given by the outer bins. -/
structure UpperDisks (out : Bool) (u : Grid.Index m η) (σ : Equiv.Perm (Fin m)) : Prop where
  upper : ∀ i, ∀ x ∈ disk out 1 u i, 0 < x.im
  ordered : Ordered (disk out 1 u) σ

theorem upperDisks (hr : Valid T R h η s L n)
    (hg : Grid.OnGrid T out R (thickness h R) η paths z u)
    (hh : ∀ i, ∀ w ∈ paths i, 0 < (T.pos w).im)
    (ho : Ordered (disk out R u) σ) : UpperDisks out u σ := by
  refine ⟨fun i _ hx => disk_upper hr (hg.admissible hr.sc) (gridPoint_upper hr hg hh i) hx,?_⟩
  intro i j hij x hx y hy
  have e := ho hij _ ((scale_disk hr.size.rp).mpr hx) _ ((scale_disk hr.size.rp).mpr hy)
  simpa only [posAngle,Complex.arg_ofReal_mul hr.size.rp] using e

theorem joined_disks (ha : Valid T a h η s L n) (hb : Valid T b h η s L k) (hab : a < b)
    (e : Grid.Both.Joined T true a b h word u v ω) :
    UpperDisks false u (gridSort v) ∧ UpperDisks true v (gridSort v) := by
  have hh := fun i w hw => e.pair.domain i w hw rfl
  obtain ⟨p,q⟩ := ordered_disks ha hb hab e.inside e.outer.onGrid hh
  exact ⟨upperDisks ha e.inside (fun i w hw => hh i w (List.mem_reverse.mp hw)) p,
    upperDisks hb e.outer.onGrid hh q⟩

private theorem uniform_pos {ι : Type} [Finite ι] (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ d i := by
  classical
  let _ := Fintype.ofFinite ι
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1,zero_lt_one,fun i => (h.false i).elim⟩
  | inr h =>
    obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image d Finset.univ_nonempty
    exact ⟨d i,hd i,fun j => hi j (Finset.mem_univ _)⟩

/-- Every ray through the disk is contained with clearance δ. -/
def Enclosed (δ : ℝ) (out : Bool) (u : Grid.Index m η) (σ : Equiv.Perm (Fin m))
    (I : Fin m → AngleArc) : Prop :=
  IsSeparatedHalfPlaneArcs δ I ∧ ∀ R : ℝ, 0 < R → ∀ i, ∀ x ∈ disk out R u (σ i),
    (I i).lo + δ ≤ posAngle x ∧ posAngle x ≤ (I i).hi - δ

theorem Enclosed.mono {δ ε : ℝ} {I : Fin m → AngleArc}
    (H : Enclosed δ out u σ I) (hp : 0 < ε) (hle : ε ≤ δ) : Enclosed ε out u σ I := by
  obtain ⟨⟨_,h₁,h₂⟩,h₃⟩ := H
  refine ⟨⟨hp,fun i => ?_,fun i j hij => ?_⟩,fun R hr i x hx => ?_⟩
  · exact ⟨hle.trans (h₁ i).1,(h₁ i).2.1.trans (sub_le_sub_left hle _),hle.trans (h₁ i).2.2⟩
  · exact (add_le_add_right hle _).trans (h₂ i j hij)
  · constructor <;> linarith [h₃ R hr i x hx]

private theorem angle_inside (hx : 0 < x.im) : 0 < posAngle x ∧ posAngle x < Real.pi := by
  have h₀ := Complex.arg_nonneg_iff.mpr hx.le
  rw [posAngle,ite_eq_left h₀]
  exact ⟨h₀.lt_of_ne fun e => hx.ne' (Complex.arg_eq_zero_iff.mp e.symm).2,
    x.arg_le_pi.lt_of_ne fun e => hx.ne' (Complex.arg_eq_pi_iff.mp e).2⟩

theorem UpperDisks.arcs (H : UpperDisks out u σ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ I, Enclosed δ out u σ I := by
  let D (i : Fin m) := disk out 1 u (σ i)
  have comp (i) : IsCompact (D i) := by
    unfold D
    rw [disk_eq]
    exact isCompact_closedBall _ _
  have ne (i) : (D i).Nonempty := by
    unfold D
    rw [disk_eq]
    exact ⟨_,Metric.mem_closedBall_self (by unfold rad; positivity)⟩
  have hc (i) : ContinuousOn posAngle (D i) := by
    apply (Complex.continuousOn_arg.mono
      (show D i ⊆ Complex.slitPlane from fun x hx => Or.inr (H.upper _ x hx).ne')).congr
    exact fun x hx => ite_eq_left (Complex.arg_nonneg_iff.mpr (H.upper _ x hx).le)
  choose p hp hmin using fun i => (comp i).exists_isMinOn (ne i) (hc i)
  choose q hq hmax using fun i => (comp i).exists_isMaxOn (ne i) (hc i)
  have lower (i) := (angle_inside (H.upper _ (p i) (hp i))).1
  have upper (i) := (angle_inside (H.upper _ (q i) (hq i))).2
  have le (i) : posAngle (p i) ≤ posAngle (q i) := hmin i (hq i)
  obtain ⟨d,hd,hd'⟩ := uniform_pos (fun i => min (posAngle (p i)) (Real.pi - posAngle (q i)))
    (fun i => lt_min (lower i) (sub_pos.mpr (upper i)))
  obtain ⟨e,he,he'⟩ := uniform_pos
    (fun ij : {ij : Fin m × Fin m // ij.1 < ij.2} =>
      posAngle (p ij.val.2) - posAngle (q ij.val.1))
    (fun ij => sub_pos.mpr (H.ordered ij.property _ (hq _) _ (hp _)))
  let δ := min d e / 4
  have hδ : 0 < δ := by unfold δ; positivity
  have hdδ : 4*δ ≤ d := by unfold δ; linarith [min_le_left d e]
  have heδ : 4*δ ≤ e := by unfold δ; linarith [min_le_right d e]
  have l (i) : δ ≤ posAngle (p i) - δ := by linarith [(le_min_iff.mp (hd' i)).1]
  have r (i) : posAngle (q i) + δ ≤ Real.pi - δ := by linarith [(le_min_iff.mp (hd' i)).2]
  let I : Fin m → AngleArc := fun i =>
    ⟨posAngle (p i) - δ,posAngle (q i) + δ,hδ.le.trans (l i),
      by linarith [r i,Real.pi_pos],by linarith [le i]⟩
  refine ⟨δ,hδ,I,⟨hδ,fun i => ⟨l i,r i,?_⟩,?_⟩,?_⟩
  · simp only [I]
    linarith [le i]
  · intro i j hij
    have heij : e ≤ posAngle (p j) - posAngle (q i) := he' ⟨(i,j),by change i.val < j.val; omega⟩
    simp only [I]
    linarith
  · intro R hr i x hx
    let y := (R : ℂ)⁻¹*x
    have eq : (R : ℂ)*y = x := mul_inv_cancel_left₀ (by exact_mod_cast hr.ne') _
    have hy : y ∈ D i := (scale_disk hr).mp (by rwa [eq])
    have e : posAngle x = posAngle y := by rw [← eq,posAngle,posAngle,Complex.arg_ofReal_mul hr]
    rw [e]
    simp only [I,sub_add_cancel,add_sub_cancel_right]
    exact ⟨hmin i hy,hmax i hy⟩

/-- A single margin for every pair of ordered grid disks of this size.
Only the number of arms and the grid precision are fixed here. -/
theorem uniform_arcs (m : ℕ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (out : Bool) (u : Grid.Index m η) (σ : Equiv.Perm (Fin m)),
      UpperDisks out u σ → ∃ I, Enclosed δ out u σ I := by
  classical
  let S := {w : Bool × Grid.Index m η × Equiv.Perm (Fin m) // UpperDisks w.1 w.2.1 w.2.2}
  choose d hd I hI using fun w : S => w.property.arcs hη
  obtain ⟨δ,hδ,h⟩ := uniform_pos d hd
  refine ⟨δ,hδ,?_⟩
  intro out u σ hu
  let w : S := ⟨(out,u,σ),hu⟩
  exact ⟨I w,(hI w).mono hδ (h w)⟩

/-- Both sets of arcs for a joined half-plane witness, with the same
margin at both ends and the same permutation of the path labels. -/
theorem joined_arcs (m : ℕ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {T : PeriodicTriangulation} {a b h s L : ℝ} {n k : ℕ}
        {word : Fin m → Bool} {ω : T.V → Bool} {u v : Grid.Index m η},
        Valid T a h η s L n → Valid T b h η s L k → a < b →
        Grid.Both.Joined T true a b h word u v ω →
        ∃ I J, Enclosed δ false u (gridSort v) I ∧ Enclosed δ true v (gridSort v) J := by
  obtain ⟨δ,hδ,H⟩ := uniform_arcs m hη
  refine ⟨δ,hδ,?_⟩
  intro T a b h s L n k word ω u v ha hb hab e
  obtain ⟨p,q⟩ := joined_disks ha hb hab e
  obtain ⟨I,hI⟩ := H _ _ _ p
  obtain ⟨J,hJ⟩ := H _ _ _ q
  exact ⟨I,J,hI,hJ⟩

end PercolationRSW.ArmSweep.Flat.PairOrder
