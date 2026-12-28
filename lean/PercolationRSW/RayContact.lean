-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.BridgeTubes

@[expose] public section

/-!
# Contact of a radial path with a terminal circuit

Consider the last vertex below the prescribed radius. Its successor is at
most one edge farther out. In a narrow outward strip this puts the vertex
inside the circuit about the prescribed foot. A suffix has to leave it.
-/

namespace PercolationRSW.RadialArm

noncomputable section

variable {T : PeriodicTriangulation} {x : ℂ} {θ t δ : ℝ} {l : List T.V}
  {S : Set T.V}

def rayFoot (θ : ℝ) (x : ℂ) (t : ℝ) := x + Complex.exp (θ * Complex.I) * (t : ℂ)

/-- A terminal set blocks all exits from the small disk about the center. -/
def Guard (T : PeriodicTriangulation) (S : Set T.V) (θ : ℝ) (x : ℂ) (δ t : ℝ) : Prop :=
  ∀ (w : List T.V) (hn : 2 ≤ w.length), IsVertexWalk T.G w →
    ‖T.pos w[0] - rayFoot θ x t‖ < 4*δ*t →
    8*δ*t ≤ ‖T.pos w[w.length-1] - rayFoot θ x t‖ → ∃ v ∈ w, v ∈ S

theorem guard_of_circuit {c : Bool} {ω : T.V → Bool}
    (h : ω ∈ AnnulusCircuitEvent T c (rayFoot θ x t) (4*δ*t) (8*δ*t)) :
    ∃ k : List T.V, 2 ≤ k.length ∧ IsVertexWalk T.G k ∧
      (∀ v ∈ k, ω v = c ∧ 4*δ*t ≤ ‖T.pos v - rayFoot θ x t‖ ∧
        ‖T.pos v - rayFoot θ x t‖ < 8*δ*t) ∧ Guard T {v | v ∈ k} θ x δ t :=
  Annular.circuit_contacts h

theorem Guard.mono {V : Set T.V} (h : Guard T S θ x δ t) (he : S ⊆ V) :
    Guard T V θ x δ t := by
  intro w hn hw ha hb
  obtain ⟨v, hv, hS⟩ := h w hn hw ha hb
  exact ⟨v, hv, he hS⟩

theorem norm_rayFoot (θ : ℝ) (x : ℂ) (ht : 0 ≤ t) : ‖rayFoot θ x t - x‖ = t := by
  rw [rayFoot, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]

private theorem near_foot {z : ℂ} (hd : 0 < δ*t)
    (hr : ‖z - x‖ < t) (hl : t ≤ ‖z - x‖ + δ*t)
    (he : 0 < (coord θ (z - x)).re) (hw : |(coord θ (z - x)).im| ≤ δ*t) :
    ‖z - rayFoot θ x t‖ < 4*δ*t := by
  have hhi := (Complex.re_le_norm (coord θ (z-x))).trans_eq (norm_coord θ _)
  have hlo := Complex.norm_le_abs_re_add_abs_im (coord θ (z-x))
  rw [norm_coord, abs_of_pos he] at hlo
  have heq : coord θ (z - rayFoot θ x t) = coord θ (z-x) - t := by
    unfold coord rayFoot
    rw [← sub_sub, mul_sub, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [← norm_coord θ, heq]
  apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
  rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
    abs_of_neg (by linarith : (coord θ (z-x)).re - t < 0)]
  linarith

theorem Guard.local_contact (h : Guard T S θ x δ t)
    (hd : T.dMax ≤ δ*t) (hs : δ ≤ 1/128) (ht : 0 < t)
    (hl : 2 ≤ l.length) (hw : IsVertexWalk T.G l)
    (htube : ∀ v ∈ l, t - T.dMax ≤ ‖T.pos v-x‖ → ‖T.pos v-x‖ < t →
      0 < (coord θ (T.pos v - x)).re ∧ |(coord θ (T.pos v - x)).im| ≤ δ*t)
    (hstart : ‖T.pos l[0] - x‖ < t) (hend : 5*t/4 ≤ ‖T.pos l[l.length-1] - x‖) :
    ∃ v ∈ l, v ∈ S := by
  classical
  let A := Finset.univ.filter fun i : Fin l.length => ‖T.pos l[i.val] - x‖ < t
  have hA : A.Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change ‖T.pos l[0] - x‖ < t
      linarith⟩⟩
  let i := A.max' hA
  have hi : ‖T.pos l[i.val] - x‖ < t := (Finset.mem_filter.mp (Finset.max'_mem _ hA)).2
  have hn : i.val + 1 < l.length := by
    by_contra! hle
    simp only [show i.val = l.length - 1 by omega] at hi
    linarith
  have hnext : t ≤ ‖T.pos l[i.val+1] - x‖ := by
    by_contra! hh
    have le : i.val + 1 ≤ i.val := Finset.le_max' A ⟨i.val + 1, hn⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
    omega
  have hl' : 2 ≤ (l.drop i.val).length := by rw [List.length_drop]; omega
  have hw' : IsVertexWalk T.G (l.drop i.val) := by
    intro k hk
    rw [List.length_drop] at hk
    rw [List.getElem_drop, List.getElem_drop]
    exact hw _ (by omega)
  have hnear : ‖T.pos (l.drop i.val)[0] - rayFoot θ x t‖ < 4*δ*t := by
    simp only [List.getElem_drop, Nat.add_zero]
    obtain ⟨he, hwid⟩ := htube _ (List.getElem_mem (l := l) i.isLt)
      (by linarith [(Annular.near_bound (Or.inr (hw _ hn)) x).2]) hi
    exact near_foot (T.dMax_pos.trans_le hd) hi
      (by linarith [(Annular.near_bound (Or.inr (hw _ hn)) x).2]) he hwid
  have hfar : 8*δ*t ≤ ‖T.pos (l.drop i.val)[(l.drop i.val).length-1] - rayFoot θ x t‖ := by
    have hi' : i.val + ((l.drop i.val).length - 1) = l.length - 1 := by
      rw [List.length_drop]; omega
    simp only [List.getElem_drop, hi']
    have H := dist_triangle (T.pos l[l.length-1]) (rayFoot θ x t) x
    simp only [dist_eq_norm, norm_rayFoot θ x ht.le] at H
    linarith [mul_le_mul_of_nonneg_right hs ht.le]
  obtain ⟨v, hv, hm⟩ := h _ hl' hw' hnear hfar
  exact ⟨v, List.mem_of_mem_drop hv, hm⟩

end

theorem Guard.ray_contact {T : PeriodicTriangulation} {S : Set T.V} {θ t δ : ℝ}
    {x : ℂ} {l : List T.V} (h : Guard T S θ x δ t)
    (hd : T.dMax ≤ δ*t) (hs : δ ≤ 1/128) (ht : 0 < t)
    (hl : 2 ≤ l.length) (hw : IsVertexWalk T.G l)
    (htube : ∀ v ∈ l, 0 < (coord θ (T.pos v - x)).re ∧ |(coord θ (T.pos v - x)).im| ≤ δ*t)
    (hstart : ‖T.pos l[0] - x‖ < 3*t/4) (hend : 5*t/4 ≤ ‖T.pos l[l.length-1] - x‖) :
    ∃ v ∈ l, v ∈ S :=
  h.local_contact hd hs ht hl hw (fun v hv _ _ => htube v hv) (by linarith) hend

end PercolationRSW.RadialArm
