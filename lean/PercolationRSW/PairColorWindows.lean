-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairColorBand

@[expose] public section

/-!
# Narrow terminal sectors for the color switch

The two geometric circles are two mesh lengths beyond the desired
end radii. Crossings of the resulting finite graphs give bare witnesses
including the two approach estimates. No angle sorting of a trimmed
endpoint is used.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.PairColor.Ring

open Annular Annular.Turn ArmSweep.Envelope
open RadialArm (rayFoot)
open scoped Classical

variable {T : PeriodicTriangulation} {x : ℂ} {H : Set ℂ} {φ r R ε α : ℝ} {j : ℕ} {U : Ends j}
  {I : Fin j → AngleArc} {word : Fin j → Bool} {ω : T.V → Bool}

def low (T : PeriodicTriangulation) (r : ℝ) := 6*r - 2*T.dMax

def high (T : PeriodicTriangulation) (R : ℝ) := R + 2*T.dMax

abbrev Sites (T : PeriodicTriangulation) (x : ℂ) (r R : ℝ) :=
  ↥(band T x (6*r) R)

def inclusion (T : PeriodicTriangulation) (x : ℂ) (r R : ℝ) :
    Sites T x r R ↪ T.V := ⟨Subtype.val,Subtype.val_injective⟩

def mask (T : PeriodicTriangulation) (x : ℂ) (φ : ℝ) (H : Set ℂ) (U : Ends j) (ε r R : ℝ) (i : Fin j)
    (v : T.V) : Prop :=
  T.pos v ∈ openBand x (low T r) (high T R) ∧ T.pos v ∈ H ∧
    (‖T.pos v - x‖ ≤ 9*r ∨ 2*R/3 ≤ ‖T.pos v - x‖ →
      T.pos v ∈ (apertures φ H x U ε).area i)

def annulus (T : PeriodicTriangulation) (x : ℂ) (r R : ℝ) : Rectangle (Sites T x r R) :=
  Belt.restrict (region T x (low T r) (high T R)) (band T x (6*r) R : Set T.V)

def windows (T : PeriodicTriangulation) (x : ℂ) (φ : ℝ) (H : Set ℂ) (U : Ends j) (ε r R : ℝ) (i : Fin j) :
    Rectangle (Sites T x r R) :=
  within (annulus T x r R) (Finset.univ.filter fun v => mask T x φ H U ε r R i v.val)

def fixed (T : PeriodicTriangulation) (x : ℂ) (φ : ℝ) (H : Set ℂ) (U : Ends j) (ε r R : ℝ)
    (word : Fin j → Bool) : Set (T.V → Bool) :=
  event (inclusion T x r R) (windows T x φ H U ε r R) word

/-- An equivalent description on the original lattice vertex type. -/
theorem fixed_iff :
    ω ∈ fixed T x φ H U ε r R word ↔
      ∃ L : Fin j → List T.V,
        (∀ i, Proper (region T x (low T r) (high T R)) (L i)) ∧
        (∀ i, ∀ v ∈ L i, v ∈ band T x (6*r) R ∧ mask T x φ H U ε r R i v ∧ ω v = word i) ∧
        Pairwise fun i k => (L i).Disjoint (L k) := by
  constructor
  · rintro ⟨p,hp⟩
    have h (i) := mono_within.mp (hp.mono i)
    refine ⟨fun i => (p i).map Subtype.val,fun i =>
      Belt.proper_map.mpr (h i).1.proper,?_,?_⟩
    · intro i v hv
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
      exact ⟨y.property,(Finset.mem_filter.mp ((h i).2 y hy)).2,(h i).1.color y hy⟩
    · intro i k ne v hv hv'
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
      obtain ⟨z,hz,eq⟩ := List.mem_map.mp hv'
      exact hp.disjoint ne hy (Subtype.ext eq ▸ hz)
  · rintro ⟨L,hp,hm,hd⟩
    let p : Fin j → List (Sites T x r R) :=
      fun i => (L i).attachWith (· ∈ band T x (6*r) R) (fun v hv => (hm i v hv).1)
    have eq (i) : (p i).map Subtype.val = L i := by simp [p]
    have sub (i) (v : Sites T x r R) (hv : v ∈ p i) : v.val ∈ L i := by
      rw [← eq]
      exact List.mem_map_of_mem hv
    refine ⟨p,⟨fun i => mono_within.mpr ⟨⟨?_,fun v hv => (hm i _ (sub i v hv)).2.2⟩,
      fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hm i _ (sub i v hv)).2.1⟩⟩,
      fun i k ne v hv hv' => hd ne (sub i v hv) (sub k v hv')⟩⟩
    apply Belt.proper_map.mp
    erw [eq i]
    exact hp i

theorem to_bare (g : Chart φ H x α I U) (he : 0 < ε) (hw : 2*ε ≤ α)
    (hr : 0 < r) (hR : 6*r ≤ R) (hm : T.dMax ≤ r/128) (hm' : T.dMax ≤ ε*r) :
    fixed T x φ H U ε r R word ⊆ bare T H x word U ε r R := by
  intro ω h
  obtain ⟨L,hp,hv,hd⟩ := fixed_iff.mp h
  obtain ⟨_,_,sub⟩ := g.shrink he hw
  have left (i) : ∃ v ∈ L i, ‖T.pos v - x‖ < 6*r ∧
      ‖T.pos v - rayFoot (U.axis i) x (6*r)‖ < 4*ε*(6*r) := by
    obtain ⟨v,hv',hi⟩ := (hp i).start.1
    have h₁ := inner_bound (T := T) (x := x) (t := low T r) (u := high T R) hi
    have mem := List.mem_of_mem_head? hv'
    have h₂ : low T r < ‖T.pos v - x‖ := (hv i v mem).2.1.1.1
    unfold low at h₁ h₂
    have ht : ‖T.pos v-x‖ < 6*r := by linarith [T.dMax_pos]
    refine ⟨v,mem,ht,near_ray (by positivity) he
      ((hv i v mem).2.1.2.2 (.inl (by linarith))) ?_⟩
    rw [abs_le]
    constructor <;> linarith [T.dMax_pos]
  have right (i) : ∃ v ∈ L i, R ≤ ‖T.pos v - x‖ ∧
      ‖T.pos v - rayFoot (U.axis i) x R‖ < 4*ε*R := by
    obtain ⟨v,hv',hi⟩ := (hp i).finish.1
    have h₁ := outer_bound (T := T) (x := x) (t := low T r) (u := high T R) hi
    have mem := List.mem_reverse.mp (List.mem_of_mem_head? hv')
    have h₂ : ‖T.pos v - x‖ < high T R := (hv i v mem).2.1.1.2
    unfold high at h₁ h₂
    have ht : R ≤ ‖T.pos v-x‖ := by linarith [T.dMax_pos]
    refine ⟨v,mem,ht,near_ray (by linarith) he
      ((hv i v mem).2.1.2.2 (.inr (by linarith))) ?_⟩
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left hR he.le,T.dMax_pos]
  refine ⟨fun i => {v | v ∈ L i},?_,fun i k ne => Set.disjoint_left.mpr
    fun _ hi hk => hd ne hi hk,fun i v h => (hv i v h).1,?_,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨y,hy,hy',_⟩ := left i
    obtain ⟨z,hz,hz',_⟩ := right i
    exact ⟨Linked.list (fun k hk => ((hp i).walk k hk).1),
      fun v h => (hv i v h).2.2,fun v h => (hv i v h).2.1.2.1,⟨y,hy,hy'⟩,⟨z,hz,hz'⟩⟩
  · intro i v h
    obtain ⟨hl,hu⟩ := (hv i v h).2.1.1
    unfold low at hl
    unfold high at hu
    constructor <;> linarith
  · exact fun i v h hh => sub i ((hv i v h).2.1.2.2 (.inl hh))
  · exact fun i v h hh => sub i ((hv i v h).2.1.2.2 (.inr hh))
  · exact fun i => (left i).imp (fun _ h => ⟨h.1,h.2.2⟩)
  · exact fun i => (right i).imp (fun _ h => ⟨h.1,h.2.2⟩)

end PercolationRSW.PairColor.Ring
