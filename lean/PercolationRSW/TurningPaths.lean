-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.TurningLanes
public import PercolationRSW.ArmCorridors

@[expose] public section

/-!
# Guarded end pieces with a uniform RSW cost

An arm drawn through the turning corridor meets the circuit about
each endpoint. It also meets any preexisting guard on the same axis
with a larger radius parameter. Store the connected union of the three
paths so that splicing can use any of those contacts.
-/

namespace PercolationRSW.Annular.Turn

open MeasureTheory RadialArm RadialArm.ArcTubes PeriodicTriangulation
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {j : ℕ} {φ a b s R r t η δ ε : ℝ} {x z : ℂ}
  {H : Set ℂ} {I J : Fin j → AngleArc} {U V W : Ends j} {i : Fin j}
  {ω : T.V → Bool} {word : Fin j → Bool} {c : Bool}

def lane (T : PeriodicTriangulation) (φ : ℝ) (H : Set ℂ) (x : ℂ)
    (I J : Fin j → AngleArc) (a : ℝ) (i : Fin j) :=
  (T.annulusVertsFinset x (3*a/4) (17*a/2)).filter fun v => T.pos v ∈ zone φ H x I J a i

theorem info {v : T.V} (hv : v ∈ lane T φ H x I J a i) :
    3*a/4 ≤ ‖T.pos v-x‖ ∧ ‖T.pos v-x‖ < 17*a/2 ∧ T.pos v ∈ zone φ H x I J a i := by
  obtain ⟨hs,h⟩ := Finset.mem_filter.mp hv
  exact ⟨(Finset.mem_filter.mp hs).2.1,(Finset.mem_filter.mp hs).2.2,h⟩

def Hits (T : PeriodicTriangulation) (S : Set T.V) (θ : ℝ) (x : ℂ) (δ t : ℝ) : Prop :=
  ∀ ε : ℝ, δ ≤ ε → ε ≤ 1/128 → ∀ V : Set T.V, Guard T V θ x ε t → ∃ v ∈ S, v ∈ V

structure LaneSection (T : PeriodicTriangulation) (ω : T.V → Bool) (H : Set ℂ) (x : ℂ)
    (c : Bool) (θ ψ δ a : ℝ) (F : Finset T.V) (S : Set T.V) : Prop where
  cross : CrossingSet T ω H x c a (6*a) S
  inside : ∀ v ∈ S, v ∈ F
  first : Guard T S θ x δ a
  last : Guard T S ψ x δ (6*a)
  fromInside : Hits T S θ x δ a
  fromOutside : Hits T S ψ x δ (6*a)

def piece (T : PeriodicTriangulation) (H : Set ℂ) (x : ℂ) (c : Bool)
    (θ ψ δ a : ℝ) (F : Finset T.V) : Event T :=
  {ω | ∃ S, LaneSection T ω H x c θ ψ δ a F S}

variable {θ ψ : ℝ} {F : Finset T.V}

theorem piece_mono : Preserves c (piece T H x c θ ψ δ a F) := by
  rintro ω σ he ⟨S,h⟩
  exact ⟨S,{h with cross := {h.cross with color := fun z hz => he z (h.cross.color z hz)} }⟩

theorem piece_dep : DependsOnFinset (piece T H x c θ ψ δ a F) F := by
  intro ω σ he
  constructor
  · rintro ⟨S,h⟩
    have hc := fun z hz => (he z (h.inside z hz)).symm.trans (h.cross.color z hz)
    exact ⟨S,{h with cross := {h.cross with color := hc} }⟩
  · rintro ⟨S,h⟩
    have hc := fun z hz => (he z (h.inside z hz)).trans (h.cross.color z hz)
    exact ⟨S,{h with cross := {h.cross with color := hc} }⟩

def gate (T : PeriodicTriangulation) (x : ℂ) (c : Bool) (θ δ a : ℝ) :=
  AnnulusCircuitEvent T c (rayFoot θ x a) (4*δ*a) (8*δ*a)

private theorem ring_walk (h : ω ∈ gate T x c θ δ a) :
    ∃ K : Set T.V, Linked T K ∧ Guard T K θ x δ a ∧
      ∀ z ∈ K, ω z = c ∧ (∃ v, T.G.Adj z v) ∧ ‖T.pos z-rayFoot θ x a‖ ≤ 8*δ*a := by
  obtain ⟨l,hn,hw,hc,hg⟩ := guard_of_circuit h
  refine ⟨_,Linked.list hw,hg,fun z hz => ⟨(hc _ hz).1,?_,(hc _ hz).2.2.le⟩⟩
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem (show z ∈ l from hz)
  by_cases h : k+1 < l.length
  · exact ⟨_,hw k h⟩
  exact ⟨l[k-1]'(by omega), by
    simpa only [show k-1+1=k by omega] using (hw (k-1) (by omega)).symm⟩

theorem disk_band (ht : 0 < t) (hd : δ ≤ 1/128)
    (hz : ‖z-rayFoot θ x t‖ ≤ 8*δ*t) :
    15*t/16 ≤ ‖z-x‖ ∧ ‖z-x‖ ≤ 17*t/16 := by
  have he := abs_norm_sub_norm_le (z-x) (rayFoot θ x t-x)
  rw [sub_sub_sub_cancel_right,norm_rayFoot _ _ ht.le, abs_le] at he
  constructor <;> linarith [he.1,he.2,mul_le_mul_of_nonneg_right hd ht.le]

variable (g : Pair φ H x η I J U V)
include g in
theorem piece_of_events (ha : 0 < a) (hd : 0 < δ) (hs : δ ≤ 1/128) (hw : δ ≤ η/128)
    (hm : T.dMax ≤ δ*a) :
    (event T (road φ x I J δ a i) c x (7*a/8) (8*a) ∩ gate T x c (U.axis i) δ a) ∩
        gate T x c (V.axis i) δ (6*a) ⊆
      piece T H x c (U.axis i) (V.axis i) δ a (lane T φ H x I J a i) := by
  rintro ω ⟨⟨hpath,hu⟩,hv⟩
  obtain ⟨A,hA,hgu,hca⟩ := ring_walk hu
  obtain ⟨B,hB,hgv,hcb⟩ := ring_walk hv
  obtain ⟨l,n,hl,hstart,hend⟩ := witness hpath
  let L := {v | v ∈ l}
  have hwalk := hl.choose_spec.2.1
  have hc := hl.choose_spec.2.2.1
  have hmesh : T.dMax ≤ a/128 := by linarith [mul_le_mul_of_nonneg_right hs ha.le]
  have hη : 0 < η := by linarith
  have hit₁ : Hits T L (U.axis i) x δ a := by
    intro ε he he' S h
    have hh := mul_le_mul_of_nonneg_right he ha.le
    refine h.local_contact (hm.trans hh) he' ha n hwalk ?_ (by linarith) (by linarith)
    intro v hz _ hv
    have t : T.pos v ∈ tube (φ + mid (window (I i) (J i) (3*a/2) ‖T.pos v-x‖))
        x (3*a/2) (δ*(3*a/2)/16) := (hc v hz).2
    rw [window_inner _ _ (by positivity) (by linarith), ← g.first.axis] at t
    exact ⟨(show 0 < 3*a/2/4 by positivity).trans_le t.1,by linarith [t.2,mul_pos hd ha]⟩
  have hit₂ : Hits T L (V.axis i) x δ (6*a) := by
    intro ε he he' S h
    have hh := mul_le_mul_of_nonneg_right he ha.le
    refine h.local_contact (by linarith [mul_pos hd ha]) he' (by positivity) n hwalk ?_
      (by linarith) (by linarith)
    intro v hz hv _
    have t : T.pos v ∈ tube (φ + mid (window (I i) (J i) (3*a/2) ‖T.pos v-x‖))
        x (3*a/2) (δ*(3*a/2)/16) := (hc v hz).2
    rw [window_outer _ _ (by positivity) (by linarith), ← g.last.axis] at t
    exact ⟨(show 0 < 3*a/2/4 by positivity).trans_le t.1,by linarith [t.2,mul_pos hd ha]⟩
  let S := L ∪ A ∪ B
  have sub : L ⊆ S := fun _ h => Or.inl (Or.inl h)
  have link : Linked T S := by
    obtain ⟨v,hv,hv'⟩ := hit₂ δ le_rfl hs B hgv
    exact ((Linked.list hwalk).union hA (hit₁ δ le_rfl hs A hgu)).union hB
      ⟨v,Or.inl hv,hv'⟩
  have good (v) (h : v ∈ S) : ω v = c ∧ v ∈ lane T φ H x I J a i := by
    have mem (hadj : ∃ w, T.G.Adj v w) (hlo : 3*a/4 ≤ ‖T.pos v-x‖)
        (hhi : ‖T.pos v-x‖ < 17*a/2) (ht : T.pos v ∈ zone φ H x I J a i) :
        v ∈ lane T φ H x I J a i := by
      obtain ⟨w,he⟩ := hadj
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨T.mem_ballVertsFinset_of_adj _ _ he hhi.le,hlo,hhi⟩,ht⟩
    rcases h with (h|h)|h
    · have hc' := hc v h
      obtain ⟨h₁,h₂⟩ := mem_collar (ArmLanding.mem_annulus_of_arm
        (isArmInWithDefects_empty_iff.mpr hl) (by linarith) h)
      exact ⟨hc'.1,mem (IsArmIn.vertex_bound hl (by linarith) h).1 (by linarith) (by linarith)
        (road_sub g ha hd (by linarith) hc'.2)⟩
    · obtain ⟨hcol,hadj,ht⟩ := hca v h
      obtain ⟨h₁,h₂⟩ := disk_band ha hs ht
      exact ⟨hcol,mem hadj (by linarith) (by linarith)
        ((first_zone g ha (by linarith)).mpr (g.first.disk ha hη hs hw ht))⟩
    · obtain ⟨hcol,hadj,ht⟩ := hcb v h
      obtain ⟨h₁,h₂⟩ := disk_band (by positivity) hs ht
      exact ⟨hcol,mem hadj (by linarith) (by linarith)
        ((last_zone g ha (by linarith)).mpr (g.last.disk (by positivity) hη hs hw ht))⟩
  refine ⟨S, ⟨link,fun v h => (good v h).1,fun v h => (info (good v h).2).2.2.1,
    ⟨l[0],sub (List.getElem_mem _),by linarith⟩,
    ⟨l[l.length-1],sub (List.getElem_mem _),by linarith⟩⟩,
    fun v h => (good v h).2, hgu.mono (fun _ h => Or.inl (Or.inr h)),
    hgv.mono (fun _ h => Or.inr h), ?_, ?_⟩
  · intro ε he he' W hW
    obtain ⟨v,hv,hw⟩ := hit₁ ε he he' W hW
    exact ⟨v,sub hv,hw⟩
  · intro ε he he' W hW
    obtain ⟨v,hv,hw⟩ := hit₂ ε he he' W hW
    exact ⟨v,sub hv,hw⟩

end

end PercolationRSW.Annular.Turn
