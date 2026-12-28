-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairColorPoly
public import PercolationRSW.BareGrow
public import PercolationRSW.BufferedSquare

@[expose] public section

/-!
# Proper crossings in a circular annulus

Mark both ends of every edge touching either excluded region. Between
the last inner mark and the first subsequent outer mark every full edge
lies strictly in the open annulus. In particular a chord that dips into
the central disk cannot survive the trim.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.PairColor

open ArmSweep.Envelope Annular
open scoped Classical

section Trim

variable {V : Type} {l : List V} {D : Rectangle V} {S : Set V}

private theorem first_hit (hit : ∃ v ∈ l, v ∈ S) :
    ∃ p, p <+: l ∧ p.head? = l.head? ∧ (∃ v ∈ S, p.getLast? = some v) ∧
      ∀ v ∈ p, v ∈ S → p.getLast? = some v := by
  induction l with
  | nil => simp at hit
  | cons v l ih =>
    by_cases hv : v ∈ S
    · exact ⟨[v],⟨l,rfl⟩,rfl,⟨v,hv,rfl⟩,fun x hx _ => by rw [List.mem_singleton.mp hx]; rfl⟩
    obtain ⟨x,hx,hx'⟩ := hit
    obtain ⟨p,⟨q,hq⟩,_,⟨y,hy,he⟩,hm⟩ :=
      ih ⟨x,(List.mem_cons.mp hx).resolve_left (by rintro rfl; contradiction),hx'⟩
    have eq : (v :: p).getLast? = p.getLast? := by cases p <;> simp_all
    refine ⟨v :: p,⟨q,congrArg (v :: ·) hq⟩,rfl,⟨y,hy,eq.trans he⟩,fun z hz hz' => ?_⟩
    exact eq.trans (hm z ((List.mem_cons.mp hz).resolve_left (by rintro rfl; contradiction)) hz')

theorem trim_proper (hn : l.Nodup) (hw : IsVertexWalk D.graph l)
    (hi : ∃ v ∈ D.inner, l.head? = some v) (ho : ∃ v ∈ l, v ∈ D.outer) :
    ∃ p, Proper D p ∧ ∀ v ∈ p, v ∈ l := by
  obtain ⟨q,hq,he,⟨z,hz,hz'⟩,hq'⟩ := first_hit ho
  obtain ⟨x,hx,hx'⟩ := hi
  have hit : ∃ v ∈ q.reverse, v ∈ D.inner :=
    ⟨x,List.mem_reverse.mpr (List.mem_of_mem_head? (he.trans hx')),hx⟩
  obtain ⟨p,hp,hf,⟨y,hy,hy'⟩,hp'⟩ := first_hit hit
  have sub : p.reverse <:+ q := by simpa using hp.reverse
  have walk : l.IsChain D.graph.Adj := List.isChain_iff_getElem.mpr hw
  refine ⟨p.reverse,proper_iff.mpr ⟨(hn.sublist hq.sublist).sublist sub.sublist,
    fun i h => ((walk.prefix hq).suffix sub).getElem _ h,
    ⟨y,hy,by rwa [List.head?_reverse]⟩,⟨z,hz,?_⟩,?_,?_⟩,fun _ h => hq.subset (sub.subset h)⟩
  · rwa [List.getLast?_reverse,hf,List.head?_reverse]
  · intro v hv h
    rw [List.head?_reverse]
    exact hp' v (List.mem_reverse.mp hv) h
  · intro v hv h
    rw [List.getLast?_reverse,hf,List.head?_reverse]
    exact hq' v (sub.subset hv) h

end Trim

namespace Ring

variable {T : PeriodicTriangulation} {x : ℂ} {t u : ℝ} {v : T.V} {l : List T.V}

def touches (T : PeriodicTriangulation) (A : Set ℂ) : Set T.V :=
  {v | T.pos v ∈ A ∨ ∃ w, T.G.Adj v w ∧ ∃ z ∈ closedSeg (T.pos v) (T.pos w), z ∈ A}

def raw (T : PeriodicTriangulation) (x : ℂ) (t u : ℝ) : Rectangle T.V :=
  ⟨T.G,touches T {z | ‖z-x‖ ≤ t},touches T {z | u ≤ ‖z-x‖}⟩

def openBand (x : ℂ) (t u : ℝ) : Set ℂ := {z | t < ‖z-x‖ ∧ ‖z-x‖ < u}

def graph (T : PeriodicTriangulation) (x : ℂ) (t u : ℝ) : SimpleGraph T.V where
  Adj v w := T.G.Adj v w ∧ closedSeg (T.pos v) (T.pos w) ⊆ openBand x t u
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun _ hz => h.2 (ArmSweep.Square.flip_segment hz)⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def region (T : PeriodicTriangulation) (x : ℂ) (t u : ℝ) : Rectangle T.V :=
  {raw T x t u with graph := graph T x t u}

theorem inner_bound (h : v ∈ (raw T x t u).inner) : ‖T.pos v - x‖ ≤ t + T.dMax := by
  rcases h with h | ⟨w,e,z,hz,ht⟩
  · exact le_add_of_le_of_nonneg h T.dMax_nonneg
  have ht' : ‖z - x‖ ≤ t := ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (by linarith [(edge_near e hz).1])

theorem outer_bound (h : v ∈ (raw T x t u).outer) : u - T.dMax ≤ ‖T.pos v - x‖ := by
  rcases h with h | ⟨w,e,z,hz,ht⟩
  · exact (sub_le_self _ T.dMax_nonneg).trans h
  have ht' : u ≤ ‖z - x‖ := ht
  linarith [norm_sub_le_norm_sub_add_norm_sub z (T.pos v) x,
    norm_sub_rev z (T.pos v),(edge_near e hz).1]

theorem interior (h : Proper (raw T x t u) l) : Proper (region T x t u) l := by
  obtain ⟨_,_,_,_,hf,hl⟩ := proper_iff.mp h
  refine ⟨h.simple,h.chain.imp_of_mem_imp ?_,h.start,h.finish⟩
  intro v w hv hw e
  change T.G.Adj v w at e
  refine ⟨e,fun z hz => ⟨lt_of_not_ge (fun ht => ?_),lt_of_not_ge (fun hu => ?_)⟩⟩
  · exact e.ne (Option.some.inj
      ((hf v hv (.inr ⟨w,e,z,hz,ht⟩)).symm.trans
        (hf w hw (.inr ⟨v,e.symm,z,ArmSweep.Square.flip_segment hz,ht⟩))))
  · exact e.ne (Option.some.inj
      ((hl v hv (.inr ⟨w,e,z,hz,hu⟩)).symm.trans
        (hl w hw (.inr ⟨v,e.symm,z,ArmSweep.Square.flip_segment hz,hu⟩))))

theorem vertices (gap : t + 2*T.dMax < u) (h : Proper (region T x t u) l) :
    ∀ v ∈ l, T.pos v ∈ openBand x t u := by
  have hn : 2 ≤ l.length := by
    obtain ⟨_,_,⟨a,ha,he⟩,⟨b,hb,hf⟩,_⟩ := proper_iff.mp h
    have ne : a ≠ b := by
      rintro rfl
      linarith [inner_bound (t := t) (u := u) (T := T) (x := x) ha,
        outer_bound (t := t) (u := u) (T := T) (x := x) hb]
    cases l with
    | nil => contradiction
    | cons c l =>
      cases l with
      | nil => exact (ne (Option.some.inj (he.symm.trans hf))).elim
      | cons => simp
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hv
  cases i with
  | zero => exact (h.walk 0 (by omega)).2 ⟨0,le_rfl,zero_le_one,by simp⟩
  | succ k => exact (h.walk k hi).2 ⟨1,zero_le_one,le_rfl,by simp⟩

theorem of_linked {S : Set T.V} (h : Linked T S)
    (hi : ∃ a ∈ S, ‖T.pos a - x‖ ≤ t) (ho : ∃ b ∈ S, u ≤ ‖T.pos b - x‖) :
    ∃ l, Proper (region T x t u) l ∧ ∀ v ∈ l, v ∈ S := by
  obtain ⟨a,ha,ha'⟩ := hi
  obtain ⟨b,hb,hb'⟩ := ho
  obtain ⟨w,hw⟩ := h a ha b hb
  obtain ⟨p,hp,sub⟩ := trim_proper (D := raw T x t u) w.bypass_isPath.support_nodup
    (isVertexWalk_of_walk w.bypass) ⟨a,.inl ha',by
      rw [List.head?_eq_some_head w.bypass.support_ne_nil,w.bypass.head_support]⟩
    ⟨b,w.bypass.end_mem_support,.inl hb'⟩
  exact ⟨p,interior hp,fun v hv => hw v (w.support_bypass_subset_support (sub v hv))⟩

end Ring
end PercolationRSW.PairColor
