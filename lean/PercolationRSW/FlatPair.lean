-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatKeep
public import PercolationRSW.FlatGrid

@[expose] public section

/-!
# The two square boundaries on one family of disjoint paths

First serve the outer ends, then reverse the resulting paths. Each
reserved outer crossing is an initial segment far from the inner trial.
That precise segment, including its actual intersection with the side,
survives on the final paths.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat

open GuardAnnuli ScreenGates Assign

variable {T : PeriodicTriangulation} {half : Bool} {a b t h η δ : ℝ}
  {ω : T.V → Bool} {p : unitInterval} {m : ℕ} {word : Fin m → Bool}
  {src u v : Fin m → List T.V} {f g : Fin m → Face} {z y : Fin m → ℂ}

def rev (src : Fin m → List T.V) := fun i => (src i).reverse

theorem rev_paths (h : Paths u) : Paths (rev (T := T) u) :=
  ⟨fun i => List.nodup_reverse.mpr (h.simple i),fun i k hik _ hv hw =>
    h.disjoint i k hik (List.mem_reverse.mp hv) (List.mem_reverse.mp hw)⟩

theorem rev_walk {l : List T.V} (hw : IsVertexWalk T.G l) : IsVertexWalk T.G l.reverse := by
  have hc : l.IsChain T.G.Adj := by rw [List.isChain_iff_getElem]; exact hw
  have h : l.reverse.IsChain T.G.Adj := List.isChain_reverse.mpr (hc.imp fun _ _ h => h.symm)
  exact fun i hi => h.getElem i hi

structure Span (T : PeriodicTriangulation) (half : Bool) (a b : ℝ)
    (ω : T.V → Bool) {m : ℕ} (word : Fin m → Bool) (u : Fin m → List T.V) : Prop
    extends Paths u where
  walk : ∀ i, IsVertexWalk T.G (u i)
  color : Grid.Paint T word u ω
  domain : ∀ i, ∀ x ∈ u i, InDomain half (T.pos x)
  start : ∀ i, ∃ x ∈ (u i).head?, box (T.pos x) ≤ 3*a/4
  reach : ∀ i, ∃ x ∈ u i, b ≤ box (T.pos x)

/-- No angular ordering is inferred from the input paths. -/
structure Pair (T : PeriodicTriangulation) (half : Bool) (a b h η : ℝ)
    (ω : T.V → Bool) {m : ℕ} (word : Fin m → Bool) (u : Fin m → List T.V)
    (f g : Fin m → Face) (z y : Fin m → ℂ) : Prop where
  simple : ∀ i, (u i).Nodup
  color : Grid.Paint T word u ω
  domain : ∀ i, ∀ x ∈ u i, InDomain half (T.pos x)
  inside : Grid.Free T false a (thickness h a) η (rev (T := T) u) f z
  outside : Grid.Free T true b (thickness h b) η u g y

def paired (T : PeriodicTriangulation) (half : Bool) (a b h η : ℝ)
    {m : ℕ} (word : Fin m → Bool) : ArmSeparation.Event T :=
  {ω | ∃ u f g z y, Pair T half a b h η ω word u f g z y}

private theorem depth_le (g : Face) (z : ℂ) : g.depth z ≤ box z := by
  rw [g.box]
  exact (le_abs_self _).trans (le_max_left _ _)

theorem FreeEnd.high {l : List T.V} {g : Face} {y : ℂ}
    (w : FreeEnd T true b t η g y l) {x : T.V}
    (hx : ‖g.view true b (T.pos x) - y‖ < rad η (8*b) (3/4))
    (hr : rad η (8*b) (3/4) ≤ b/4) : 3*b/4 < box (T.pos x) := by
  have he := (Complex.abs_re_le_norm _).trans_lt hx
  rw [Complex.sub_re,g.view_eq,w.face] at he
  simp only [sign,↓reduceIte,abs_lt] at he
  linarith [depth_le g (T.pos x)]

theorem FreeEnd.far_head {l : List T.V} {g : Face} {y : ℂ}
    (w : FreeEnd T true b t η g y l)
    (hr : rad η (8*b) (3/4) ≤ b/4) (ha : 0 < a) (hab : 4*a ≤ b) :
    ∃ v ∈ l.reverse.head?, Far T false a v := by
  obtain ⟨q,⟨r,eq⟩,_,ball,hl,_⟩ := w.suffix
  rw [← eq,List.reverse_append]
  have hn : q.reverse ≠ [] := by simp; exact List.ne_nil_of_length_pos (by omega)
  refine ⟨q.reverse.head hn,?_,?_⟩
  · simp [List.head?_append,List.head?_eq_some_head hn]
  · have h := w.high (ball _ (List.mem_reverse.mp (List.head_mem hn))) hr
    simp only [Far,level,sign,Bool.false_eq_true,↓reduceIte]
    linarith

theorem FreeEnd.keep {g : Face} {y : ℂ} (i : Fin m)
    (w : FreeEnd T true b t η g y (u i))
    (hr : rad η (8*b) (3/4) ≤ b/4) (hab : 4*a ≤ b) (he : 0 < η)
    (sz : Size T a (thickness h a))
    (hs : Served T false a (thickness h a) η ω word (rev (T := T) u) v f z)
    (hp : Preserves T false a (rev (T := T) u) v) :
    FreeEnd T true b t η g y (v i).reverse := by
  have ha := sz.rp
  have hb : 0 < b := by linarith
  have hd := sz.mesh
  have ht := sz.small
  have small (x) (hx : x ∈ (v i).reverse) :
      x ∈ u i ∨ box (T.pos x) ≤ a + 6 * thickness h a := by
    rcases hs.support i x (List.mem_reverse.mp hx) with h'|⟨h',_⟩
    · exact Or.inl (List.mem_reverse.mp h')
    · exact .inr ((h'.depth sz.tp) ▸ h'.2.1)
  refine ⟨w.face,w.margin,?_,?_,?_⟩
  · obtain ⟨q,hq,hc,ball,edge⟩ := w.suffix
    have sub : q.reverse <+: (u i).reverse := by
      obtain ⟨l,hl⟩ := hq
      exact ⟨l.reverse,by rw [← hl,List.reverse_append]⟩
    have keep := hp i q.reverse sub (fun x hx => by
      have h' := w.high (ball x (List.mem_reverse.mp hx)) hr
      simp only [Far,level,sign,Bool.false_eq_true,↓reduceIte]
      linarith)
    obtain ⟨s,hs⟩ := keep
    exact ⟨q,⟨s.reverse,by rw [← hs,List.reverse_append,List.reverse_reverse]⟩,hc,ball,edge⟩
  · intro x hx high
    apply w.cap x _ high
    exact (small x hx).resolve_right fun h' => by
      simp only [level,sign,↓reduceIte] at high
      linarith
  · intro x hx
    rcases small x hx with hx'|hx'
    · exact w.bound x hx'
    · simp only [level,sign,↓reduceIte]
      linarith [mul_pos he hb,T.dMax_pos]

theorem test_pair (inner : Test T p false a h η δ) (outer : Test T p true b h η δ)
    (hab : 4*a ≤ b) (he : 0 < η) (hr : rad η (8*b) (3/4) ≤ b/4)
    (hi : ω ∈ inner.event) (ho : ω ∈ outer.event) (span : Span T half a b ω word src) :
    ω ∈ paired T half a b h η word := by
  have ha := inner.input.size.rp
  obtain ⟨u,g,y,hs,_⟩ := outer.serve ho span.toPaths span.walk span.color
    (fun i => by
      obtain ⟨x,hx,hb⟩ := span.start i
      exact ⟨x,hx,by simp only [Far,level,sign,↓reduceIte]; linarith⟩)
    (fun i => by
      obtain ⟨x,hx,hb⟩ := span.reach i
      exact ⟨x,hx,by simp only [level,sign,↓reduceIte]; linarith⟩)
  have dom := hs.domain outer.input.size span.domain
  have col : Grid.Paint T word (rev (T := T) u) ω :=
    fun i x hx => hs.color i x (List.mem_reverse.mp hx)
  obtain ⟨v,f,z,hv,hp⟩ := inner.serve hi (rev_paths (T := T) hs.toPaths)
    (fun i => rev_walk (hs.walk i)) col (fun i => (hs.window i).far_head hr ha hab)
    (fun i => by
      obtain ⟨x,hx,hb⟩ := span.start i
      rw [← hs.head i] at hx
      exact ⟨x,List.mem_reverse.mpr (List.mem_of_mem_head? hx),
        by simp only [level,sign,Bool.false_eq_true,↓reduceIte]; linarith⟩)
  have dom' := hv.domain (half := half) inner.input.size (fun i x hx => dom i x (List.mem_reverse.mp hx))
  refine ⟨rev (T := T) v,f,g,z,y,fun i => List.nodup_reverse.mpr (hv.simple i),
    fun i x hx => hv.color i x (List.mem_reverse.mp hx),
    fun i x hx => dom' i x (List.mem_reverse.mp hx),?_,?_⟩
  · rw [show rev (T := T) (rev (T := T) v) = v by funext i; exact List.reverse_reverse _]
    exact (Grid.of_served hv).1
  · exact ⟨fun i => rev_walk (hv.walk i),(rev_paths (T := T) hv.toPaths).disjoint,
      fun i => (hs.window i).keep i hr hab he inner.input.size hv hp,hs.spaced⟩

end PercolationRSW.ArmSweep.Flat
