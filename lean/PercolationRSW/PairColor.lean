-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SweepEnvelope

@[expose] public section

/-!
# The nearest pair of opposite crossings

The two paths may wind around the annulus. Their union cuts off the gap
between two neighboring landing windows. We count sites accessible from
that gap, including edge midpoints, and minimize over pairs having the two
assigned colors. Any competing crossing entering the open gap side gives
a strictly better pair by a single excursion. The opposite color keeps
that excursion off the other path even after resampling unseen sites.

The input `Cuts` is geometric. It concerns one uncolored pair at a time.
No law of an exploration or choice of a preferred pair is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.PairColor

open ArmSweep.Envelope ArmSweep.Envelope.Subdivision
open scoped Classical

variable {V W : Type}

/-- Apply the single-path surgery inside the graph with a second path blocked. -/
theorem surgery_avoiding {D : Rectangle W} {p q t : List W} {S : W → Prop} {x : W}
    (hp : Proper D p) (hq : Proper D q) (hpt : p.Disjoint t) (hqt : q.Disjoint t)
    (hx : x ∈ q) (hx' : x ∉ p) (hs : S x)
    (step : ∀ ⦃u v⦄, D.graph.Adj u v → v ∉ p → v ∉ t → S u → S v) :
    ∃ r, Proper D r ∧ x ∈ r ∧ ∀ y ∈ r, y ∈ p ∨ (y ∈ q ∧ S y) := by
  let G : SimpleGraph W := {
    Adj := fun a b => D.graph.Adj a b ∧ a ∉ t ∧ b ∉ t
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let A : Rectangle W := ⟨G,D.inner,D.outer⟩
  have lift {l : List W} (h : Proper D l) (hd : l.Disjoint t) : Proper A l :=
    ⟨h.simple,h.chain.imp_of_mem_imp (fun _ _ hu hv e => ⟨e,hd hu,hd hv⟩),h.start,h.finish⟩
  obtain ⟨r,hr,hm,hsub⟩ := surgery (S := S) (lift hp hpt) (lift hq hqt) hx hx' hs
    (fun _ _ e hv => step e.1 hv e.2.2)
  exact ⟨r,⟨hr.simple,hr.chain.imp (fun _ _ h => h.1),hr.start,hr.finish⟩,hm,hsub⟩

/-- Monochromatic proper crossing in a specified window graph. -/
structure Mono (D : Rectangle V) (ω : V → Bool) (c : Bool) (p : List V) : Prop where
  proper : Proper D p
  color : ∀ v ∈ p, ω v = c

variable {D : Bool → Rectangle V} {R : Rectangle V} {B : Banks (board R)}
  {p q : Bool → List V} {i : Bool} {ω σ : V → Bool} {w : Bool → Bool}

/-- Blocking both subdivided paths also blocks their open edges. -/
def wall (p : Bool → List V) : Set (Site V) := {x | ∃ i, x ∈ expand (p i)}

theorem mem_wall {x : Site V} (i : Bool) :
    x ∈ wall p ↔ x ∈ expand (p i) ∨ x ∈ expand (p (!i)) := by
  cases i <;> simp [wall, Bool.exists_bool, or_comm]

/-- The true bank is in the gap. The false bank is in the other component.
Separate graphs for the two paths permit distinct entry and exit windows. -/
structure Cuts (D : Bool → Rectangle V) {R : Rectangle V} (B : Banks (board R)) : Prop where
  edges : ∀ i, (board (D i)).graph ≤ B.graph
  cut : ∀ p : Bool → List V, (∀ i, Proper (D i) (p i)) →
    (p false).Disjoint (p true) → B.Minimal (wall p)

def Pair (D : Bool → Rectangle V) (ω : V → Bool) (w : Bool → Bool)
    (p : Bool → List V) : Prop := ∀ i, Mono (D i) ω (w i) (p i)

theorem Pair.apart (hp : Pair D ω w p) (hw : Function.Injective w) (i : Bool) :
    (p i).Disjoint (p (!i)) := by
  intro v hv ht
  have h := hw (((hp i).color v hv).symm.trans ((hp (!i)).color v ht))
  cases i <;> contradiction

theorem Pair.minimal (hp : Pair D ω w p) (H : Cuts D B) (hw : Function.Injective w) :
    B.Minimal (wall p) :=
  H.cut p (fun i => (hp i).proper) (hp.apart hw false)

variable [Fintype V]

def gap {R : Rectangle V} (B : Banks (board R)) (p : Bool → List V) : Finset (Site V) :=
  Finset.univ.filter (B.OpenSide true (wall p))

def seen {R : Rectangle V} (B : Banks (board R)) (p : Bool → List V) : Finset V :=
  vertices (Finset.univ.filter fun x => x ∈ wall p ∨ B.OpenSide true (wall p) x)

@[simp] theorem mem_gap {x : Site V} : x ∈ gap B p ↔ B.OpenSide true (wall p) x := by
  simp [gap]

@[simp] theorem mem_seen {v : V} :
    v ∈ seen B p ↔ (∃ i, v ∈ p i) ∨ B.OpenSide true (wall p) (.inl v) := by
  simp [seen,wall]

theorem visible {v : V} (hv : v ∈ p i) : v ∈ seen B p :=
  mem_seen.mpr (.inl ⟨i,hv⟩)

/-- Endpoints of an unseen competitor need not agree with the current pair.
A single site of the competitor in the open gap suffices. -/
theorem improve (H : Cuts D B) (hw : Function.Injective w) (hp : Pair D ω w p)
    (he : ∀ v ∈ seen B p, σ v = ω v) {l : List V} (hl : Mono (D i) σ (w i) l)
    {x : Site V} (hx : x ∈ expand l) (hg : x ∈ gap B p) :
    ∃ q, Pair D ω w q ∧ (gap B q).card < (gap B p).card := by
  have hd : l.Disjoint (p (!i)) := by
    intro v hv ht
    have hc := hw ((hl.color v hv).symm.trans ((he v (visible ht)).trans
      ((hp (!i)).color v ht)))
    cases i <;> contradiction
  have hx' := mem_gap.mp hg
  obtain ⟨r,hr,hxr,hsub⟩ := surgery_avoiding
    (S := B.OpenSide true (wall p)) (proper_expand.mpr (hp i).proper)
    (proper_expand.mpr hl.proper) (disjoint_expand (hp.apart hw i)) (disjoint_expand hd)
    hx (fun hm => hx'.2 ⟨i,hm⟩) hx'
    (fun _ _ e h₁ h₂ h => h.step (H.edges i e) (fun hm =>
      (mem_wall i |>.mp hm).elim h₁ h₂))
  let q : Bool → List V := fun k => if k = i then erase r else p k
  have eq : expand (q i) = r := by simp [q,expand_erase hr]
  have hq : Pair D ω w q := by
    intro k
    by_cases hk : k = i
    · subst k
      simp only [q,ite_true]
      refine ⟨proper_erase hr,fun v hv => ?_⟩
      rcases hsub _ (mem_erase.mp hv) with h | ⟨h,hg'⟩
      · exact (hp i).color v (vertex_mem.mp h)
      · exact (he v (mem_seen.mpr (.inr hg'))).symm.trans (hl.color v (vertex_mem.mp h))
    · simpa only [q,ite_eq_right hk] using hp k
  have old := hp.minimal H hw
  have avoid : ∀ y, B.OpenSide false (wall p) y → y ∉ wall q := by
    rintro y hy ⟨k,hk⟩
    by_cases h : k = i
    · subst k
      rw [eq] at hk
      exact (hsub y hk).elim (fun h' => hy.2 ⟨i,h'⟩)
        (fun h' => old.separates y h'.2 hy)
    · exact hy.2 ⟨k,by simpa [q,h] using hk⟩
  refine ⟨q,hq,Finset.card_lt_card ⟨fun y hy => mem_gap.mpr
    (old.nested (hq.minimal H hw).separates avoid (mem_gap.mp hy)),fun h => ?_⟩⟩
  exact (mem_gap.mp (h hg)).2 ⟨i,by rwa [eq]⟩

/-- Only the minimum score matters. Different minimizers expose the same vertices. -/
structure Nearest (D : Bool → Rectangle V) {R : Rectangle V} (B : Banks (board R))
    (ω : V → Bool) (w : Bool → Bool) (p : Bool → List V) : Prop where
  pair : Pair D ω w p
  best : ∀ q, Pair D ω w q → (gap B p).card ≤ (gap B q).card

theorem nearest (hp : Pair D ω w p) (B : Banks (board R)) :
    ∃ q, Nearest D B ω w q := by
  let P := fun n => ∃ q, Pair D ω w q ∧ (gap B q).card = n
  have h : ∃ n, P n := ⟨_,p,hp,rfl⟩
  obtain ⟨q,hq,eq⟩ := Nat.find_spec h
  exact ⟨q,hq,fun r hr => eq.le.trans (Nat.find_min' h ⟨r,hr,rfl⟩)⟩

namespace Nearest

theorem avoids (hp : Nearest D B ω w p) (H : Cuts D B) (hw : Function.Injective w)
    (he : ∀ v ∈ seen B p, σ v = ω v) (hq : Pair D σ w q) :
    ∀ x, B.OpenSide true (wall p) x → x ∉ wall q := by
  rintro x hx ⟨i,hi⟩
  obtain ⟨r,hr,lt⟩ := improve H hw hp.pair he (hq i) hi (mem_gap.mpr hx)
  exact lt.not_ge (hp.best r hr)

theorem stable (hp : Nearest D B ω w p) (H : Cuts D B) (hw : Function.Injective w)
    (he : ∀ v ∈ seen B p, σ v = ω v) : Nearest D B σ w p := by
  refine ⟨fun i => ⟨(hp.pair i).proper,fun v hv =>
    (he v (visible hv)).trans ((hp.pair i).color v hv)⟩, fun q hq =>
    Finset.card_le_card fun x hx => mem_gap.mpr ?_⟩
  exact (mem_gap.mp hx).transfer (hp.avoids H hw he hq)

theorem seen_subset (hp : Nearest D B ω w p) (H : Cuts D B) (hw : Function.Injective w)
    (hq : Pair D ω w q) : seen B p ⊆ seen B q := by
  have ha := hp.avoids H hw (fun _ _ => rfl) hq
  intro v hv
  apply mem_seen.mpr
  by_cases h : ∃ i, v ∈ q i
  · exact .inl h
  have off : Sum.inl v ∉ wall q := by simpa [wall] using h
  right
  rcases mem_seen.mp hv with ⟨i,hi⟩|hg
  · exact (hp.pair.minimal H hw).uncovered ha ⟨i,vertex_mem.mpr hi⟩ off
  exact hg.transfer ha

end Nearest
end PercolationRSW.PairColor
