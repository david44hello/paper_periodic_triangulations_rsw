-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SweepAnchor
public import PercolationRSW.SweepAssignSquare

@[expose] public section

/-!
# From disjoint proper legs to the reserved gate sites

The counting estimate applies to every admissible rerouting, including
those that have already entered some targets. The tree contains the whole
swept path, so first contact need not precede the gate junction.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep

open Reroute Assign GuardAnnuli ScreenGates SweepPass
open scoped Classical

variable {V : Type} {D : Domain V} {n j k : ℕ} {F : Family V n}
  {σ : V → Bool} {word : Fin j → Bool} {f : History n k}

theorem Family.Shield.bound (h : F.Shield) (A : Drawing D F)
    (hr : F.Run σ f) (stop : ∀ i, F.Monochrome σ i → ∃ x ∈ F.path i, x ∈ F.total f)
    {S : Fin k → Set V} (hS : ∀ i, ∀ v ∈ F.path (f i).1, v ∈ S i) :
    CrossingBound D σ word S := by
  intro legs hc hcol hd
  choose q hq using fun i => A.complete _ (hc i)
  have hm (i) : F.Monochrome σ (q i) := by
    intro v hv
    have ht := F.onPath (q i)
    rw [hq] at hv ht
    exact (hcol i v hv).trans (hcol i _ ht).symm
  have hdis : Pairwise fun a b => (F.path (q a)).Disjoint (F.path (q b)) := by
    intro a b hab
    rw [hq,hq]
    exact hd a b hab
  obtain ⟨e,he⟩ := h.contacts hr stop q hm hdis
  have sub : Set.range e ⊆ touched S legs := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨v,hv,hv'⟩ := (he i).2
    exact ⟨i,v,hq i ▸ hv',hS _ _ hv⟩
  have b := Set.ncard_le_ncard sub (Set.toFinite _)
  rw [Set.ncard_range_of_injective e.injective, Nat.card_fin] at b
  exact b

namespace Square.GateTrees

variable {T : PeriodicTriangulation} {N ε η r R s L : ℝ}
  {hn : 20*T.dMax ≤ N} {he : ε ∈ Set.Icc 0 T.dMax}
  {K : Catalogue T hn he} {ω : T.V → Bool} {run : History K.n k}
  {E : GateTrees K ω η run} {l : ℕ}
  {start : Fin j → T.V} {original : Fin j → List T.V}

variable (A : ∀ i, E.Anchor i)

theorem targets : Targets T.G (fun i => (A i).tree) (fun i => (A i).site) :=
  ⟨fun {i u} h => (E.disjoint i u h).mono (A i).sub (A u).sub,
    fun i => (A i).tip, fun i _ hv => (A i).link hv⟩

theorem routes (sc : Scales s L η (2*N) l) (sh : K.family.Shield)
    (hr : K.family.Run ω run)
    (stop : ∀ i, K.family.Monochrome ω i → ∃ x ∈ K.family.path i, x ∈ K.family.total run)
    (src : Arms (Square.domain T hn he) ω start word original) :
    ∃ index out, Extensions T.G ω start word (fun i => (A i).tree)
      (fun i => (A i).site) original index out :=
  assign_square src (targets A) (fun i v hv => (E.domain sc i v ((A i).sub hv)).1)
    (fun i => ((A i).high (mul_pos sc.pos sc.M_pos).le List.mem_cons_self).le)
    (fun i v hv => (E.color i v ((A i).sub hv)).trans
      (E.color i _ ((A i).sub (A i).tip)).symm)
    (sh.bound K.drawing hr stop (fun _ _ hv => Or.inl hv))

variable {A} {index : Fin j → Fin k} {out : Fin j → List T.V}

def followed (A : ∀ i, E.Anchor i) (index : Fin j → Fin k) (out : Fin j → List T.V)
    (a : Fin j) := out a ++ (A (index a)).rest

variable (ha : Extensions T.G ω start word (fun i => (A i).tree)
  (fun i => (A i).site) original index out)

include ha

theorem followed_walk (a : Fin j) :
    IsVertexWalk T.G (followed A index out a) ∧
    (followed A index out a).head? = some (start a) ∧
    ((A (index a)).site :: (A (index a)).rest) <:+ followed A index out a := by
  let b := index a
  have hq : (E.gate b).q.support.IsChain T.G.Adj := by
    rw [List.isChain_iff_getElem]; exact isVertexWalk_of_walk _
  have hw : (out a).IsChain T.G.Adj := by rw [List.isChain_iff_getElem]; exact ha.walk a
  obtain ⟨p,hp⟩ := List.getLast?_eq_some_iff.mp (ha.finish a)
  have head := ha.head a
  unfold followed
  rw [hp,List.append_assoc,List.singleton_append]
  rw [hp] at hw head
  refine ⟨?_,?_,⟨p,rfl⟩⟩
  · exact fun i hi => (List.isChain_split.mpr ⟨hw,hq.suffix (A b).suffix⟩).getElem i hi
  · cases p <;> exact head

theorem followed_color (a : Fin j) (v) (hv : v ∈ followed A index out a) : ω v = word a := by
  rcases List.mem_append.mp hv with h|h
  · exact ha.color a _ h
  · exact (E.color _ _ ((A (index a)).rest_mem h)).trans
      (((E.color _ _ ((A (index a)).sub (A (index a)).tip)).symm).trans (ha.colors a))

theorem followed_support (a : Fin j) (v) (hv : v ∈ followed A index out a) :
    v ∈ original a ∨ v ∈ E.node (index a) := by
  rcases List.mem_append.mp hv with h|h
  · exact (ha.support a v h).imp_right (fun hv => (A (index a)).sub hv)
  · exact .inr ((A (index a)).rest_mem h)

theorem rest_clear (sc : Scales s L η (2*N) l)
    (src : Arms (Square.domain T hn he) ω start word original)
    (a b : Fin j) : (out a).Disjoint (A (index b)).rest := by
  intro v hv h
  rcases ha.support a v hv with h'|h'
  · have hu : v ∈ region T N ε := (src.arm a).inside v h'
    exact ((A (index b)).high (mul_pos sc.pos sc.M_pos).le
      (List.mem_cons_of_mem _ h)).not_ge hu.2.le
  · by_cases eq : a = b
    · subst b
      exact (A (index a)).unoccupied h h'
    · exact Set.disjoint_left.mp (E.pairwise (ha.injective.ne eq))
        ((A (index a)).sub h') ((A (index b)).rest_mem h)

theorem followed_paths (sc : Scales s L η (2*N) l)
    (src : Arms (Square.domain T hn he) ω start word original) :
    Paths (followed A index out) := by
  constructor
  · intro a
    have hd := (E.gate (index a)).simple.support_nodup
    rw [(A (index a)).split] at hd
    exact (ha.simple a).append hd.of_append_right.tail
      (fun _ h => rest_clear ha sc src a a h)
  · intro a b h v hv hw
    rcases List.mem_append.mp hv with hv|hv <;> rcases List.mem_append.mp hw with hw|hw
    · exact ha.disjoint a b h hv hw
    · exact rest_clear ha sc src a b hv hw
    · exact rest_clear ha sc src b a hw hv
    · exact Set.disjoint_left.mp (E.pairwise (ha.injective.ne h))
        ((A (index a)).rest_mem hv) ((A (index b)).rest_mem hw)

end Square.GateTrees
end PercolationRSW.ArmSweep
