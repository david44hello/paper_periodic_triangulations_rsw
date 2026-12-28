-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs

@[expose] public section

namespace PercolationRSW

/-- If only finitely many members of a closed cover meet a preconnected set, any two
of those members can be joined by a walk through members meeting the set, provided
distinct intersecting members are adjacent. -/
theorem walk_of_closed_cover {V : Type} {G : SimpleGraph V} {S : Set ℂ} {U : V → Set ℂ}
    (hc : IsPreconnected S) (hf : {v | (S ∩ U v).Nonempty}.Finite)
    (hcl : ∀ v, IsClosed (U v)) (hcov : ∀ x ∈ S, ∃ v, x ∈ U v)
    (hstep : ∀ u v, (U u ∩ U v).Nonempty → u = v ∨ G.Adj u v)
    {u v : V} (hu : (S ∩ U u).Nonempty) (hv : (S ∩ U v).Nonempty) :
    ∃ p : G.Walk u v, ∀ z ∈ p.support, (S ∩ U z).Nonempty := by
  let good := {w | (S ∩ U w).Nonempty}
  let reach := {w | ∃ p : G.Walk u w, ∀ z ∈ p.support, z ∈ good}
  have hsub : reach ⊆ good := by
    rintro w ⟨p, hp⟩
    exact hp w p.end_mem_support
  have hstart : u ∈ reach := by
    refine ⟨.nil, ?_⟩
    intro z hz
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact hz.symm ▸ hu
  change v ∈ reach
  by_contra hend
  -- The reachable and remaining members give two finite closed unions covering S.
  have hleft : IsClosed (⋃ w ∈ reach, U w) :=
    (hf.subset hsub).isClosed_biUnion fun w _ => hcl w
  have hright : IsClosed (⋃ w ∈ good \ reach, U w) :=
    hf.sdiff.isClosed_biUnion fun w _ => hcl w
  have hcover : S ⊆ (⋃ w ∈ reach, U w) ∪ (⋃ w ∈ good \ reach, U w) := by
    intro x hx
    obtain ⟨w, hw⟩ := hcov x hx
    by_cases hr : w ∈ reach
    · exact Or.inl (Set.mem_biUnion hr hw)
    · have hrem : w ∈ good \ reach := ⟨⟨x, hx, hw⟩, hr⟩
      exact Or.inr (Set.mem_biUnion hrem hw)
  have hrem : v ∈ good \ reach := ⟨hv, hend⟩
  obtain ⟨x, hx, hxu⟩ := hu
  obtain ⟨y, hy, hyv⟩ := hv
  obtain ⟨t, _, hl, hr⟩ := isPreconnected_closed_iff.mp hc _ _ hleft hright hcover
    ⟨x, hx, Set.mem_biUnion hstart hxu⟩ ⟨y, hy, Set.mem_biUnion hrem hyv⟩
  -- At a common point we can extend the walk to a supposedly unreachable vertex.
  obtain ⟨a, ha, hta⟩ := Set.mem_iUnion₂.mp hl
  obtain ⟨b, hb, htb⟩ := Set.mem_iUnion₂.mp hr
  apply hb.2
  rcases hstep a b ⟨t, hta, htb⟩ with rfl | hab
  · exact ha
  obtain ⟨p, hp⟩ := ha
  refine ⟨p.concat hab, ?_⟩
  intro z hz
  rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  rcases hz with hz | rfl
  · exact hp z hz
  · exact hb.1

end PercolationRSW
