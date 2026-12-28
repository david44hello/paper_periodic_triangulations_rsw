-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SquareGeometry
public import PercolationRSW.SweepPassLanding

@[expose] public section

/-!
# Trimming before and after assignment

Only the path up to its first visit to the outer vertex set is retained.
This applies to any simple monochromatic walk starting below the inner
buffer, even when it leaves and returns to the square several times.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Square

open GuardAnnuli Reroute SweepPass

variable {T : PeriodicTriangulation} {N ε r R : ℝ} {j : ℕ}
  {hn : 20*T.dMax ≤ N} {he : ε ∈ Set.Icc 0 T.dMax}
  {ω : T.V → Bool} {c : Bool} {a : T.V} {l : List T.V}
  {starts : Set (Fin j → T.V)} {word : Fin j → Bool}

private lemma first_visit {V : Type} {p : List V} {S : Set V} (h : ∃ v ∈ p, v ∈ S) :
    ∃ u x, u ++ [x] <+: p ∧ x ∈ S ∧ ∀ z ∈ u, z ∉ S := by
  induction p with
  | nil => simp at h
  | cons v p ih =>
    by_cases hv : v ∈ S
    · exact ⟨[],v,⟨p,rfl⟩,hv,by simp⟩
    obtain ⟨x,hx,hx'⟩ := h
    obtain ⟨u,z,⟨b,hb⟩,hz,hu⟩ :=
      ih ⟨x,(List.mem_cons.mp hx).resolve_left (fun e => hv (e ▸ hx')),hx'⟩
    exact ⟨v :: u,z,⟨b,congrArg (v :: ·) hb⟩,hz,by simpa [hv] using hu⟩

theorem trim (hn : 20*T.dMax ≤ N) (he : ε ∈ Set.Icc 0 T.dMax)
    (ha : box (T.pos a) ≤ N + T.dMax) (hh : l.head? = some a)
    (hs : l.Nodup) (hw : IsVertexWalk T.G l)
    (hd : ∀ v ∈ l, 0 < (T.pos v).im) (hc : ∀ v ∈ l, ω v = c)
    (far : ∃ v ∈ l, hi T N ε ≤ box (T.pos v)) :
    ∃ q, q <+: l ∧ Arm (domain T hn he) ω a c q := by
  let S := exitSites T N ε ∪ {v | hi T N ε ≤ box (T.pos v)}
  obtain ⟨v,hv,hv'⟩ := far
  obtain ⟨u,x,hp,hx,hu⟩ := first_visit (S := S) ⟨v,hv,Or.inr hv'⟩
  have hstart : (u ++ [x]).head? = some a := by
    obtain ⟨b,hb⟩ := hp
    rw [← hb] at hh
    cases u <;> exact hh
  have chain : l.IsChain T.G.Adj := by rw [List.isChain_iff_getElem]; exact hw
  have walk := chain.prefix hp
  have below (z) (hz : z ∈ u) : z ∈ region T N ε :=
    ⟨hd z (hp.subset (List.mem_append_left _ hz)),
      lt_of_not_ge fun h => hu z hz (.inr h)⟩
  have ho : x ∈ exitSites T N ε := by
    rcases hx with hx|hx
    · exact hx
    change hi T N ε ≤ box (T.pos x) at hx
    cases u using List.reverseRecOn with
    | nil =>
      have hxa : x = a := Option.some.inj hstart
      subst x
      unfold hi at hx
      linarith [he.2,T.dMax_pos]
    | append_singleton p y =>
      have hy : y ∈ p ++ [y] := List.mem_concat_self
      apply False.elim
      apply hu y hy
      left
      rw [List.append_assoc, List.singleton_append, List.isChain_append_cons_cons] at walk
      have e := walk.2.1
      refine ⟨⟨below y hy,?_⟩,x,e,hd x (hp.subset List.mem_concat_self),hx⟩
      unfold lo
      unfold hi at hx
      linarith [box_le (T.pos x) (T.pos y),T.edge_dist_le_dMax e.symm,T.dMax_pos,he.2]
  refine ⟨_,hp,⟨⟨hs.sublist hp.sublist, fun i h => walk.getElem _ h, ?_,hstart,?_,
    ⟨x,ho,by simp⟩,?_⟩,fun z hz => hc z (hp.subset hz)⟩⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact below z hz
    · exact (List.mem_singleton.mp hz).symm ▸ ho.1.1
  · intro h
    have hb := (domain_belt.mp h).1.2.1
    linarith [he.1,T.dMax_pos]
  · intro z hz hz'
    rcases List.mem_append.mp hz with hz|hz
    · exact (hu z hz (.inl hz')).elim
    · simp [List.mem_singleton.mp hz]

theorem trim_bundle (hn : 20*T.dMax ≤ N) (he : ε ∈ Set.Icc 0 T.dMax)
    (hr : r ≤ N) (hR : 4*N ≤ R) {B : Bundle T starts r}
    (reach : B.Reaches R) (paint : B.Paint word ω) :
    ∃ q : Fin j → List T.V, (∀ i, q i <+: B.path i) ∧
      Arms (domain T hn he) ω B.start word q := by
  have cut (i : Fin j) : ∃ w, w <+: B.path i ∧
      Arm (domain T hn he) ω (B.start i) (word i) w := by
    obtain ⟨v,hv,hfar⟩ := reach i
    exact trim hn he (by linarith [B.close i]) (B.head i) (B.simple i) (B.walk i)
      (fun z hz => (B.domain i z hz).1) (paint i)
      ⟨v,hv,by unfold hi; linarith [he.1,T.dMax_pos]⟩
  choose q hpre hq using cut
  exact ⟨q,hpre,hq,fun i k hik _ hv hw =>
    B.disjoint i k hik ((hpre i).subset hv) ((hpre k).subset hw)⟩

end PercolationRSW.ArmSweep.Square
