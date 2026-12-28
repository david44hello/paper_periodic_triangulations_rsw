-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import PercolationRSW.ColouringChain

@[expose] public section

/-!
# From connected black regions to site walks

The fixed black faces can be black even when every site is white.
A connected region reaching farther than the common diameter bound
cannot remain in one such face. Attach each fixed face that the region
meets to the black sites that it meets there.
-/

namespace PercolationRSW.ColouringCells

variable {T : PeriodicTriangulation} {C : (T.V → Bool) → Set ℂ}
    (M : ColouringCells T C) {S : Set ℂ} {ω : T.V → Bool} {x y : ℂ}

/-- A fixed face visited by a long connected black set touches a black
site at a point of that set. -/
private theorem contact (hk : IsCompact S) (hc : IsPreconnected S)
    (hS : S ⊆ C ω) (hx : x ∈ S) (hy : y ∈ S) (hd : M.d < ‖x - y‖)
    (i : ℕ) (hi : (S ∩ M.fixed i).Nonempty) :
    ∃ v, ω v = true ∧ (S ∩ M.site v ∩ M.fixed i).Nonempty := by
  let V := {v | (S ∩ M.site v).Nonempty ∧ ω v = true}
  let I := {j | (S ∩ M.fixed j).Nonempty ∧ i ≠ j}
  let R := (⋃ v ∈ V, M.site v) ∪ (⋃ j ∈ I, M.fixed j)
  have hV : V.Finite := (M.site_finite S hk).subset fun _ h => h.1
  have hI : I.Finite := (M.fixed_finite S hk).subset fun _ h => h.1
  have hR : IsClosed R := (hV.isClosed_biUnion fun v _ => M.site_closed v).union
    (hI.isClosed_biUnion fun j _ => M.fixed_closed j)
  have cover : S ⊆ M.fixed i ∪ R := by
    intro z hz
    rcases (M.black ω z).mp (hS hz) with ⟨v,hv,hzv⟩ | ⟨j,hzj⟩
    · have hm : v ∈ V := ⟨⟨z,hz,hzv⟩,hv⟩
      exact Or.inr (Or.inl (Set.mem_biUnion hm hzv))
    · by_cases hij : i = j
      · exact Or.inl (hij.symm ▸ hzj)
      have hm : j ∈ I := ⟨⟨z,hz,hzj⟩,hij⟩
      exact Or.inr (Or.inr (Set.mem_biUnion hm hzj))
  have hr : (S ∩ R).Nonempty := by
    rcases cover hx with h | h
    · rcases cover hy with h' | h'
      · exact (hd.not_ge (M.fixed_bound i x y h h')).elim
      · exact ⟨y,hy,h'⟩
    · exact ⟨x,hx,h⟩
  obtain ⟨z,hz,hzi,hzr⟩ := isPreconnected_closed_iff.mp hc _ _ (M.fixed_closed i) hR cover hi hr
  rcases hzr with hv | hj
  · obtain ⟨v,hm,hzv⟩ := Set.mem_iUnion₂.mp hv
    exact ⟨v,hm.2,z,⟨hz,hzv⟩,hzi⟩
  · obtain ⟨j,hm,hzj⟩ := Set.mem_iUnion₂.mp hj
    exact (hm.2 (M.fixed_unique i j ⟨z,hzi,hzj⟩)).elim

private def patch (S : Set ℂ) (ω : T.V → Bool) (v : T.V) : Set ℂ :=
  if ω v then M.site v ∪ ⋃ i ∈ {i | (S ∩ M.site v ∩ M.fixed i).Nonempty}, M.fixed i
  else ∅

private theorem patch_mem {v : T.V} {z : ℂ} :
    z ∈ M.patch S ω v ↔ ω v = true ∧
      (z ∈ M.site v ∨ ∃ i, (S ∩ M.site v ∩ M.fixed i).Nonempty ∧ z ∈ M.fixed i) := by
  cases h : ω v <;> simp [patch,h]

private theorem patch_closed (hk : IsCompact S) (v : T.V) : IsClosed (M.patch S ω v) := by
  have h : {i | (S ∩ M.site v ∩ M.fixed i).Nonempty}.Finite := by
    apply (M.fixed_finite S hk).subset
    rintro i ⟨z,⟨hz,_⟩,hi⟩
    exact ⟨z,hz,hi⟩
  unfold patch
  split
  · exact (M.site_closed v).union (h.isClosed_biUnion fun i _ => M.fixed_closed i)
  · exact isClosed_empty

private theorem patch_step (u v : T.V) (h : (M.patch S ω u ∩ M.patch S ω v).Nonempty) :
    u = v ∨ T.G.Adj u v := by
  obtain ⟨z,hu,hv⟩ := h
  rcases (M.patch_mem.mp hu).2 with h | ⟨i,⟨p,⟨_,hp⟩,hi⟩,hz⟩ <;>
    rcases (M.patch_mem.mp hv).2 with k | ⟨j,⟨q,⟨_,hq⟩,hj⟩,hw⟩
  · exact Or.inl (M.site_unique u v ⟨z,h,k⟩)
  · exact M.incident j u v ⟨z,h,hw⟩ ⟨q,hq,hj⟩
  · exact M.incident i u v ⟨p,hp,hi⟩ ⟨z,k,hz⟩
  · obtain rfl := M.fixed_unique i j ⟨z,hz,hw⟩
    exact M.incident i u v ⟨p,hp,hi⟩ ⟨q,hq,hj⟩

private theorem patch_near {v : T.V} {z : ℂ} (hz : z ∈ M.patch S ω v) :
    ‖T.pos v - z‖ ≤ 2 * M.d := by
  rcases (M.patch_mem.mp hz).2 with h | ⟨i,⟨p,⟨_,hp⟩,hi⟩,hz⟩
  · linarith [M.site_bound v z h, M.pos]
  calc
    _ ≤ ‖T.pos v - p‖ + ‖p - z‖ := by
      simpa only [dist_eq_norm] using dist_triangle (T.pos v) p z
    _ ≤ M.d + M.d := add_le_add (M.site_bound v p hp) (M.fixed_bound i p z hi hz)
    _ = _ := (two_mul M.d).symm

/-- For any compact connected black set and two points more than one
fixed-face diameter apart, there is a black site walk from within twice
the bound of the first point to within twice the bound of the second.
Each of its site faces meets the set. -/
theorem black_walk (hk : IsCompact S) (hc : IsPreconnected S)
    (hS : S ⊆ C ω) (hx : x ∈ S) (hy : y ∈ S) (hd : M.d < ‖x - y‖) :
    ∃ (u v : T.V) (p : T.G.Walk u v),
      ‖T.pos u - x‖ ≤ 2 * M.d ∧ ‖T.pos v - y‖ ≤ 2 * M.d ∧
      ∀ w ∈ p.support, ω w = true ∧ ∃ z ∈ S, ‖T.pos w - z‖ ≤ M.d := by
  have cover (z) (hz : z ∈ S) : ∃ v, z ∈ M.patch S ω v := by
    rcases (M.black ω z).mp (hS hz) with ⟨v,hv,hm⟩ | ⟨i,hi⟩
    · exact ⟨v,M.patch_mem.mpr ⟨hv,Or.inl hm⟩⟩
    obtain ⟨v,hv,hm⟩ := M.contact hk hc hS hx hy hd i ⟨z,hz,hi⟩
    exact ⟨v,M.patch_mem.mpr ⟨hv,Or.inr ⟨i,hm,hi⟩⟩⟩
  have hits {v} (h : (S ∩ M.patch S ω v).Nonempty) :
      ω v = true ∧ (S ∩ M.site v).Nonempty := by
    obtain ⟨z,hz,hv⟩ := h
    obtain ⟨hω,hs | ⟨i,⟨w,hw,_⟩,_⟩⟩ := M.patch_mem.mp hv
    · exact ⟨hω,z,hz,hs⟩
    · exact ⟨hω,w,hw⟩
  obtain ⟨u,hu⟩ := cover x hx
  obtain ⟨v,hv⟩ := cover y hy
  obtain ⟨p,hp⟩ := walk_of_closed_cover (G := T.G) (U := M.patch S ω) hc
    ((M.site_finite S hk).subset fun _ h => (hits h).2) (M.patch_closed hk)
    cover M.patch_step (u := u) (v := v) ⟨x,hx,hu⟩ ⟨y,hy,hv⟩
  refine ⟨u,v,p,M.patch_near hu,M.patch_near hv,?_⟩
  intro w hw
  obtain ⟨hw',z,hz,hm⟩ := hits (hp w hw)
  exact ⟨hw',z,hz,M.site_bound w z hm⟩

end PercolationRSW.ColouringCells
