-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.CutSwitch
public import PercolationRSW.ArmBundles

@[expose] public section

/-!
# A switch on a connected black set

Three black legs leave the connected set toward the prescribed exits.
A fourth, white, leg reaches north. Every site of the set has southern
access. The order of attachment along the set is irrelevant. The vertical
test forces the northern attachment onto a simple black span. The corner
test eliminates possible switch sites in the eastern leg.
-/

namespace PercolationRSW.FiveQuad.Aim

open SimpleGraph SwitchConstruction FiveArmSwitch Garban.Grid.QuadDisk
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {R : ℝ} {ω : T.V → Bool} {v u w b : T.V}
    {M L F E : Set T.V} {X : Set ℂ} {c : Bool}

local notation "D" => domain T R
local notation "I" => ends T R
local notation "C" => disk T (2*R)

private theorem vertical (hb : b ∈ C)
    (hn : Contact D ω false Set.univ (I 2) b)
    (hs : Contact D ω false Set.univ (I 4) b) :
    ∃ x ∈ I 4, ∃ y ∈ I 2, ∃ q : T.G.Walk x y, ∀ z ∈ q.support,
      z ∈ C ∧ (z = b ∨ ω z = false) := by
  obtain ⟨v,ev,x,hx,p,hp⟩ := hs
  obtain ⟨w,ew,y,hy,r,hr⟩ := hn
  let q : T.G.Walk x y := (Walk.cons ev p).reverse.append (.cons ew r)
  refine ⟨x,hx,y,hy,q,fun z hz => ?_⟩
  change z ∈ ((Walk.cons ev p).reverse.append (.cons ew r)).support at hz
  simp only [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse,
    Walk.support_cons,List.mem_cons] at hz
  rcases hz with (h|h)|(h|h)
  · exact ⟨h.symm ▸ hb,Or.inl h⟩
  · exact ⟨(hp _ h).1,Or.inr (hp _ h).2.2⟩
  · exact ⟨h.symm ▸ hb,Or.inl h⟩
  · exact ⟨(hr _ h).1,Or.inr (hr _ h).2.2⟩

private theorem before_last (H : Line T R ω) (z) (hz : z ∈ H.trace) :
    z ∈ before H H.y H.path.end_mem_support := by
  have eq := H.path.take_spec H.path.end_mem_support
  have hs := H.simple
  have hboth : ((H.path.takeUntil H.y H.path.end_mem_support).append
      (H.path.dropUntil H.y H.path.end_mem_support)).IsPath := eq.symm ▸ hs
  have hn := (Walk.isPath_iff_nil.mp hboth.of_append_right).eq_nil
  rw [hn,Walk.append_nil] at eq
  change z ∈ (H.path.takeUntil H.y H.path.end_mem_support).support
  rwa [eq]

/-- Traverse the middle from one contact to another. A site on a leg
outside the middle still has access to that leg's target. -/
private theorem bridge {A B : Set T.V} (link : Annular.Linked T M)
    (good : ∀ z ∈ M, z ∈ C ∧ ω z = true)
    (hw : w ∈ M) (hu : u ∈ M)
    (left : Contact D ω true L A w) (right : Contact D ω true F B u) :
    ∃ x ∈ A, ∃ y ∈ B, ∃ p : T.G.Walk x y, ∀ z ∈ p.support,
      z ∈ C ∧ ω z = true ∧ (z ∈ M ∨ Reaches D ω true L A z ∨ Reaches D ω true F B z) := by
  obtain ⟨l,el,x,hx,p,hp⟩ := left
  obtain ⟨f,ef,y,hy,q,hq⟩ := right
  obtain ⟨k,hk⟩ := link w hw u hu
  let a : T.G.Walk w x := .cons el p
  let d : T.G.Walk u y := .cons ef q
  refine ⟨x,hx,y,hy,(a.reverse.append k).append d,fun z hz => ?_⟩
  have mid (hz : z ∈ M) := And.intro (good z hz).1 (And.intro (good z hz).2
    (show z ∈ M ∨ Reaches D ω true L A z ∨ Reaches D ω true F B z from Or.inl hz))
  rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff, Walk.support_reverse,
    List.mem_reverse] at hz
  rcases hz with (hz | hz) | hz
  · rcases List.mem_cons.mp hz with rfl | hz
    · exact mid hw
    exact ⟨(hp _ hz).1,(hp _ hz).2.2,Or.inr (Or.inl
      ⟨x,hx,p.dropUntil z hz,fun _ h => hp _ (p.support_dropUntil_subset_support hz h)⟩)⟩
  · exact mid (hk _ hz)
  · rcases List.mem_cons.mp hz with rfl | hz
    · exact mid hu
    exact ⟨(hq _ hz).1,(hq _ hz).2.2,Or.inr (Or.inr
      ⟨y,hy,q.dropUntil z hz,fun _ h => hq _ (q.support_dropUntil_subset_support hz h)⟩)⟩

/-- Neither an upper disk nor the order of the three legs is an input. -/
theorem tree_switch (hR : 100*T.dMax ≤ R)
    (link : Annular.Linked T M)
    (good : ∀ z ∈ M, z ∈ C ∧ ω z = true)
    (loc : ∀ z ∈ M, T.pos z ∈ X ∧ ‖T.pos z‖ ≤ R)
    (south : ∀ z ∈ M, Contact D ω false Set.univ (I 4) z)
    (west : ∃ w ∈ M, Contact D ω true L (I 3) w)
    (east : ∃ w ∈ M, Contact D ω true F (I 0) w)
    (high : ∃ w ∈ M, Contact D ω true E (target T R 1) w)
    (north : ∃ w ∈ M, Contact D ω false Set.univ (I 2) w)
    (left_off : Disjoint L M) (right_off : Disjoint F (M ∪ L ∪ E))
    (low_off : Disjoint (M ∪ L ∪ E) (low T R)) :
    ω ∈ switchIn D I true X := by
  obtain ⟨w,hw,hw'⟩ := west
  obtain ⟨u,hu,hu'⟩ := east
  obtain ⟨a,ha,ha'⟩ := high
  obtain ⟨b,hb,hb'⟩ := north
  obtain ⟨x,hx,y,hy,p,hp⟩ := bridge link good hw hu hw' hu'
  let H : Line T R ω :=
    ⟨x,y,hx,hy,p.bypass,p.bypass_isPath,fun z hz => by
      have h := hp z (p.support_bypass_subset_support hz)
      exact ⟨h.1,h.2.1⟩⟩
  obtain ⟨x',hx',y',hy',q,hq⟩ := bridge link good hw ha hw' ha'
  have zone (z) (hz : z ∈ q.support) : z ∈ M ∪ L ∪ E := by
    rcases (hq _ hz).2.2 with hh | hh | hh
    · exact Or.inl (Or.inl hh)
    · exact Or.inl (Or.inr hh.start.2.1)
    · exact Or.inr hh.start.2.1
  obtain ⟨d,hd,n,hn,s,hs⟩ := vertical (good _ hb).1 hb' (south _ hb)
  have bt : b ∈ H.trace := by
    obtain ⟨z,hz,hz'⟩ := paths_meet (by linarith [T.dMax_pos] : T.dMax ≤ 2*R)
      H.left H.right.1 hd hn H.path s (fun _ h => (H.good _ h).1) (fun _ h => (hs _ h).1)
    have heq := (hs _ hz').2.resolve_right fun h =>
      (by decide : true ≠ false) ((H.good _ hz).2.symm.trans h)
    exact heq ▸ hz
  have tests : Tests H H.y b := by
    refine ⟨H.path.end_mem_support,bt,?_,d,hd,n,hn,s,hs⟩
    exact ⟨x',hx',y',hy',q,fun z hz => ⟨(hq _ hz).1,(hq _ hz).2.1,
      Set.disjoint_left.mp low_off (zone _ hz), before_last H z⟩⟩
  obtain ⟨v,hv,he,hN⟩ := tests.common hR
  have hm : v ∈ M := by
    have last := hp _ (p.support_bypass_subset_support hv)
    rcases last.2.2 with hm | hm | hm
    · exact hm
    · obtain ⟨l,hl,g,hg⟩ := hm
      change T.G.Walk v l at g
      obtain ⟨j,hj,t,ht⟩ := he.walk last.1
      have hit := tests.black hR hl hj.1 (g.reverse.append t) (by
        intro z hz
        rw [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hz
        rcases hz with h | h
        · exact ⟨(hg _ h).1,(hg _ h).2.2⟩
        · exact ⟨(ht _ h).1, (ht _ h).2.elim (fun e => e.symm ▸ last.2.1) And.right⟩)
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hit
      rcases hit with h | h
      · exact (Set.disjoint_left.mp left_off (hg _ h).2.1 hb).elim
      · exact ((ht _ h).2.resolve_right (fun h => h.1 bt)) ▸ hb
    · obtain ⟨l,hl,g,hg⟩ := hm
      change T.G.Walk v l at g
      obtain ⟨j,hj,t,ht⟩ := hN.walk last.1
      have hl' : l ∈ low T R := ⟨hl.1, by
        have hy : |(T.pos l).im + R| ≤ R/8 := hl.2
        linarith [(abs_le.mp hy).2,T.dMax_pos]⟩
      obtain ⟨z,hz,hz'⟩ := corner_meet hR hx' hy' hl' hj q (g.reverse.append t)
        (fun _ h => (hq _ h).1) (by
          intro z hz
          rw [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hz
          exact hz.elim (fun h => (hg _ h).1) (fun h => (ht _ h).1))
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz'
      have hnF := fun h => Set.disjoint_left.mp right_off h (zone z hz)
      rcases hz' with hh | hh
      · exact (hnF (hg _ hh).2.1).elim
      · have eq := (ht _ hh).2.resolve_right (fun h =>
          (by decide : true ≠ false) ((hq _ hz).2.1.symm.trans h.2))
        subst z
        exact (hnF (hg _ g.start_mem_support).2.1).elim
  obtain ⟨hX,hvR⟩ := loc _ hm
  obtain ⟨h₀,h₁,h₂,h₃⟩ := central hR hvR
  have hi : v ∈ H.inner := ⟨hv, fun e => h₃ (e.symm ▸ H.left), fun e => h₀ (e.symm ▸ H.right)⟩
  exact ⟨v,hX,switch_of_contacts hR hi (he.resolve_left h₁) (hN.resolve_left h₂) (south _ hm)⟩

end

end PercolationRSW.FiveQuad.Aim
