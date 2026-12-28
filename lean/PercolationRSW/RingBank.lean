-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SquareGeometry
public import PercolationRSW.PairColorBare

@[expose] public section

/-!
# A common access graph for a finite family of walls

Only the drawn sites have cells. To give a cell an open neighbourhood,
intersect all the open sides containing it, over all walls. Join sites
whose neighbourhoods meet. This preserves incidence. On each side of
each wall, accessibility propagates through the drawing and through
points on no wall. The limit condition gives access to each blocked
site from both banks.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.PairColor.RingBank

open ArmSweep.Envelope ArmSweep.Envelope.Subdivision
open ArmSweep.Square (Split)
open scoped Classical

variable {W I : Type} {G : Rectangle W}

/-- No covering condition is imposed on the pieces. An isolated site
can have empty piece when it is unused by all the walls. -/
structure Picture (G : Rectangle W) where
  area : Set ℂ
  piece : W → Set ℂ
  inside : ∀ w, piece w ⊆ area
  disjoint : ∀ {u v z}, z ∈ piece u → z ∈ piece v → u = v
  connected : ∀ w, IsPreconnected (piece w)
  incident : ∀ {u v}, G.graph.Adj u v →
    (piece u).Nonempty ∧ (piece v).Nonempty ∧ IsPreconnected (piece u ∪ piece v)

def Picture.trace (P : Picture G) (A : Set W) : Set ℂ := {z | ∃ w ∈ A, z ∈ P.piece w}

/-- All cuts for one choice of banks, indexed independently of the graph. -/
structure System (P : Picture G) (I : Type) where
  block : I → Set W
  bank : Bool → ℂ
  side : I → Bool → Set ℂ
  split : ∀ i, Split P.area (P.trace (block i)) bank (side i)
  active : ∀ i, ∀ v ∈ block i, (P.piece v).Nonempty

namespace System

variable {P : Picture G} (S : System P I) {i : I} {b c : Bool} {v : W} {x : ℂ}

/-- A neighbourhood retaining every side containing the set. Empty
pieces stay empty even if there are no candidate walls. -/
def region (A : Set ℂ) : Set ℂ :=
  {z | A.Nonempty ∧ ∀ i b, A ⊆ S.side i b → z ∈ S.side i b}

theorem subset_region (A : Set ℂ) : A ⊆ S.region A :=
  fun x hx => ⟨⟨x,hx⟩,fun _ _ h => h hx⟩

theorem unique (hx : x ∈ S.side i b) (hy : x ∈ S.side i c) : b = c := by
  cases b <;> cases c
  · rfl
  · exact (Set.disjoint_left.mp (S.split i).disjoint hy hx).elim
  · exact (Set.disjoint_left.mp (S.split i).disjoint hx hy).elim
  · rfl

theorem clear (hv : v ∉ S.block i) (hx : x ∈ P.piece v) : x ∉ P.trace (S.block i) := by
  rintro ⟨w,hw,hy⟩
  exact hv (P.disjoint hy hx ▸ hw)

theorem off (hv : v ∉ S.block i) : ∃ d, P.piece v ⊆ S.side i d := by
  by_cases h : (P.piece v).Nonempty
  · obtain ⟨z,hz⟩ := h
    have sub {d : Bool} (hd : z ∈ S.side i d) := (S.split i).one_side
      (P.connected v) (P.inside v) (fun _ ht => S.clear hv ht) hz hd
    rcases ((S.split i).complement z (P.inside v hz)).mp (S.clear hv hz) with ht | hf
    · exact ⟨true,sub ht⟩
    · exact ⟨false,sub hf⟩
  · exact ⟨false,fun z hz => (h ⟨z,hz⟩).elim⟩

theorem outside (hx : x ∈ P.piece v) (hs : x ∈ S.side i b) : v ∉ S.block i := by
  intro hv
  apply ((S.split i).complement x (P.inside v hx)).mpr _ ⟨v,hv,hx⟩
  cases b
  · exact Or.inr hs
  · exact Or.inl hs

/-- The common open neighbourhood of the fixed bank point. -/
def base (b : Bool) : Set ℂ := ⋂ i, S.side i b

variable [Finite I]

theorem region_open (A : Set ℂ) : IsOpen (S.region A) := by
  by_cases h : A.Nonempty
  · have eq : S.region A = ⋂ i, ⋂ b, ⋂ (_ : A ⊆ S.side i b), S.side i b := by
      ext z
      simp [region,h]
    rw [eq]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun b =>
      isOpen_iInter_of_finite fun _ => (S.split i).opened b
  · simp [region,h]

/-- The graph and its seed sets are fixed before a wall is selected. -/
def banks : Banks G where
  graph := {
    Adj u v := u ≠ v ∧ (S.region (P.piece u) ∩ S.region (P.piece v)).Nonempty
    symm := ⟨fun _ _ ⟨hne,z,hu,hv⟩ => ⟨hne.symm,z,hv,hu⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  extendsGraph := by
    intro u v e
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩,hc⟩ := P.incident e
    obtain ⟨z,_,hz⟩ := hc _ _ (S.region_open _) (S.region_open _)
      (Set.union_subset_union (S.subset_region _) (S.subset_region _))
      ⟨x,Or.inl hx,S.subset_region _ hx⟩ ⟨y,Or.inr hy,S.subset_region _ hy⟩
    exact ⟨e.ne,z,hz⟩
  seed b := {v | (S.base b ∩ S.region (P.piece v)).Nonempty}

theorem adj_active {u : W} (e : S.banks.graph.Adj u v) :
    (P.piece u).Nonempty ∧ (P.piece v).Nonempty := by
  obtain ⟨_,hu,hv⟩ := e.2
  exact ⟨hu.1,hv.1⟩

theorem approach_active {A : Set W} (h : S.banks.Approach b A v) :
    (P.piece v).Nonempty := by
  cases h with
  | seed h =>
    obtain ⟨_,_,hv⟩ := h
    exact hv.1
  | step _ _ e => exact (S.adj_active e).2

/-- A reached piece contained in a side must agree with the bank. -/
theorem sound (h : S.banks.Approach b (S.block i) v) (hd : P.piece v ⊆ S.side i c) :
    c = b := by
  induction h generalizing c with
  | @seed v h =>
    obtain ⟨z,hz,hv⟩ := h
    exact S.unique (hv.2 i c hd) (Set.mem_iInter.mp hz i)
  | @step u v _ hu e ih =>
    obtain ⟨d,hd'⟩ := S.off hu
    obtain ⟨z,hz,hv⟩ := e.2
    exact (S.unique (hv.2 i c hd) (hz.2 i d hd')).trans (ih hd')

/-- Open neighbourhoods reached from the bank after blocking one wall. -/
def accessible (i : I) (b : Bool) : Set ℂ :=
  {z | z ∈ S.base b ∨ ∃ v, S.banks.OpenSide b (S.block i) v ∧ z ∈ S.region (P.piece v)}

theorem approach (hx : x ∈ S.accessible i b) (hv : x ∈ S.region (P.piece v)) :
    S.banks.Approach b (S.block i) v := by
  rcases hx with hx | ⟨u,hu,hx⟩
  · exact .seed ⟨x,hx,hv⟩
  by_cases e : u = v
  · exact e ▸ hu.1
  exact .step hu.1 hu.2 ⟨e,x,hx,hv⟩

theorem access_open (i : I) (b : Bool) : IsOpen (S.accessible i b) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro z (h|⟨v,hv,h⟩)
  · exact ⟨S.base b,fun _ hz => Or.inl hz,
      isOpen_iInter_of_finite (fun i => (S.split i).opened b),h⟩
  · exact ⟨_,fun _ hz => Or.inr ⟨v,hv,hz⟩,S.region_open _,h⟩

private theorem access_closed (hx : x ∈ P.area ∩ S.side i b)
    (h : x ∈ closure (S.accessible i b)) : x ∈ S.accessible i b := by
  by_cases drawn : ∃ v, x ∈ P.piece v
  · obtain ⟨v,hv⟩ := drawn
    have hr := S.subset_region _ hv
    obtain ⟨y,hy,ha⟩ := mem_closure_iff.mp h _ (S.region_open _) hr
    exact Or.inr ⟨v,⟨S.approach ha hy,S.outside hv hx.2⟩,hr⟩
  -- A point in no piece lies off every wall. A nearby point in the
  -- same open sides therefore has exactly the same side memberships.
  obtain ⟨y,hy,ha⟩ := mem_closure_iff.mp h _ (S.region_open {x})
    (S.subset_region _ (Set.mem_singleton x))
  have lift (j : I) (c : Bool) (hc : y ∈ S.side j c) : x ∈ S.side j c := by
    have clear : x ∉ P.trace (S.block j) := fun ⟨v,_,hv⟩ => drawn ⟨v,hv⟩
    obtain ⟨d,hd⟩ : ∃ d, x ∈ S.side j d := by
      rcases ((S.split j).complement _ hx.1).mp clear with ht | hf
      · exact ⟨true,ht⟩
      · exact ⟨false,hf⟩
    exact S.unique (hy.2 j d (Set.singleton_subset_iff.mpr hd)) hc ▸ hd
  rcases ha with ha | ⟨v,hv,ha⟩
  · exact Or.inl (Set.mem_iInter.mpr fun j => lift j b (Set.mem_iInter.mp ha j))
  · exact Or.inr ⟨v,hv,ha.1,fun j c h => lift j c (ha.2 j c h)⟩

theorem access (i : I) (b : Bool) : P.area ∩ S.side i b ⊆ S.accessible i b := by
  intro x hx
  by_contra hn
  have hb : S.bank b ∈ S.accessible i b :=
    Or.inl (Set.mem_iInter.mpr fun j => ((S.split j).starts b).2)
  have cov : P.area ∩ S.side i b ⊆ closure (S.accessible i b) ∪ (S.accessible i b)ᶜ :=
    fun z _ => (Classical.em (z ∈ S.accessible i b)).imp_left (fun h => subset_closure h)
  obtain ⟨y,hy,hc,hn'⟩ := isPreconnected_closed_iff.mp ((S.split i).connected b) _ _
    isClosed_closure (S.access_open i b).isClosed_compl cov
    ⟨_,(S.split i).starts b,subset_closure hb⟩ ⟨_,hx,hn⟩
  exact hn' (S.access_closed hy hc)

theorem reachable (hx : x ∈ P.piece v) (hs : x ∈ S.side i b) :
    S.banks.OpenSide b (S.block i) v :=
  ⟨S.approach (S.access i b ⟨P.inside v hx,hs⟩) (S.subset_region _ hx),S.outside hx hs⟩

theorem minimal (i : I) : S.banks.Minimal (S.block i) := by
  apply Banks.minimal_of_approach
  · intro v ht hf
    obtain ⟨d,hd⟩ := S.off ht.2
    exact Bool.noConfusion ((S.sound ht.1 hd).symm.trans (S.sound hf.1 hd))
  · intro v hv b
    obtain ⟨x,hx⟩ := S.active i v hv
    have hc := closure_mono (S.access i b) ((S.split i).limits x ⟨v,hv,hx⟩ b)
    obtain ⟨y,hy,ha⟩ := mem_closure_iff.mp hc _ (S.region_open _) (S.subset_region _ hx)
    exact S.approach ha hy

end System

namespace Picture

variable {V ι : Type} {R : Rectangle V} (P : Picture (board R))

/-- The vertex and open edge cells of one path. -/
def stroke (p : List V) : Set ℂ := {z | ∃ w ∈ expand p, z ∈ P.piece w}

theorem trace_wall (p : Bool → List V) :
    P.trace (wall p) = P.stroke (p false) ∪ P.stroke (p true) := by
  ext z
  constructor
  · rintro ⟨w,hw,hz⟩
    rcases (mem_wall false).mp hw with h | h
    · exact Or.inl ⟨w,h,hz⟩
    · exact Or.inr ⟨w,h,hz⟩
  · rintro (⟨w,hw,hz⟩|⟨w,hw,hz⟩)
    · exact ⟨w,⟨false,hw⟩,hz⟩
    · exact ⟨w,⟨true,hw⟩,hz⟩

theorem disjoint_stroke {p q : List V} (h : p.Disjoint q) :
    Disjoint (P.stroke p) (P.stroke q) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨u,hu,hz⟩ ⟨v,hv,hz'⟩
  exact disjoint_expand h hu (P.disjoint hz' hz ▸ hv)

/-- The first site may be isolated on a singleton path. Every later
site is incident to the previous one in the common board. -/
theorem active {D : Rectangle V} {p : List V}
    (edges : (board D).graph ≤ (board R).graph)
    (initial : ∀ v ∈ D.inner, (P.piece (.inl v)).Nonempty)
    (hp : Proper D p) : ∀ w ∈ expand p, (P.piece w).Nonempty := by
  have h := proper_expand.mpr hp
  intro w hw
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hw
  cases k with
  | zero =>
    obtain ⟨x,hx,⟨v,hv,rfl⟩⟩ := h.start.1
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hk] at hx
    rw [Option.mem_some_iff.mp hx]
    exact initial v hv
  | succ k => exact (P.incident (edges (h.walk k hk))).2.1

/-- One pair of bank points works for the entire family of path pairs.
Each remaining initial cell need only meet the far side. -/
def Splits (D : ι → Rectangle V) (a b : ι) (bank : Bool → ℂ) : Prop :=
  ∀ p : Bool → List V, (∀ k, Proper (D (pick a b k)) (p k)) →
    (p false).Disjoint (p true) → ∃ U,
      Split P.area (P.stroke (p false) ∪ P.stroke (p true)) bank U ∧
      ∀ i, i ≠ a → i ≠ b → ∀ v ∈ (D i).inner, ∃ z ∈ P.piece (.inl v), z ∈ U false

/-- Select all the splits before constructing the graph. Thus the same
banks witness minimality and access for every admissible pair. -/
theorem adjacent [Finite V] {D : ι → Rectangle V} {a b : ι} {bank : Bool → ℂ}
    (edges : ∀ i, (board (D i)).graph ≤ (board R).graph)
    (initial : ∀ i, ∀ v ∈ (D i).inner, (P.piece (.inl v)).Nonempty)
    (h : P.Splits D a b bank) : ∃ B : Banks (board R), Adjacent D a b B := by
  let _ := Fintype.ofFinite V
  let J := {p : ∀ k : Bool, Candidate (D (pick a b k)) // (p false).val.Disjoint (p true).val}
  let paths (j : J) (k : Bool) := (j.val k).val
  choose U cut far using fun j : J => h (paths j) (fun k => (j.val k).property) j.property
  let S : System P J := {
    block j := wall (paths j)
    bank := bank
    side := U
    split j := by rw [P.trace_wall]; exact cut j
    active := by
      rintro j w ⟨k,hw⟩
      exact P.active (edges _) (initial _) (j.val k).property w hw }
  refine ⟨S.banks,fun i _ _ e => S.banks.extendsGraph (edges i e),fun p hp hd => ?_⟩
  let j : J := ⟨fun k => ⟨p k,hp k⟩,hd⟩
  refine ⟨S.minimal j,fun i ha hb v hv => ?_⟩
  obtain ⟨z,hz,hf⟩ := far j i ha hb v hv
  exact (S.reachable (i := j) (b := false) hz hf).1

theorem consecutive [Finite V] {n : ℕ} {D : Fin n → Rectangle V}
    (edges : ∀ i, (board (D i)).graph ≤ (board R).graph)
    (initial : ∀ i, ∀ v ∈ (D i).inner, (P.piece (.inl v)).Nonempty)
    (h : ∀ a b : Fin n, a.val + 1 = b.val → ∃ bank, P.Splits D a b bank) :
    Consecutive D := by
  intro a b hab
  obtain ⟨bank,hb⟩ := h a b hab
  exact ⟨R,P.adjacent edges initial hb⟩

end Picture

open Annular (Ends)

/-- The full annulus supplies the common board. Each window graph is
a restriction, so the graph inclusions hold without any geometry. -/
theorem Picture.windowCuts {T : PeriodicTriangulation} {x : ℂ} {φ ε r R : ℝ}
    {n : ℕ} {U : Ends n} (P : Picture (board (Ring.annulus T x r R)))
    (initial : ∀ i, ∀ v ∈ (Ring.windows T x φ Set.univ U ε r R i).inner,
      (P.piece (.inl v)).Nonempty)
    (h : ∀ a b : Fin n, a.val + 1 = b.val →
      ∃ bank, P.Splits (Ring.windows T x φ Set.univ U ε r R) a b bank) :
    WindowCuts T x φ U ε r R :=
  P.consecutive (fun _ => board_within _ _) initial h

end PercolationRSW.PairColor.RingBank
