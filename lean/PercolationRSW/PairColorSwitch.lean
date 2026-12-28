-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairColor
public import PercolationRSW.SweepFair

@[expose] public section

/-!
# Switching an adjacent pair in a fixed system of landing windows

Given a two-path cut with the other starts on the far side, the nearest
pair exposes no vertex of any remaining path. Partition by the exposed
vertices and complement the other bits at criticality. A global complement
then exchanges the two opposite colors. The path graphs do not change.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.PairColor

open MeasureTheory ArmSweep ArmSweep.Envelope ArmSweep.Envelope.Subdivision
open scoped Classical

variable {V ι : Type} {D : ι → Rectangle V} {R : Rectangle V}
  {B : Banks (board R)} {a b i : ι} {p : Bool → List V}
  {ω : V → Bool} {w : ι → Bool} {L : ι → List V}

def pick (a b : ι) : Bool → ι
  | false => a
  | true => b

theorem opposite (hw : w a ≠ w b) : Function.Injective (w ∘ pick a b) := by
  intro i j
  cases i <;> cases j <;> simp [pick,hw,hw.symm]

/-- All paths are proper crossings in their own graphs. The other starts
are accessible from the false bank after the pair has been blocked. -/
structure Adjacent (D : ι → Rectangle V) (a b : ι) {R : Rectangle V}
    (B : Banks (board R)) : Prop where
  edges : ∀ i, (board (D i)).graph ≤ B.graph
  cut : ∀ p : Bool → List V, (∀ k, Proper (D (pick a b k)) (p k)) →
    (p false).Disjoint (p true) → B.Minimal (wall p) ∧
    ∀ i, i ≠ a → i ≠ b → ∀ v ∈ (D i).inner, B.Approach false (wall p) (.inl v)

theorem Adjacent.cuts (H : Adjacent D a b B) : Cuts (D ∘ pick a b) B :=
  ⟨fun k => H.edges (pick a b k),fun p hp hd => (H.cut p hp hd).1⟩

/-- A topological way to discharge the pair condition. The two arcs
together must split the annulus and the remaining start cells must
touch the designated far side. -/
theorem adjacent_of_crosscuts [Finite V] {X : Type*} [TopologicalSpace X]
    (C : Cells (board R) X)
    (edges : ∀ i, (board (D i)).graph ≤ (board R).graph)
    (split : ∀ p : Bool → List V, (∀ k, Proper (D (pick a b k)) (p k)) →
      (p false).Disjoint (p true) → ∃ U, C.Crosscut (wall p) U ∧
      ∀ i, i ≠ a → i ≠ b → ∀ v ∈ (D i).inner, ∃ z ∈ U false, C.label z = .inl v) :
    Adjacent D a b C.banks := by
  refine ⟨fun i _ _ e => C.banks.extendsGraph (edges i e),fun p hp hd => ?_⟩
  obtain ⟨U,h,hs⟩ := split p hp hd
  refine ⟨h.minimal,fun i hi hj v hv => ?_⟩
  obtain ⟨z,hz,eq⟩ := hs i hi hj v hv
  rw [← eq]
  exact (h.reachable hz).1

structure Runs (D : ι → Rectangle V) (ω : V → Bool) (w : ι → Bool)
    (L : ι → List V) : Prop where
  mono : ∀ i, Mono (D i) ω (w i) (L i)
  disjoint : Pairwise fun i j => (L i).Disjoint (L j)

theorem Runs.pair (h : Runs D ω w L) (a b : ι) :
    Pair (D ∘ pick a b) ω (w ∘ pick a b) (L ∘ pick a b) :=
  fun k => h.mono (pick a b k)

def crossings (D : ι → Rectangle V) (w : ι → Bool) : Set (V → Bool) :=
  {ω | ∃ L, Runs D ω w L}

variable [Fintype V]

theorem Runs.unseen (h : Runs D ω w L) (H : Adjacent D a b B)
    (hab : a ≠ b) (ha : i ≠ a) (hb : i ≠ b) :
    ∀ v ∈ L i, v ∉ seen B (L ∘ pick a b) := by
  let p := L ∘ pick a b
  obtain ⟨hc,hs⟩ := H.cut p (fun k => (h.mono _).proper) (h.disjoint hab)
  have dis : (expand (L i)).Disjoint (expand (p false) ++ expand (p true)) :=
    List.disjoint_append_right.mpr
      ⟨disjoint_expand (h.disjoint ha),disjoint_expand (h.disjoint hb)⟩
  have mem {x : Site V} :
      x ∈ expand (p false) ++ expand (p true) ↔ x ∈ wall p :=
    List.mem_append.trans (mem_wall false).symm
  obtain ⟨u,hu,hu'⟩ := (h.mono i).proper.start.1
  have hm : Sum.inl u ∈ expand (L i) := vertex_mem.mpr (List.mem_of_mem_head? hu)
  have hl : B.OpenSide false (wall p) (.inl u) :=
    ⟨hs i ha hb u hu',fun hx => dis hm (mem.mpr hx)⟩
  have outside := propagate (S := B.OpenSide false (wall p))
    (proper_expand.mpr (h.mono i).proper).chain dis hm hl
    (fun _ _ e hv hz => hz.step (H.edges i e) (fun hx => hv (mem.mpr hx)))
  intro v hv hv'
  have hv'' := outside _ (vertex_mem.mpr hv)
  rcases mem_seen.mp hv' with ⟨k,hk⟩|hg
  · exact hv''.2 ⟨k,vertex_mem.mpr hk⟩
  exact hc.separates _ hg hv''

/-- Replace the distinguished pair without moving any other path. -/
theorem Runs.replace (h : Runs D ω w L) (H : Adjacent D a b B)
    (hw : w a ≠ w b) (hp : Nearest (D ∘ pick a b) B ω (w ∘ pick a b) p) :
    ∃ M, Runs D ω w M ∧ M ∘ pick a b = p := by
  have hab : a ≠ b := fun he => hw (congrArg w he)
  let M : ι → List V := fun i => if i = a then p false else if i = b then p true else L i
  have eq : M ∘ pick a b = p := by
    funext k
    cases k <;> simp [M,pick,hab.symm]
  have special (k) : M (pick a b k) = p k := congrFun eq k
  have other {i} (ha : i ≠ a) (hb : i ≠ b) : M i = L i := by simp [M,ha,hb]
  have away {i} (ha : i ≠ a) (hb : i ≠ b) (k) : (L i).Disjoint (p k) := by
    intro v hv hv'
    exact h.unseen H hab ha hb v hv
      (hp.seen_subset H.cuts (opposite hw) (h.pair a b) (visible hv'))
  have casesAt (i) : (∃ k, i = pick a b k) ∨ (i ≠ a ∧ i ≠ b) := by
    by_cases ha : i = a
    · exact .inl ⟨false,ha⟩
    by_cases hb : i = b
    · exact .inl ⟨true,hb⟩
    exact .inr ⟨ha,hb⟩
  refine ⟨M,⟨fun i => ?_,fun i j hij => ?_⟩,eq⟩
  · rcases casesAt i with ⟨k,rfl⟩|⟨ha,hb⟩
    · rw [special]
      exact hp.pair k
    rw [other ha hb]
    exact h.mono i
  · rcases casesAt i with ⟨k,rfl⟩|⟨ha,hb⟩ <;>
      rcases casesAt j with ⟨l,rfl⟩|⟨hc,hd⟩
    · rw [special,special]
      have ne : k ≠ l := fun e => hij (congrArg (pick a b) e)
      have e : l = (!k) := by cases k <;> cases l <;> simp_all
      rw [e]
      exact hp.pair.apart (opposite hw) k
    · rw [special,other hc hd]
      exact (away hc hd k).symm
    · rw [other ha hb,special]
      exact away ha hb l
    · rw [other ha hb,other hc hd]
      exact h.disjoint hij

def record (D : ι → Rectangle V) (a b : ι) {R : Rectangle V} (B : Banks (board R))
    (w : ι → Bool) (S : Finset V) : Set (V → Bool) :=
  {ω | ∃ L, Runs D ω w L ∧ Nearest (D ∘ pick a b) B ω (w ∘ pick a b) (L ∘ pick a b) ∧
    seen B (L ∘ pick a b) = S}

theorem records (H : Adjacent D a b B) (hw : w a ≠ w b) :
    crossings D w = ⋃ S, record D a b B w S := by
  ext ω
  constructor
  · rintro ⟨L,h⟩
    obtain ⟨p,hp⟩ := nearest (h.pair a b) B
    obtain ⟨M,hM,e⟩ := h.replace H hw hp
    exact Set.mem_iUnion.mpr ⟨_,M,hM,by rwa [e],rfl⟩
  · intro h
    obtain ⟨_,L,hL,_⟩ := Set.mem_iUnion.mp h
    exact ⟨L,hL⟩

theorem exclusive (H : Adjacent D a b B) (hw : w a ≠ w b) :
    Pairwise fun S U => Disjoint (record D a b B w S) (record D a b B w U) := by
  intro S U hne
  refine Set.disjoint_left.mpr ?_
  rintro ω ⟨L,_,hL,rfl⟩ ⟨M,_,hM,rfl⟩
  exact hne (Finset.Subset.antisymm (hL.seen_subset H.cuts (opposite hw) hM.pair)
    (hM.seen_subset H.cuts (opposite hw) hL.pair))

/-- Keep the pair fixed and complement all other colors. -/
def complementRest (a b : ι) (w : ι → Bool) (i : ι) : Bool :=
  if i = a ∨ i = b then w i else !w i

theorem record_flip (H : Adjacent D a b B) (hw : w a ≠ w b) {S : Finset V}
    (h : ω ∈ record D a b B w S) :
    flipOutside S ω ∈ record D a b B (complementRest a b w) S := by
  obtain ⟨L,hL,hp,rfl⟩ := h
  have he : ∀ v ∈ seen B (L ∘ pick a b), flipOutside (seen B (L ∘ pick a b)) ω v = ω v :=
    fun _ hv => ite_eq_left hv
  refine ⟨L,⟨fun i => ⟨(hL.mono i).proper,fun v hv => ?_⟩,hL.disjoint⟩,?_,rfl⟩
  · have hc := (hL.mono i).color v hv
    by_cases h : i = a ∨ i = b
    · rw [complementRest,ite_eq_left h,he _ _,hc]
      rcases h with rfl|rfl
      · exact visible (i := false) hv
      · exact visible (i := true) hv
    · obtain ⟨ha,hb⟩ := not_or.mp h
      exact (ite_eq_right (hL.unseen H (fun e => hw (congrArg w e)) ha hb v hv)).trans
        (by simp [complementRest,h,hc])
  · have eq : complementRest a b w ∘ pick a b = w ∘ pick a b := by
      funext k
      cases k <;> simp [complementRest,pick]
    rw [eq]
    exact hp.stable H.cuts (opposite hw) he

variable {T : PeriodicTriangulation}

/-- Read the finite window graphs on the corresponding lattice sites. -/
def event (e : V ↪ T.V) (D : ι → Rectangle V) (w : ι → Bool) : Set (T.V → Bool) :=
  {ω | ω ∘ e ∈ crossings D w}

private theorem dep (e : V ↪ T.V) (A : Set (V → Bool)) :
    DependsOnFinset {ω : T.V → Bool | ω ∘ e ∈ A} (Finset.univ.map e) := by
  intro ω σ he
  have eq : ω ∘ e = σ ∘ e :=
    funext fun v => he _ (Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩)
  simp only [Set.mem_ofPred_eq,eq]

private theorem measurable {A : Set (T.V → Bool)} {S : Finset T.V}
    (h : DependsOnFinset A S) : MeasurableSet A := by
  have eq : A = S.restrict ⁻¹' {f : S → Bool | extendFalse S f ∈ A} := by
    ext ω
    exact h ω (extendFalse S (S.restrict ω))
      (fun v hv => by simp [extendFalse,Finset.restrict,hv])
  rw [eq]
  exact (Finset.measurable_restrict S) MeasurableSet.of_discrete

local instance : IsProbabilityMeasure T.critMeasure := by
  unfold PeriodicTriangulation.critMeasure PeriodicTriangulation.percMeasure
  infer_instance

theorem prob_sum (e : V ↪ T.V) (H : Adjacent D a b B) (hw : w a ≠ w b) :
    T.critMeasure.real (event e D w) =
      ∑ S, T.critMeasure.real {ω : T.V → Bool | ω ∘ e ∈ record D a b B w S} := by
  have eq : event e D w = ⋃ S, {ω : T.V → Bool | ω ∘ e ∈ record D a b B w S} := by
    ext ω
    simp only [event,Set.mem_ofPred_eq,records H hw,Set.mem_iUnion]
  rw [eq]
  exact measureReal_iUnion_fintype (fun _ _ ne => Set.disjoint_left.mpr
    fun _ h h' => Set.disjoint_left.mp (exclusive H hw ne) h h')
    (fun _ => measurable (dep e _))

theorem prob_complementRest (e : V ↪ T.V) (H : Adjacent D a b B) (hw : w a ≠ w b) :
    T.critMeasure.real (event e D w) =
      T.critMeasure.real (event e D (complementRest a b w)) := by
  have hw' : complementRest a b w a ≠ complementRest a b w b := by
    simpa [complementRest] using hw
  rw [prob_sum e H hw,prob_sum e H hw']
  refine Finset.sum_congr rfl fun S _ => ?_
  have eq : {ω : T.V → Bool | ω ∘ e ∈ record D a b B w S} =
      flipOutside (S.map e) ⁻¹'
        {ω : T.V → Bool | ω ∘ e ∈ record D a b B (complementRest a b w) S} := by
    ext ω
    have pull : flipOutside (S.map e) ω ∘ e = flipOutside S (ω ∘ e) := by
      funext v
      simp [flipOutside]
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,pull]
    refine ⟨record_flip H hw,fun h => ?_⟩
    have g := record_flip H hw' h
    have twice : complementRest a b (complementRest a b w) = w := by
      funext i
      by_cases hi : i = a ∨ i = b <;> simp [complementRest,hi]
    rwa [flipOutside_involutive _ _,twice] at g
  rw [eq]
  exact critMeasure_flipOutside _ (dep e _)

theorem prob_complement (e : V ↪ T.V) (D : ι → Rectangle V) (w : ι → Bool) :
    T.critMeasure.real (event e D w) = T.critMeasure.real (event e D (fun i => !w i)) := by
  have eq : event e D w = flipConfig ⁻¹' event e D (fun i => !w i) := by
    ext ω
    constructor
    · rintro ⟨L,hL⟩
      exact ⟨L,⟨fun i => ⟨(hL.mono i).proper,fun v hv =>
        congrArg Bool.not ((hL.mono i).color v hv)⟩,hL.disjoint⟩⟩
    · rintro ⟨L,hL⟩
      exact ⟨L,⟨fun i => ⟨(hL.mono i).proper,fun v hv =>
        Bool.not_inj_iff.mp ((hL.mono i).color v hv)⟩,hL.disjoint⟩⟩
  rw [eq]
  exact critMeasure_flip_eq T (dep e _)

/-- The critical probability is unchanged by swapping two neighboring colors.
For equal colors the event itself is unchanged. -/
theorem prob_swap [DecidableEq ι] (e : V ↪ T.V) (H : Adjacent D a b B) (w : ι → Bool) :
    T.critMeasure.real (event e D w) =
      T.critMeasure.real (event e D (w ∘ Equiv.swap a b)) := by
  by_cases hw : w a = w b
  · have eq : w ∘ Equiv.swap a b = w := by
      funext i
      by_cases ha : i = a
      · simp [ha,hw]
      by_cases hb : i = b
      · simp [hb,hw]
      simp [Equiv.swap_apply_of_ne_of_ne ha hb]
    rw [eq]
  have eq : w ∘ Equiv.swap a b = fun i => !complementRest a b w i := by
    have hn : ∀ x y : Bool, x ≠ y → y = (!x) := by decide
    funext i
    by_cases ha : i = a
    · simpa [ha,complementRest] using hn _ _ hw
    by_cases hb : i = b
    · simpa [hb,complementRest] using hn _ _ (Ne.symm hw)
    simp [Equiv.swap_apply_of_ne_of_ne ha hb,complementRest,ha,hb]
  rw [eq]
  exact (prob_complementRest e H hw).trans (prob_complement e D _)

end PercolationRSW.PairColor
