-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairColorPerm

@[expose] public section

/-!
# Restricting windows to independent sets of sites

Restricting the vertices of each window graph preserves every consecutive
cut. In particular the first slot can be confined to a set S and all the
others confined to its complement. Its probability then factors out.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.PairColor

open MeasureTheory ArmSweep.Envelope ArmSweep.Envelope.Subdivision
open scoped Classical

variable {V ι : Type} {j : ℕ} {T : PeriodicTriangulation} {R : Rectangle V}
  {p : List V} {S : Finset V} {ω : V → Bool} {c : Bool}

def within (R : Rectangle V) (S : Finset V) : Rectangle V where
  graph := {
    Adj := fun a b => R.graph.Adj a b ∧ a ∈ S ∧ b ∈ S
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  inner := R.inner ∩ S
  outer := R.outer ∩ S

theorem proper_within :
    Proper (within R S) p ↔ Proper R p ∧ ∀ v ∈ p, v ∈ S := by
  rw [proper_iff,proper_iff]
  constructor
  · rintro ⟨hn,hw,⟨x,⟨hx,hxs⟩,h₀⟩,⟨y,⟨hy,_⟩,h₁⟩,hf,hl⟩
    have sub : ∀ v ∈ p, v ∈ S := by
      intro v hv
      obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hv
      cases k with
      | zero =>
        rw [List.head?_eq_getElem?] at h₀
        rw [List.getElem?_eq_getElem hk] at h₀
        rwa [Option.some.inj h₀]
      | succ k => exact (hw k hk).2.2
    exact ⟨⟨hn,fun i hi => (hw i hi).1,⟨x,hx,h₀⟩,⟨y,hy,h₁⟩,
      fun v hv h => hf v hv ⟨h,sub v hv⟩,fun v hv h => hl v hv ⟨h,sub v hv⟩⟩,sub⟩
  · rintro ⟨⟨hn,hw,⟨x,hx,h₀⟩,⟨y,hy,h₁⟩,hf,hl⟩,sub⟩
    exact ⟨hn,fun i hi => ⟨hw i hi,sub _ (List.getElem_mem ..),sub _ (List.getElem_mem ..)⟩,
      ⟨x,⟨hx,sub _ (List.mem_of_mem_head? h₀)⟩,h₀⟩,
      ⟨y,⟨hy,sub _ (List.mem_of_mem_getLast? h₁)⟩,h₁⟩,
      fun v hv h => hf v hv h.1,fun v hv h => hl v hv h.1⟩

theorem mono_within :
    Mono (within R S) ω c p ↔ Mono R ω c p ∧ ∀ v ∈ p, v ∈ S :=
  ⟨fun h => ⟨⟨(proper_within.mp h.proper).1,h.color⟩,(proper_within.mp h.proper).2⟩,
    fun h => ⟨proper_within.mpr ⟨h.1.proper,h.2⟩,h.1.color⟩⟩

theorem board_within (R : Rectangle V) (S : Finset V) :
    (board (within R S)).graph ≤ (board R).graph := by
  intro u v h
  cases u <;> cases v
  · contradiction
  · exact ⟨h.1,SimpleGraph.edgeSet_mono (show (within R S).graph ≤ R.graph from
      fun _ _ e => e.1) h.2⟩
  · exact ⟨h.1,SimpleGraph.edgeSet_mono (show (within R S).graph ≤ R.graph from
      fun _ _ e => e.1) h.2⟩
  · contradiction

theorem Adjacent.within {D : ι → Rectangle V} {a b : ι} {B : Banks (board R)}
    (H : Adjacent D a b B) (U : ι → Finset V) :
    Adjacent (fun i => within (D i) (U i)) a b B := by
  refine ⟨fun i => (board_within _ _).trans (H.edges i),fun p hp hd => ?_⟩
  obtain ⟨hc,ha⟩ := H.cut p (fun k => (proper_within.mp (hp k)).1) hd
  exact ⟨hc,fun i h₁ h₂ v hv => ha i h₁ h₂ v hv.1⟩

theorem Consecutive.within {D : Fin j → Rectangle V}
    (H : Consecutive D) (U : Fin j → Finset V) :
    Consecutive (fun i => within (D i) (U i)) := by
  intro a b h
  obtain ⟨R,B,g⟩ := H a b h
  exact ⟨R,B,g.within U⟩

theorem Consecutive.tail {D : Fin (j+1) → Rectangle V}
    (H : Consecutive D) : Consecutive (D ∘ Fin.succ) := by
  intro a b h
  obtain ⟨R,B,g⟩ := H a.succ b.succ (congrArg Nat.succ h)
  refine ⟨R,B,fun i => g.edges i.succ,fun p hp hd => ?_⟩
  obtain ⟨hc,ha⟩ := g.cut p (fun k => by cases k; exact hp false; exact hp true) hd
  exact ⟨hc,fun i h₁ h₂ => ha i.succ (fun e => h₁ (Fin.succ_injective _ e))
    (fun e => h₂ (Fin.succ_injective _ e))⟩

variable (e : V ↪ T.V)

def inside (e : V ↪ T.V) (R : Rectangle V) (S : Finset V) (c : Bool) :=
  {ω : T.V → Bool | ∃ p, Mono R (ω ∘ e) c p ∧ ∀ v ∈ p, v ∈ S}

theorem inside_dep (R : Rectangle V) (S : Finset V) (c : Bool) :
    DependsOnFinset (inside e R S c) (S.map e) := by
  intro ω σ he
  have eq (p : List V) (hs : ∀ v ∈ p, v ∈ S) :
      Mono R (ω ∘ e) c p ↔ Mono R (σ ∘ e) c p := by
    have h (v) (hv : v ∈ p) : (ω ∘ e) v = (σ ∘ e) v :=
      he _ (Finset.mem_map.mpr ⟨v,hs v hv,rfl⟩)
    exact ⟨fun m => ⟨m.proper,fun v hv => (h v hv).symm.trans (m.color v hv)⟩,
      fun m => ⟨m.proper,fun v hv => (h v hv).trans (m.color v hv)⟩⟩
  exact ⟨fun ⟨p,h,hs⟩ => ⟨p,(eq p hs).mp h,hs⟩,fun ⟨p,h,hs⟩ => ⟨p,(eq p hs).mpr h,hs⟩⟩

theorem inside_prob (R : Rectangle V) (S : Finset V) (c d : Bool) :
    T.critMeasure.real (inside e R S c) = T.critMeasure.real (inside e R S d) := by
  by_cases h : c = d
  · rw [h]
  have hd : d = (!c) := by cases c <;> cases d <;> simp_all
  subst d
  have eq : inside e R S c = flipConfig ⁻¹' inside e R S (!c) := by
    ext ω
    constructor
    · rintro ⟨p,hp,hs⟩
      exact ⟨p,⟨hp.proper,fun v hv => congrArg Bool.not (hp.color v hv)⟩,hs⟩
    · rintro ⟨p,hp,hs⟩
      exact ⟨p,⟨hp.proper,fun v hv => Bool.not_inj_iff.mp (hp.color v hv)⟩,hs⟩
  rw [eq]
  exact critMeasure_flip_eq T (inside_dep e _ _ _)

def outside (e : V ↪ T.V) (D : Fin j → Rectangle V) (S : Finset V) (w : Fin j → Bool) :=
  {ω : T.V → Bool | ∃ L, Runs D (ω ∘ e) w L ∧ ∀ i, ∀ v ∈ L i, v ∉ S}

variable [Fintype V]

theorem outside_dep (D : Fin j → Rectangle V) (S : Finset V) (w : Fin j → Bool) :
    DependsOnFinset (outside e D S w) (Sᶜ.map e) := by
  intro ω σ he
  have eq (L : Fin j → List V) (hs : ∀ i, ∀ v ∈ L i, v ∉ S) :
      Runs D (ω ∘ e) w L ↔ Runs D (σ ∘ e) w L := by
    have h (i v) (hv : v ∈ L i) : (ω ∘ e) v = (σ ∘ e) v :=
      he _ (Finset.mem_map.mpr ⟨v,Finset.mem_compl.mpr (hs i v hv),rfl⟩)
    exact ⟨fun m => ⟨fun i => ⟨(m.mono i).proper,fun v hv =>
        (h i v hv).symm.trans ((m.mono i).color v hv)⟩,m.disjoint⟩,
      fun m => ⟨fun i => ⟨(m.mono i).proper,fun v hv =>
        (h i v hv).trans ((m.mono i).color v hv)⟩,m.disjoint⟩⟩
  exact ⟨fun ⟨L,h,hs⟩ => ⟨L,(eq L hs).mp h,hs⟩,fun ⟨L,h,hs⟩ => ⟨L,(eq L hs).mpr h,hs⟩⟩

theorem factor {A : Set (T.V → Bool)} {D : Fin j → Rectangle V} {w : Fin j → Bool}
    (hA : DependsOnFinset A (S.map e)) :
    T.critMeasure.real (A ∩ outside e D S w) =
      T.critMeasure.real A * T.critMeasure.real (outside e D S w) := by
  apply percMeasure_inter_eq_mul_of_disjoint T _ _ hA (outside_dep e D S w)
  refine Finset.disjoint_left.mpr ?_
  intro v hv hv'
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
  obtain ⟨t,ht,he⟩ := Finset.mem_map.mp hv'
  exact Finset.mem_compl.mp ht (e.injective he ▸ hu)

/-- The first path stays on S and the remaining paths stay off S. -/
def split (D : Fin (j+1) → Rectangle V) (S : Finset V) (i : Fin (j+1)) :=
  within (D i) (if i = 0 then S else Sᶜ)

theorem Consecutive.split {D : Fin (j+1) → Rectangle V}
    (H : Consecutive D) (S : Finset V) : Consecutive (split D S) :=
  H.within (fun i => if i = 0 then S else Sᶜ)

omit [Fintype V] in
theorem runs_cons {D : Fin (j+1) → Rectangle V} {w : Fin (j+1) → Bool}
    {L : Fin j → List V} (h : Mono (D 0) ω (w 0) p)
    (g : Runs (D ∘ Fin.succ) ω (w ∘ Fin.succ) L)
    (apart : ∀ i, p.Disjoint (L i)) :
    Runs D ω w (Fin.cons p L) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => simpa using h
    | succ i => simpa using g.mono i
  · intro i k ne
    cases i using Fin.cases <;> cases k using Fin.cases
    · contradiction
    · simpa using apart _
    · simpa using (apart _).symm
    · simp only [Fin.cons_succ]
      exact g.disjoint (fun eq => ne (congrArg Fin.succ eq))

theorem split_event (D : Fin (j+1) → Rectangle V) (S : Finset V) (w : Fin (j+1) → Bool) :
    event e (split D S) w =
      inside e (D 0) S (w 0) ∩ outside e (D ∘ Fin.succ) S (w ∘ Fin.succ) := by
  ext ω
  constructor
  · rintro ⟨L,hL⟩
    have m (i) := mono_within.mp (hL.mono i)
    refine ⟨⟨L 0,(m 0).1,by simpa using (m 0).2⟩,L ∘ Fin.succ,
      ⟨fun i => (m i.succ).1,fun i k ne => hL.disjoint
        (fun eq => ne (Fin.succ_injective _ eq))⟩,fun i => ?_⟩
    simpa using (m i.succ).2
  · rintro ⟨⟨p,hp,hs⟩,L,hL,hout⟩
    have r := runs_cons (D := D) (w := w) hp hL
      (fun i v hv hv' => hout i v hv' (hs v hv))
    refine ⟨_,⟨fun i => mono_within.mpr ⟨r.mono i,?_⟩,r.disjoint⟩⟩
    cases i using Fin.cases with
    | zero => simpa using hs
    | succ i => simpa using hout i

theorem split_prob (D : Fin (j+1) → Rectangle V) (S : Finset V) (w : Fin (j+1) → Bool) :
    T.critMeasure.real (event e (split D S) w) =
      T.critMeasure.real (inside e (D 0) S true) *
      T.critMeasure.real (outside e (D ∘ Fin.succ) S (w ∘ Fin.succ)) := by
  rw [split_event, factor e (inside_dep e _ _ _), inside_prob e _ _ (w 0) true]

/-- A spare first crossing gives a free choice of each color of the tail.
The common factor can be zero, and we do not divide by it. -/
theorem outside_weighted {D : Fin (j+1) → Rectangle V} (H : Consecutive D)
    (S : Finset V) (u v : Fin j → Bool) :
    T.critMeasure.real (inside e (D 0) S true) *
        T.critMeasure.real (outside e (D ∘ Fin.succ) S u) =
      T.critMeasure.real (inside e (D 0) S true) *
        T.critMeasure.real (outside e (D ∘ Fin.succ) S v) := by
  let f := fun w => T.critMeasure.real (inside e (D 0) S true) *
    T.critMeasure.real (outside e (D ∘ Fin.succ) S w)
  have step (w : Fin j → Bool) (i : Fin j) :
      f w = f (Function.update w i (v i)) := by
    let z : Fin (j+1) → Bool := Fin.cons (v i) w
    have h := (H.split S).invariant e 0 i.succ z
    dsimp only at h
    have a : z ∘ Fin.succ = w := by funext k; simp [z]
    have b : (z ∘ Equiv.swap 0 i.succ) ∘ Fin.succ = Function.update w i (v i) := by
      funext k
      by_cases hk : k = i
      · simp [hk,z]
      have ne : k.succ ≠ i.succ := fun eq => hk (Fin.succ_injective _ eq)
      simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero k) ne,z,hk]
    rwa [split_prob,split_prob,a,b] at h
  have reach (n : ℕ) (hn : n ≤ j) :
      ∃ w, f u = f w ∧ ∀ k : Fin j, k.val < n → w k = v k := by
    induction n with
    | zero => exact ⟨u,rfl,fun k hk => (Nat.not_lt_zero _ hk).elim⟩
    | succ n ih =>
      obtain ⟨w,he,hw⟩ := ih (by omega)
      let i : Fin j := ⟨n,hn⟩
      refine ⟨_,he.trans (step w i),fun k hk => ?_⟩
      by_cases h : k = i
      · simp [h]
      rw [Function.update_of_ne h]
      exact hw k (lt_of_le_of_ne (Nat.le_of_lt_succ hk) (fun e' => h (Fin.ext e')))
  obtain ⟨w,he,hw⟩ := reach j le_rfl
  have eq : w = v := funext fun k => hw k k.isLt
  rwa [eq] at he

end PercolationRSW.PairColor
