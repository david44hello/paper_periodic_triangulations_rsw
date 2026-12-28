-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import PercolationRSW.HarrisFKG

@[expose] public section

/-!
# Hex duality and a conditional ordered-colour identity

The dual walk proves Hex for triangulated disk quadrilaterals.
The ordered-colour argument in this file uses the selection and
stability assumptions of `PlanarRectCrossingSystem`.
-/

namespace PercolationRSW

open scoped BigOperators Classical

/-! ### 1. Finite Oriented Triangulated Disk and Lemma 2.20 (`lem:hex-indicator`) -/

/-- A **finite oriented triangulated disk** `D` with boundary cycle `bdry` partitioned into
four successive arcs `I₁, I₂, I₃, I₄` sharing four strictly distinct corner vertices. -/
structure TriangulatedDiskQuad where
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  G : SimpleGraph V
  [decAdj : DecidableRel G.Adj]
  F : Type
  [fintypeF : Fintype F]
  [decEqF : DecidableEq F]
  verts : F → Fin 3 → V
  verts_injective : ∀ t : F, Function.Injective (verts t)
  verts_adj : ∀ (t : F) (i j : Fin 3), i ≠ j → G.Adj (verts t i) (verts t j)
  bdry : List V
  bdry_len : 4 ≤ bdry.length
  bdry_nodup : bdry.Nodup
  c₁ : ℕ
  c₂ : ℕ
  c₃ : ℕ
  hc₁ : 0 < c₁
  hc₂ : c₁ < c₂
  hc₃ : c₂ < c₃
  hc₄ : c₃ < bdry.length
  oriented_edge_unique : ∀ {t₁ t₂ : F} {j₁ j₂ : Fin 3},
    verts t₁ (j₁ + 1) = verts t₂ (j₂ + 1) → verts t₁ (j₁ + 2) = verts t₂ (j₂ + 2) →
    t₁ = t₂ ∧ j₁ = j₂
  side_interior_or_bdry : ∀ (t : F) (j : Fin 3),
    (∃ (t' : F) (k : Fin 3),
      verts t' (k + 1) = verts t (j + 2) ∧ verts t' (k + 2) = verts t (j + 1)) ∨
    (∃ i : Fin bdry.length,
      verts t (j + 1) = bdry[(i.val + 1) % bdry.length]'(Nat.mod_lt _ (by omega)) ∧
      verts t (j + 2) = bdry[i.val])
  bdry_edge_has_face : ∀ i : Fin bdry.length,
    ∃ (t : F) (j : Fin 3),
      verts t (j + 1) = bdry[(i.val + 1) % bdry.length]'(Nat.mod_lt _ (by omega)) ∧
      verts t (j + 2) = bdry[i.val]
  bdry_edge_no_ext : ∀ i : Fin bdry.length,
    ¬ ∃ (t : F) (j : Fin 3),
      verts t (j + 1) = bdry[i.val] ∧
      verts t (j + 2) = bdry[(i.val + 1) % bdry.length]'(Nat.mod_lt _ (by omega))

attribute [instance] TriangulatedDiskQuad.fintypeV TriangulatedDiskQuad.decEqV
  TriangulatedDiskQuad.decAdj TriangulatedDiskQuad.fintypeF TriangulatedDiskQuad.decEqF

namespace TriangulatedDiskQuad

def arc1 (D : TriangulatedDiskQuad) : Finset D.V :=
  (Finset.univ.filter fun i : Fin D.bdry.length => i.val ≤ D.c₁).image (fun i => D.bdry[i.val])

def arc2 (D : TriangulatedDiskQuad) : Finset D.V :=
  (Finset.univ.filter fun i : Fin D.bdry.length => D.c₁ ≤ i.val ∧ i.val ≤ D.c₂).image
    (fun i => D.bdry[i.val])

def arc3 (D : TriangulatedDiskQuad) : Finset D.V :=
  (Finset.univ.filter fun i : Fin D.bdry.length => D.c₂ ≤ i.val ∧ i.val ≤ D.c₃).image
    (fun i => D.bdry[i.val])

def arc4 (D : TriangulatedDiskQuad) : Finset D.V :=
  (Finset.univ.filter fun i : Fin D.bdry.length => D.c₃ ≤ i.val ∨ i.val = 0).image
    (fun i => D.bdry[i.val])

def HasMonoPath (D : TriangulatedDiskQuad) (ω : D.V → Bool) (c : Bool)
    (A B : Finset D.V) : Prop :=
  ∃ l : List D.V, l ≠ [] ∧ IsVertexWalk D.G l ∧
    (∀ v ∈ l, ω v = c) ∧
    (∃ u ∈ l.head?, u ∈ A) ∧ (∃ w ∈ l.getLast?, w ∈ B)

def HasPathIn (D : TriangulatedDiskQuad) (X A B : Finset D.V) : Prop :=
  ∃ l : List D.V, l ≠ [] ∧ IsVertexWalk D.G l ∧
    (∀ v ∈ l, v ∈ X) ∧
    (∃ u ∈ l.head?, u ∈ A) ∧ (∃ w ∈ l.getLast?, w ∈ B)

lemma disjoint_arc1_arc3 (D : TriangulatedDiskQuad) : Disjoint D.arc1 D.arc3 := by
  rw [Finset.disjoint_left]
  intro v hv1 hv3
  simp only [arc1, arc3, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv3
  rcases hv1 with ⟨i, hi, rfl⟩
  rcases hv3 with ⟨j, ⟨hj1, _⟩, hij⟩
  have heq : i.val = j.val := (D.bdry_nodup.getElem_inj_iff).mp hij.symm
  have := D.hc₂
  omega

lemma disjoint_arc2_arc4 (D : TriangulatedDiskQuad) : Disjoint D.arc2 D.arc4 := by
  rw [Finset.disjoint_left]
  intro v hv2 hv4
  simp only [arc2, arc4, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv2 hv4
  rcases hv2 with ⟨i, ⟨hi1, hi2⟩, rfl⟩
  rcases hv4 with ⟨j, hj, hij⟩
  have heq : i.val = j.val := (D.bdry_nodup.getElem_inj_iff).mp hij.symm
  have := D.hc₁
  have := D.hc₃
  omega

section HexProof

/-- General finite partial-injection termination: starting from `x₀ ∈ S` with no predecessor in
`S`, iterating an injective partial map `step : α → Option α` on a finite type `α` produces a
nonempty chain ending at an element `x_end ∈ S` with `step x_end = none`. -/
private lemma exists_terminal_chain {α : Type*} [Fintype α] {S : Set α}
    (step : α → Option α)
    (hclosed : ∀ x ∈ S, ∀ y, step x = some y → y ∈ S)
    (hinj : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ y, step x₁ = some y → step x₂ = some y → x₁ = x₂)
    {x₀ : α} (hx₀ : x₀ ∈ S) (hstart : ∀ x ∈ S, step x ≠ some x₀) :
    ∃ L : List α, L ≠ [] ∧ L.head? = some x₀ ∧
      (∀ x ∈ L, x ∈ S) ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length), step L[i] = some L[i + 1]) ∧
      ∃ x_end ∈ L.getLast?, step x_end = none := by
  -- Build longest chain up to length `n`:
  let rec go : ℕ → List α → List α
    | 0, acc => acc
    | n + 1, acc =>
      match acc.getLast? with
      | none => acc
      | some x =>
        match step x with
        | none => acc
        | some y => go n (acc ++ [y])
  -- Use strong induction on `Fintype.card α - L.length`.
  suffices ∀ (n : ℕ) (L : List α),
      L ≠ [] → L.head? = some x₀ → L.Nodup →
      (∀ x ∈ L, x ∈ S) →
      (∀ (i : ℕ) (hi : i + 1 < L.length), step L[i] = some L[i + 1]) →
      Fintype.card α - L.length ≤ n →
      ∃ L' : List α, L' ≠ [] ∧ L'.head? = some x₀ ∧
        (∀ x ∈ L', x ∈ S) ∧
        (∀ (i : ℕ) (hi : i + 1 < L'.length), step L'[i] = some L'[i + 1]) ∧
        ∃ x_end ∈ L'.getLast?, step x_end = none by
    exact this (Fintype.card α) [x₀] (by simp) (by simp) (by simp) (by simp [hx₀])
      (by intro i hi; simp at hi) (by omega)
  intro n
  induction n with
  | zero =>
    intro L hne hhead hnodup hS hstep hlen
    have hcard : L.length ≤ Fintype.card α := hnodup.length_le_card
    rcases List.exists_mem_of_ne_nil L hne with ⟨_, _⟩
    have hlast_ne : L.getLast? ≠ none := by simp [hne]
    rcases Option.ne_none_iff_exists'.mp hlast_ne with ⟨x_last, hx_last⟩
    have hx_mem : x_last ∈ L := List.mem_of_getLast? hx_last
    cases hst : step x_last with
    | none => exact ⟨L, hne, hhead, hS, hstep, x_last, by simp [hx_last], hst⟩
    | some y =>
      -- `y` cannot be in `L`, contradicting `L.length = Fintype.card α`!
      have hy_not_mem : y ∉ L := by
        intro hyL
        rcases List.mem_iff_getElem.mp hyL with ⟨idx, hidx, rfl⟩
        by_cases hidx0 : idx = 0
        · subst hidx0
          have h0 : L[0]'(by omega) = x₀ := by
            have := List.head?_eq_some_iff.mp hhead
            rcases this with ⟨tl, rfl⟩; rfl
          exact hstart x_last (hS x_last hx_mem) (h0 ▸ hst)
        · have hprev := hstep (idx - 1) (by omega)
          have hsub : idx - 1 + 1 = idx := by omega
          simp only [hsub] at hprev
          have heq : L[idx - 1]'(by omega) = x_last :=
            hinj _ (hS _ (List.getElem_mem _)) x_last (hS x_last hx_mem) _ hprev hst
          have hlast_idx : L[L.length - 1]'(by omega) = x_last := by
            rw [List.getLast?_eq_getElem?] at hx_last
            simp [List.getElem?_eq_getElem (by omega : L.length - 1 < L.length)] at hx_last
            exact hx_last
          have hidx_eq : idx - 1 = L.length - 1 :=
            (hnodup.getElem_inj_iff).mp (heq.trans hlast_idx.symm)
          omega
      have hnodup' : (y :: L).Nodup := List.nodup_cons.mpr ⟨hy_not_mem, hnodup⟩
      have hcard' : (y :: L).length ≤ Fintype.card α := hnodup'.length_le_card
      simp only [List.length_cons] at hcard'
      omega
  | succ n ih =>
    intro L hne hhead hnodup hS hstep hlen
    have hlast_ne : L.getLast? ≠ none := by simp [hne]
    rcases Option.ne_none_iff_exists'.mp hlast_ne with ⟨x_last, hx_last⟩
    have hx_mem : x_last ∈ L := List.mem_of_getLast? hx_last
    cases hst : step x_last with
    | none => exact ⟨L, hne, hhead, hS, hstep, x_last, by simp [hx_last], hst⟩
    | some y =>
      have hy_not_mem : y ∉ L := by
        intro hyL
        rcases List.mem_iff_getElem.mp hyL with ⟨idx, hidx, rfl⟩
        by_cases hidx0 : idx = 0
        · subst hidx0
          have h0 : L[0]'(by omega) = x₀ := by
            rcases List.head?_eq_some_iff.mp hhead with ⟨tl, rfl⟩; rfl
          exact hstart x_last (hS x_last hx_mem) (h0 ▸ hst)
        · have hprev := hstep (idx - 1) (by omega)
          have hsub : idx - 1 + 1 = idx := by omega
          simp only [hsub] at hprev
          have heq : L[idx - 1]'(by omega) = x_last :=
            hinj _ (hS _ (List.getElem_mem _)) x_last (hS x_last hx_mem) _ hprev hst
          have hlast_idx : L[L.length - 1]'(by omega) = x_last := by
            rw [List.getLast?_eq_getElem?] at hx_last
            simp [List.getElem?_eq_getElem (by omega : L.length - 1 < L.length)] at hx_last
            exact hx_last
          have hidx_eq : idx - 1 = L.length - 1 :=
            (hnodup.getElem_inj_iff).mp (heq.trans hlast_idx.symm)
          omega
      have hcard : L.length < Fintype.card α := by
        have := (List.nodup_cons.mpr ⟨hy_not_mem, hnodup⟩).length_le_card
        simp only [List.length_cons] at this; omega
      refine ih (L ++ [y]) (by simp) ?_ ?_ ?_ ?_ (by simp; omega)
      · rcases List.head?_eq_some_iff.mp hhead with ⟨tl, rfl⟩; simp
      · exact List.nodup_append.mpr ⟨hnodup, List.nodup_singleton _,
          fun a ha b hb hab => by simp at hb; subst hb; exact hy_not_mem (hab ▸ ha)⟩
      · intro z hz
        rcases List.mem_append.mp hz with hzL | hzy
        · exact hS z hzL
        · simp at hzy; exact hzy ▸ hclosed x_last (hS x_last hx_mem) y hst
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hilt : i + 1 < L.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
          exact hstep i hilt
        · have hi_eq : i = L.length - 1 := by omega
          subst hi_eq
          have hlast_idx : L[L.length - 1]'(by omega) = x_last := by
            rw [List.getLast?_eq_getElem?] at hx_last
            simp [List.getElem?_eq_getElem (by omega : L.length - 1 < L.length)] at hx_last
            exact hx_last
          rw [List.getElem_append_left (by omega), hlast_idx]
          have hsub : L.length - 1 + 1 = L.length := by omega
          simp only [hsub, List.getElem_append_right (le_refl L.length), Nat.sub_self,
            List.getElem_singleton]
          exact hst

private def fanArc (D : TriangulatedDiskQuad) (i : Fin D.bdry.length) : Fin 4 :=
  if i.val < D.c₁ then 0
  else if i.val < D.c₂ then 1
  else if i.val < D.c₃ then 2
  else 3

private abbrev AugV (D : TriangulatedDiskQuad) := Sum D.V (Fin 4)
private abbrev AugF (D : TriangulatedDiskQuad) := Sum D.F (Sum (Fin D.bdry.length) (Fin 4))

private def augCol (D : TriangulatedDiskQuad) (ω : D.V → Bool) : AugV D → Bool
  | Sum.inl v => ω v
  | Sum.inr 0 => true
  | Sum.inr 1 => false
  | Sum.inr 2 => true
  | Sum.inr 3 => false

private def cornerIdx (D : TriangulatedDiskQuad) : Fin 4 → Fin D.bdry.length
  | 0 => ⟨0, by have := D.bdry_len; omega⟩
  | 1 => ⟨D.c₁, by have := D.hc₂; have := D.hc₃; have := D.hc₄; omega⟩
  | 2 => ⟨D.c₂, by have := D.hc₃; have := D.hc₄; omega⟩
  | 3 => ⟨D.c₃, D.hc₄⟩

private def augVerts (D : TriangulatedDiskQuad) : AugF D → Fin 3 → AugV D
  | Sum.inl t => fun j => Sum.inl (D.verts t j)
  | Sum.inr (Sum.inl i) =>
      ![Sum.inl (D.bdry[i.val]),
        Sum.inl (D.bdry[(i.val + 1) % D.bdry.length]'(Nat.mod_lt _ (by have := D.bdry_len; omega))),
        Sum.inr (fanArc D i)]
  | Sum.inr (Sum.inr 0) => ![Sum.inr 0, Sum.inr 3, Sum.inl (D.bdry[(cornerIdx D 0).val])]
  | Sum.inr (Sum.inr 1) => ![Sum.inr 1, Sum.inr 0, Sum.inl (D.bdry[(cornerIdx D 1).val])]
  | Sum.inr (Sum.inr 2) => ![Sum.inr 2, Sum.inr 1, Sum.inl (D.bdry[(cornerIdx D 2).val])]
  | Sum.inr (Sum.inr 3) => ![Sum.inr 3, Sum.inr 2, Sum.inl (D.bdry[(cornerIdx D 3).val])]

private def augSide (D : TriangulatedDiskQuad) (d : AugF D × Fin 3) : AugV D × AugV D :=
  (augVerts D d.1 (d.2 + 1), augVerts D d.1 (d.2 + 2))

private def isOuterDart (D : TriangulatedDiskQuad) (d : AugF D × Fin 3) : Prop :=
  ∃ k : Fin 4, d = (Sum.inr (Sum.inr k), 2)

/-- Explicit lookup of the directed side of each augmented dart (avoids slow matrix simp). -/
private lemma augSide_fan (D : TriangulatedDiskQuad) (i : Fin D.bdry.length) (j : Fin 3) :
    augSide D (Sum.inr (Sum.inl i), j) =
      match j with
      | 0 => (Sum.inl (D.bdry[(i.val + 1) % D.bdry.length]'(Nat.mod_lt _ (by have := D.bdry_len; omega))),
              Sum.inr (fanArc D i))
      | 1 => (Sum.inr (fanArc D i), Sum.inl (D.bdry[i.val]))
      | 2 => (Sum.inl (D.bdry[i.val]),
              Sum.inl (D.bdry[(i.val + 1) % D.bdry.length]'(Nat.mod_lt _ (by have := D.bdry_len; omega)))) := by
  fin_cases j <;> rfl

private lemma augSide_corner (D : TriangulatedDiskQuad) (k : Fin 4) (j : Fin 3) :
    augSide D (Sum.inr (Sum.inr k), j) =
      match k, j with
      | 0, 0 => (Sum.inr 3, Sum.inl (D.bdry[0]'(by have := D.bdry_len; omega)))
      | 0, 1 => (Sum.inl (D.bdry[0]'(by have := D.bdry_len; omega)), Sum.inr 0)
      | 0, 2 => (Sum.inr 0, Sum.inr 3)
      | 1, 0 => (Sum.inr 0, Sum.inl (D.bdry[D.c₁]'(by have := D.hc₂; have := D.hc₃; have := D.hc₄; omega)))
      | 1, 1 => (Sum.inl (D.bdry[D.c₁]'(by have := D.hc₂; have := D.hc₃; have := D.hc₄; omega)), Sum.inr 1)
      | 1, 2 => (Sum.inr 1, Sum.inr 0)
      | 2, 0 => (Sum.inr 1, Sum.inl (D.bdry[D.c₂]'(by have := D.hc₃; have := D.hc₄; omega)))
      | 2, 1 => (Sum.inl (D.bdry[D.c₂]'(by have := D.hc₃; have := D.hc₄; omega)), Sum.inr 2)
      | 2, 2 => (Sum.inr 2, Sum.inr 1)
      | 3, 0 => (Sum.inr 2, Sum.inl (D.bdry[D.c₃]'D.hc₄))
      | 3, 1 => (Sum.inl (D.bdry[D.c₃]'D.hc₄), Sum.inr 3)
      | 3, 2 => (Sum.inr 3, Sum.inr 2) := by
  fin_cases k <;> fin_cases j <;> rfl

private lemma augSide_unique (D : TriangulatedDiskQuad) (d₁ d₂ : AugF D × Fin 3)
    (h : augSide D d₁ = augSide D d₂) : d₁ = d₂ := by
  have hn := D.bdry_len; have hc1 := D.hc₁; have hc2 := D.hc₂
  have hc3 := D.hc₃; have hc4 := D.hc₄
  rcases d₁ with ⟨f₁, j₁⟩; rcases d₂ with ⟨f₂, j₂⟩
  cases f₁ with
  | inl t₁ =>
    cases f₂ with
    | inl t₂ =>
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      simp only [augSide, augVerts, Sum.inl.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := D.oriented_edge_unique h1 h2; rfl
    | inr f₂ =>
      cases f₂ with
      | inl i₂ =>
        rw [augSide_fan] at h
        fin_cases j₂ <;> simp only [augSide, augVerts, Prod.mk.injEq] at h
        · cases h.2
        · cases h.1
        · exact (D.bdry_edge_no_ext i₂ ⟨t₁, j₁, Sum.inl.inj h.1, Sum.inl.inj h.2⟩).elim
      | inr k₂ =>
        rw [augSide_corner] at h
        fin_cases k₂ <;> fin_cases j₂ <;> simp only [augSide, augVerts, Prod.mk.injEq] at h <;>
          first | cases h.1 | cases h.2
  | inr f₁ =>
    cases f₂ with
    | inl t₂ =>
      cases f₁ with
      | inl i₁ =>
        rw [augSide_fan] at h
        fin_cases j₁ <;> simp only [augSide, augVerts, Prod.mk.injEq] at h
        · cases h.2
        · cases h.1
        · exact (D.bdry_edge_no_ext i₁ ⟨t₂, j₂, (Sum.inl.inj h.1).symm, (Sum.inl.inj h.2).symm⟩).elim
      | inr k₁ =>
        rw [augSide_corner] at h
        fin_cases k₁ <;> fin_cases j₁ <;> simp only [augSide, augVerts, Prod.mk.injEq] at h <;>
          first | cases h.1 | cases h.2
    | inr f₂ =>
      cases f₁ with
      | inl i₁ =>
        cases f₂ with
        | inl i₂ =>
          rw [augSide_fan, augSide_fan] at h
          fin_cases j₁ <;> fin_cases j₂ <;> simp only [Prod.mk.injEq] at h <;>
            first | cases h.1 | cases h.2 | skip
          · have heq := (D.bdry_nodup.getElem_inj_iff).mp (Sum.inl.inj h.1)
            have hi : i₁.val = i₂.val := by
              by_cases ha : i₁.val + 1 = D.bdry.length <;> by_cases hb : i₂.val + 1 = D.bdry.length
              · omega
              · rw [ha, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
              · rw [hb, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
              · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
            exact Prod.ext (congrArg (Sum.inr ∘ Sum.inl) (Fin.ext hi)) rfl
          · have hi := (D.bdry_nodup.getElem_inj_iff).mp (Sum.inl.inj h.2)
            exact Prod.ext (congrArg (Sum.inr ∘ Sum.inl) (Fin.ext hi)) rfl
          · have hi := (D.bdry_nodup.getElem_inj_iff).mp (Sum.inl.inj h.1)
            exact Prod.ext (congrArg (Sum.inr ∘ Sum.inl) (Fin.ext hi)) rfl
        | inr k₂ =>
          rw [augSide_fan, augSide_corner] at h
          fin_cases j₁ <;> fin_cases k₂ <;> fin_cases j₂ <;> simp only [Prod.mk.injEq] at h <;>
            first
            | cases h.1 | cases h.2
            | (have heq := (D.bdry_nodup.getElem_inj_iff).mp (Sum.inl.inj h.1)
               have hf := Sum.inr.inj h.2; unfold fanArc at hf
               by_cases hlast : i₁.val + 1 = D.bdry.length
               · rw [hlast, Nat.mod_self] at heq; split_ifs at hf <;> simp at hf <;> omega
               · rw [Nat.mod_eq_of_lt (by omega)] at heq; split_ifs at hf <;> simp at hf <;> omega)
            | (have heq := (D.bdry_nodup.getElem_inj_iff).mp (Sum.inl.inj h.2)
               have hf := Sum.inr.inj h.1; unfold fanArc at hf; split_ifs at hf <;> simp at hf <;> omega)
      | inr k₁ =>
        cases f₂ with
        | inl i₂ =>
          rw [augSide_corner, augSide_fan] at h
          fin_cases k₁ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp only [Prod.mk.injEq] at h <;>
            first
            | cases h.1 | cases h.2
            | (have heq := (D.bdry_nodup.getElem_inj_iff).mp (Sum.inl.inj h.1).symm
               have hf := (Sum.inr.inj h.2).symm; unfold fanArc at hf
               by_cases hlast : i₂.val + 1 = D.bdry.length
               · rw [hlast, Nat.mod_self] at heq; split_ifs at hf <;> simp at hf <;> omega
               · rw [Nat.mod_eq_of_lt (by omega)] at heq; split_ifs at hf <;> simp at hf <;> omega)
            | (have heq := (D.bdry_nodup.getElem_inj_iff).mp (Sum.inl.inj h.2).symm
               have hf := (Sum.inr.inj h.1).symm; unfold fanArc at hf; split_ifs at hf <;> simp at hf <;> omega)
        | inr k₂ =>
          rw [augSide_corner, augSide_corner] at h
          fin_cases j₁ <;> fin_cases j₂ <;> fin_cases k₁ <;> fin_cases k₂ <;>
            simp at h <;> exact Prod.ext rfl rfl

private lemma exists_opp_augDart (D : TriangulatedDiskQuad) (d : AugF D × Fin 3)
    (hout : ¬ isOuterDart D d) :
    ∃ d' : AugF D × Fin 3, ¬ isOuterDart D d' ∧ augSide D d' = (augSide D d).swap := by
  have hn := D.bdry_len; have hc1 := D.hc₁; have hc2 := D.hc₂
  have hc3 := D.hc₃; have hc4 := D.hc₄
  have hnot_inl : ∀ t k, ¬ isOuterDart D (Sum.inl t, k) := by rintro t k ⟨_, h⟩; simp at h
  have hnot_fan : ∀ i k, ¬ isOuterDart D (Sum.inr (Sum.inl i), k) := by rintro i k ⟨_, h⟩; simp at h
  have hnot_c0 : ∀ k, ¬ isOuterDart D (Sum.inr (Sum.inr k), 0) := by rintro k ⟨_, h⟩; simp at h
  have hnot_c1 : ∀ k, ¬ isOuterDart D (Sum.inr (Sum.inr k), 1) := by rintro k ⟨_, h⟩; simp at h
  rcases d with ⟨f, j⟩
  cases f with
  | inl t =>
    rcases D.side_interior_or_bdry t j with ⟨t', k, h1, h2⟩ | ⟨i, h1, h2⟩
    · refine ⟨(Sum.inl t', k), hnot_inl t' k, ?_⟩
      simp [augSide, augVerts, h1, h2]
    · refine ⟨(Sum.inr (Sum.inl i), 2), hnot_fan i 2, ?_⟩
      rw [augSide_fan]; simp [augSide, augVerts, h1, h2]
  | inr f =>
    cases f with
    | inl i =>
      fin_cases j
      · by_cases h1 : i.val + 1 = D.c₁
        · refine ⟨(Sum.inr (Sum.inr 1), 0), hnot_c0 1, ?_⟩
          rw [augSide_corner, augSide_fan]
          have hf : fanArc D i = 0 := by unfold fanArc; split_ifs <;> omega
          have hmod : (i.val + 1) % D.bdry.length = D.c₁ := by rw [h1, Nat.mod_eq_of_lt (by omega)]
          simp [hf, hmod]
        · by_cases h2 : i.val + 1 = D.c₂
          · refine ⟨(Sum.inr (Sum.inr 2), 0), hnot_c0 2, ?_⟩
            rw [augSide_corner, augSide_fan]
            have hf : fanArc D i = 1 := by unfold fanArc; split_ifs <;> omega
            have hmod : (i.val + 1) % D.bdry.length = D.c₂ := by rw [h2, Nat.mod_eq_of_lt (by omega)]
            simp [hf, hmod]
          · by_cases h3 : i.val + 1 = D.c₃
            · refine ⟨(Sum.inr (Sum.inr 3), 0), hnot_c0 3, ?_⟩
              rw [augSide_corner, augSide_fan]
              have hf : fanArc D i = 2 := by unfold fanArc; split_ifs <;> omega
              have hmod : (i.val + 1) % D.bdry.length = D.c₃ := by rw [h3, Nat.mod_eq_of_lt (by omega)]
              simp [hf, hmod]
            · by_cases h4 : i.val + 1 = D.bdry.length
              · refine ⟨(Sum.inr (Sum.inr 0), 0), hnot_c0 0, ?_⟩
                rw [augSide_corner, augSide_fan]
                have hf : fanArc D i = 3 := by unfold fanArc; split_ifs <;> omega
                have hmod : (i.val + 1) % D.bdry.length = 0 := by rw [h4, Nat.mod_self]
                simp [hf, hmod]
              · let i' : Fin D.bdry.length := ⟨i.val + 1, by omega⟩
                refine ⟨(Sum.inr (Sum.inl i'), 1), hnot_fan i' 1, ?_⟩
                rw [augSide_fan, augSide_fan]
                have hfa : fanArc D i' = fanArc D i := by unfold fanArc; dsimp only [i']; split_ifs <;> omega
                have hmod : (i.val + 1) % D.bdry.length = i'.val := Nat.mod_eq_of_lt (by omega)
                simp [hfa, hmod]
      · by_cases h0 : i.val = 0
        · refine ⟨(Sum.inr (Sum.inr 0), 1), hnot_c1 0, ?_⟩
          rw [augSide_corner, augSide_fan]
          have hf : fanArc D i = 0 := by unfold fanArc; split_ifs <;> omega
          simp [hf, h0]
        · by_cases h1 : i.val = D.c₁
          · refine ⟨(Sum.inr (Sum.inr 1), 1), hnot_c1 1, ?_⟩
            rw [augSide_corner, augSide_fan]
            have hf : fanArc D i = 1 := by unfold fanArc; split_ifs <;> omega
            simp [hf, h1]
          · by_cases h2 : i.val = D.c₂
            · refine ⟨(Sum.inr (Sum.inr 2), 1), hnot_c1 2, ?_⟩
              rw [augSide_corner, augSide_fan]
              have hf : fanArc D i = 2 := by unfold fanArc; split_ifs <;> omega
              simp [hf, h2]
            · by_cases h3 : i.val = D.c₃
              · refine ⟨(Sum.inr (Sum.inr 3), 1), hnot_c1 3, ?_⟩
                rw [augSide_corner, augSide_fan]
                have hf : fanArc D i = 3 := by unfold fanArc; split_ifs <;> omega
                simp [hf, h3]
              · let i' : Fin D.bdry.length := ⟨i.val - 1, by omega⟩
                refine ⟨(Sum.inr (Sum.inl i'), 0), hnot_fan i' 0, ?_⟩
                rw [augSide_fan, augSide_fan]
                have hfa : fanArc D i' = fanArc D i := by unfold fanArc; dsimp only [i']; split_ifs <;> omega
                have hmod : (i'.val + 1) % D.bdry.length = i.val := by
                  dsimp only [i']; rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.isLt]
                simp [hfa, hmod]
      · rcases D.bdry_edge_has_face i with ⟨t, k, h1, h2⟩
        refine ⟨(Sum.inl t, k), hnot_inl t k, ?_⟩
        rw [augSide_fan]; simp [augSide, augVerts, h1, h2]
    | inr k =>
      fin_cases k <;> fin_cases j
      · let i' : Fin D.bdry.length := ⟨D.bdry.length - 1, by omega⟩
        refine ⟨(Sum.inr (Sum.inl i'), 0), hnot_fan i' 0, ?_⟩
        rw [augSide_fan, augSide_corner]
        have hf : fanArc D i' = 3 := by unfold fanArc; dsimp only [i']; split_ifs <;> omega
        have hmod : (i'.val + 1) % D.bdry.length = 0 := by
          dsimp only [i']; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp [hf, hmod]
      · let i' : Fin D.bdry.length := ⟨0, by omega⟩
        refine ⟨(Sum.inr (Sum.inl i'), 1), hnot_fan i' 1, ?_⟩
        rw [augSide_fan, augSide_corner]
        have hf : fanArc D i' = 0 := by unfold fanArc; dsimp only [i']; split_ifs <;> omega
        simp [hf, i']
      · exact (hout ⟨0, rfl⟩).elim
      · let i' : Fin D.bdry.length := ⟨D.c₁ - 1, by omega⟩
        refine ⟨(Sum.inr (Sum.inl i'), 0), hnot_fan i' 0, ?_⟩
        rw [augSide_fan, augSide_corner]
        have hf : fanArc D i' = 0 := by unfold fanArc; dsimp only [i']; split_ifs <;> omega
        have hmod : (i'.val + 1) % D.bdry.length = D.c₁ := by
          dsimp only [i']; rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
        simp [hf, hmod]
      · let i' : Fin D.bdry.length := ⟨D.c₁, by omega⟩
        refine ⟨(Sum.inr (Sum.inl i'), 1), hnot_fan i' 1, ?_⟩
        rw [augSide_fan, augSide_corner]
        have hf : fanArc D i' = 1 := by unfold fanArc; dsimp only [i']; split_ifs <;> omega
        simp [hf, i']
      · exact (hout ⟨1, rfl⟩).elim
      · let i' : Fin D.bdry.length := ⟨D.c₂ - 1, by omega⟩
        refine ⟨(Sum.inr (Sum.inl i'), 0), hnot_fan i' 0, ?_⟩
        rw [augSide_fan, augSide_corner]
        have hf : fanArc D i' = 1 := by unfold fanArc; dsimp only [i']; split_ifs <;> omega
        have hmod : (i'.val + 1) % D.bdry.length = D.c₂ := by
          dsimp only [i']; rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
        simp [hf, hmod]
      · let i' : Fin D.bdry.length := ⟨D.c₂, by omega⟩
        refine ⟨(Sum.inr (Sum.inl i'), 1), hnot_fan i' 1, ?_⟩
        rw [augSide_fan, augSide_corner]
        have hf : fanArc D i' = 2 := by unfold fanArc; dsimp only [i']; split_ifs <;> omega
        simp [hf, i']
      · exact (hout ⟨2, rfl⟩).elim
      · let i' : Fin D.bdry.length := ⟨D.c₃ - 1, by omega⟩
        refine ⟨(Sum.inr (Sum.inl i'), 0), hnot_fan i' 0, ?_⟩
        rw [augSide_fan, augSide_corner]
        have hf : fanArc D i' = 2 := by unfold fanArc; dsimp only [i']; split_ifs <;> omega
        have hmod : (i'.val + 1) % D.bdry.length = D.c₃ := by
          dsimp only [i']; rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
        simp [hf, hmod]
      · let i' : Fin D.bdry.length := ⟨D.c₃, by omega⟩
        refine ⟨(Sum.inr (Sum.inl i'), 1), hnot_fan i' 1, ?_⟩
        rw [augSide_fan, augSide_corner]
        have hf : fanArc D i' = 3 := by unfold fanArc; dsimp only [i']; split_ifs <;> omega
        simp [hf, i']
      · exact (hout ⟨3, rfl⟩).elim

private noncomputable def oppAugDart (D : TriangulatedDiskQuad) (d : AugF D × Fin 3) :
    Option (AugF D × Fin 3) :=
  if h : isOuterDart D d then none
  else some (Classical.choose (exists_opp_augDart D d h))

private def exitSpoke (D : TriangulatedDiskQuad) (ω : D.V → Bool) (f : AugF D) (j : Fin 3) :
    Fin 3 :=
  if augCol D ω (augVerts D f j) then j + 2 else j + 1

private def enterSpoke (D : TriangulatedDiskQuad) (ω : D.V → Bool) (f : AugF D) (k : Fin 3) :
    Fin 3 :=
  if augCol D ω (augVerts D f k) then k + 1 else k + 2

private lemma exitSpoke_spec (D : TriangulatedDiskQuad) (ω : D.V → Bool) (f : AugF D) (j : Fin 3)
    (hW : augCol D ω (augVerts D f (j + 1)) = false)
    (hB : augCol D ω (augVerts D f (j + 2)) = true) :
    let k := exitSpoke D ω f j
    augCol D ω (augVerts D f (k + 1)) = true ∧
    augCol D ω (augVerts D f (k + 2)) = false ∧
    enterSpoke D ω f k = j := by
  unfold exitSpoke enterSpoke
  cases hc : augCol D ω (augVerts D f j)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : j + 1 + 1 = j + 2 := by fin_cases j <;> rfl
    have h2 : j + 1 + 2 = j := by fin_cases j <;> rfl
    rw [h1, h2, hW]; simp [hB, hc]
  · simp only [↓reduceIte]
    have h1 : j + 2 + 1 = j := by fin_cases j <;> rfl
    have h2 : j + 2 + 2 = j + 1 := by fin_cases j <;> rfl
    rw [h1, h2, hB]; simp [hc, hW]

/-- Every two distinct vertices `Sum.inl u` and `Sum.inl v` of the same augmented triangle
are adjacent in `D.G`. -/
private lemma augVerts_adj_inl (D : TriangulatedDiskQuad) (f : AugF D) (i j : Fin 3)
    {u v : D.V} (hu : augVerts D f i = Sum.inl u) (hv : augVerts D f j = Sum.inl v)
    (hne : u ≠ v) : D.G.Adj u v := by
  cases f with
  | inl t =>
    simp only [augVerts, Sum.inl.injEq] at hu hv
    have hij : i ≠ j := fun h => hne (hu.symm.trans (by rw [h]; exact hv))
    rw [← hu, ← hv]; exact D.verts_adj t i j hij
  | inr f =>
    cases f with
    | inl idx =>
      rcases D.bdry_edge_has_face idx with ⟨t, k, hk1, hk2⟩
      have hadj : D.G.Adj (D.bdry[(idx.val + 1) % D.bdry.length]'(Nat.mod_lt _ (by have := D.bdry_len; omega)))
          (D.bdry[idx.val]) := by
        rw [← hk1, ← hk2]
        exact D.verts_adj t (k + 1) (k + 2) (by fin_cases k <;> decide)
      fin_cases i <;> fin_cases j <;>
        simp [augVerts] at hu hv
      · exact (hne (hu.symm.trans hv)).elim
      · rw [← hu, ← hv]; exact hadj.symm
      · rw [← hu, ← hv]; exact hadj
      · exact (hne (hu.symm.trans hv)).elim
    | inr k =>
      fin_cases k <;> fin_cases i <;> fin_cases j <;>
        simp [augVerts] at hu hv <;>
        exact (hne (hu.symm.trans hv)).elim

/-- If an augmented triangle contains both `Sum.inr k` and `Sum.inl v`, then `v` belongs to `arc (k+1)`. -/
private lemma augVerts_arc_mem (D : TriangulatedDiskQuad) (f : AugF D) (i j : Fin 3)
    {k : Fin 4} {v : D.V} (hk : augVerts D f i = Sum.inr k) (hv : augVerts D f j = Sum.inl v) :
    (k = 0 → v ∈ D.arc1) ∧ (k = 1 → v ∈ D.arc2) ∧ (k = 2 → v ∈ D.arc3) ∧ (k = 3 → v ∈ D.arc4) := by
  have hn := D.bdry_len; have hc1 := D.hc₁; have hc2 := D.hc₂
  have hc3 := D.hc₃; have hc4 := D.hc₄
  cases f with
  | inl t => simp [augVerts] at hk
  | inr f =>
    cases f with
    | inl idx =>
      have hk' : k = fanArc D idx := by
        fin_cases i <;> simp [augVerts] at hk
        exact hk.symm
      have hv' : v = D.bdry[idx.val] ∨
          v = D.bdry[(idx.val + 1) % D.bdry.length]'(Nat.mod_lt _ (by omega)) := by
        fin_cases j <;> simp [augVerts] at hv
        · exact Or.inl hv.symm
        · exact Or.inr hv.symm
      subst hk'
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have hlt : idx.val < D.c₁ := by unfold fanArc at h; split_ifs at h <;> simp at h; omega
        rcases hv' with rfl | rfl
        · exact Finset.mem_image.mpr ⟨idx, by simp; omega, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨idx.val + 1, by omega⟩, by simp; omega, by
            simp [Nat.mod_eq_of_lt (by omega : idx.val + 1 < D.bdry.length)]⟩
      · have hrg : D.c₁ ≤ idx.val ∧ idx.val < D.c₂ := by
          unfold fanArc at h; split_ifs at h <;> simp at h; omega
        rcases hv' with rfl | rfl
        · exact Finset.mem_image.mpr ⟨idx, by simp; omega, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨idx.val + 1, by omega⟩, by simp; omega, by
            simp [Nat.mod_eq_of_lt (by omega : idx.val + 1 < D.bdry.length)]⟩
      · have hrg : D.c₂ ≤ idx.val ∧ idx.val < D.c₃ := by
          unfold fanArc at h; split_ifs at h <;> simp at h; omega
        rcases hv' with rfl | rfl
        · exact Finset.mem_image.mpr ⟨idx, by simp; omega, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨idx.val + 1, by omega⟩, by simp; omega, by
            simp [Nat.mod_eq_of_lt (by omega : idx.val + 1 < D.bdry.length)]⟩
      · have hrg : D.c₃ ≤ idx.val := by
          unfold fanArc at h; split_ifs at h <;> simp at h; omega
        rcases hv' with rfl | rfl
        · exact Finset.mem_image.mpr ⟨idx, by simp; omega, rfl⟩
        · by_cases hlast : idx.val + 1 = D.bdry.length
          · exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, by simp, by simp [hlast]⟩
          · exact Finset.mem_image.mpr ⟨⟨idx.val + 1, by omega⟩, by simp; omega, by
              simp [Nat.mod_eq_of_lt (by omega : idx.val + 1 < D.bdry.length)]⟩
    | inr c =>
      fin_cases c <;> fin_cases i <;> fin_cases j <;>
        simp [augVerts, cornerIdx] at hk hv
      all_goals
        subst hk; subst hv
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        all_goals cases h
        all_goals
          simp only [TriangulatedDiskQuad.arc1, TriangulatedDiskQuad.arc2,
            TriangulatedDiskQuad.arc3, TriangulatedDiskQuad.arc4, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and]
          first
          | exact ⟨⟨0, by omega⟩, by simp, rfl⟩
          | exact ⟨⟨D.c₁, by omega⟩, by simp; try omega, rfl⟩
          | exact ⟨⟨D.c₂, by omega⟩, by simp; try omega, rfl⟩
          | exact ⟨⟨D.c₃, by omega⟩, by simp; try omega, rfl⟩
          | exact ⟨⟨0, by omega⟩, Or.inr rfl, rfl⟩

/-- No augmented triangle contains both `Sum.inr 0` and `Sum.inr 2`, or both `Sum.inr 1` and `Sum.inr 3`. -/
private lemma augVerts_no_opp_ext (D : TriangulatedDiskQuad) (f : AugF D) (i j : Fin 3)
    {k₁ k₂ : Fin 4} (h1 : augVerts D f i = Sum.inr k₁) (h2 : augVerts D f j = Sum.inr k₂) :
    ¬ (k₁ = 0 ∧ k₂ = 2) ∧ ¬ (k₁ = 2 ∧ k₂ = 0) ∧ ¬ (k₁ = 1 ∧ k₂ = 3) ∧ ¬ (k₁ = 3 ∧ k₂ = 1) := by
  cases f with
  | inl t => simp [augVerts] at h1
  | inr f =>
    cases f with
    | inl idx =>
      have e1 : k₁ = fanArc D idx := by
        fin_cases i <;> simp [augVerts] at h1
        exact h1.symm
      have e2 : k₂ = fanArc D idx := by
        fin_cases j <;> simp [augVerts] at h2
        exact h2.symm
      rw [e1, e2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨ha, hb⟩ <;> rw [ha] at hb <;> cases hb
    | inr c =>
      fin_cases c <;> fin_cases i <;> fin_cases j <;>
        simp [augVerts] at h1 h2 <;>
        (subst h1; subst h2; decide)

/-- Deduplicate consecutive equal elements of a list. -/
private def dedupAdj {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x = y then dedupAdj (y :: rest) else x :: dedupAdj (y :: rest)

private lemma dedupAdj_ne_nil {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l ≠ [] → dedupAdj l ≠ []
  | [], h => (h rfl).elim
  | [_], _ => by simp [dedupAdj]
  | x :: y :: rest, _ => by
    unfold dedupAdj
    split_ifs
    · exact dedupAdj_ne_nil (by simp)
    · simp

private lemma dedupAdj_head? {α : Type*} [DecidableEq α] :
    ∀ (l : List α), (dedupAdj l).head? = l.head?
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    unfold dedupAdj
    split_ifs with h
    · subst h; exact dedupAdj_head? (x :: rest)
    · rfl

private lemma dedupAdj_getLast? {α : Type*} [DecidableEq α] :
    ∀ (l : List α), (dedupAdj l).getLast? = l.getLast?
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    unfold dedupAdj
    split_ifs
    · exact dedupAdj_getLast? (y :: rest)
    · have hne : dedupAdj (y :: rest) ≠ [] := dedupAdj_ne_nil (by simp)
      cases h : dedupAdj (y :: rest) with
      | nil => exact (hne h).elim
      | cons a as =>
        rw [List.getLast?_cons_cons, List.getLast?_cons_cons, ← h]
        exact dedupAdj_getLast? (y :: rest)

private lemma dedupAdj_mem {α : Type*} [DecidableEq α] :
    ∀ {l : List α} {a : α}, a ∈ dedupAdj l → a ∈ l
  | [], _, h => by simp [dedupAdj] at h
  | [x], _, h => by simpa [dedupAdj] using h
  | x :: y :: rest, a, h => by
    unfold dedupAdj at h
    split_ifs at h with hxy
    · exact List.mem_cons_of_mem x (dedupAdj_mem h)
    · rcases List.mem_cons.mp h with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (dedupAdj_mem hrest)

private lemma dedupAdj_isVertexWalk {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ {l : List V},
      (∀ (i : ℕ) (hi : i + 1 < l.length), l[i] = l[i + 1] ∨ G.Adj l[i] l[i + 1]) →
      IsVertexWalk G (dedupAdj l)
  | [], _ => fun i hi => by simp [dedupAdj] at hi
  | [_], _ => fun i hi => by simp [dedupAdj] at hi
  | x :: y :: rest, h => by
    have htail : ∀ (i : ℕ) (hi : i + 1 < (y :: rest).length),
        (y :: rest)[i] = (y :: rest)[i + 1] ∨ G.Adj (y :: rest)[i] (y :: rest)[i + 1] :=
      fun i hi => h (i + 1) (by simpa using hi)
    unfold dedupAdj
    split_ifs with hxy
    · exact dedupAdj_isVertexWalk G htail
    · intro i hi
      cases i with
      | zero =>
        have hhead : (dedupAdj (y :: rest))[0]'(by simpa using hi) = y := by
          have hh := dedupAdj_head? (y :: rest)
          rw [List.head?_eq_getElem?] at hh
          simp [List.getElem?_eq_getElem (by simpa using hi : 0 < (dedupAdj (y :: rest)).length)] at hh
          exact hh
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, hhead]
        rcases h 0 (by simp) with hEq | hadj
        · exact (hxy hEq).elim
        · exact hadj
      | succ i' =>
        simpa using dedupAdj_isVertexWalk G htail i' (by simpa using hi)

/-- Extract a primal monochromatic walk in `D.G` from `A` to `B` out of a list `seq : List (AugV D)`. -/
private lemma extract_mono_walk (D : TriangulatedDiskQuad) (ω : D.V → Bool) (c : Bool)
    (kStart kEnd : Fin 4) (hkne : kStart ≠ kEnd) (A B : Finset D.V)
    (seq : List (AugV D)) (hne : seq ≠ [])
    (hhead : seq.head? = some (Sum.inr kStart))
    (hlast : seq.getLast? = some (Sum.inr kEnd))
    (hcol : ∀ x ∈ seq, augCol D ω x = c)
    (honly : ∀ x ∈ seq, ∀ k : Fin 4, x = Sum.inr k → k = kStart ∨ k = kEnd)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < seq.length),
      seq[i] = seq[i + 1] ∨
        (∀ u v : D.V, seq[i] = Sum.inl u → seq[i + 1] = Sum.inl v → u ≠ v → D.G.Adj u v) ∧
        (∀ v : D.V, seq[i] = Sum.inr kStart → seq[i + 1] = Sum.inl v → v ∈ A) ∧
        (∀ v : D.V, seq[i] = Sum.inl v → seq[i + 1] = Sum.inr kEnd → v ∈ B) ∧
        ¬ (seq[i] = Sum.inr kStart ∧ seq[i + 1] = Sum.inr kEnd)) :
    D.HasMonoPath ω c A B := by
  have hlen_pos : 0 < seq.length := List.length_pos_iff.mpr hne
  have hlast_idx : seq[seq.length - 1]'(by omega) = Sum.inr kEnd := by
    rw [List.getLast?_eq_getElem?] at hlast
    simp [List.getElem?_eq_getElem (by omega : seq.length - 1 < seq.length)] at hlast
    exact hlast
  have h0_idx : seq[0]'hlen_pos = Sum.inr kStart := by
    rcases List.head?_eq_some_iff.mp hhead with ⟨tl, rfl⟩; rfl
  have hexEnd : ∃ j : ℕ, ∃ hj : j < seq.length, seq[j] = Sum.inr kEnd :=
    ⟨seq.length - 1, by omega, hlast_idx⟩
  let jEnd : ℕ := Nat.find hexEnd
  have hjEnd_spec := Nat.find_spec hexEnd
  have hjEnd_lt : jEnd < seq.length := hjEnd_spec.1
  have hjEnd_eq : seq[jEnd]'hjEnd_lt = Sum.inr kEnd := hjEnd_spec.2
  have hjEnd_min : ∀ r : ℕ, r < jEnd → ∀ hr : r < seq.length, seq[r]'hr ≠ Sum.inr kEnd :=
    fun r hr hrl hEq => Nat.find_min hexEnd hr ⟨hrl, hEq⟩
  have hjEnd_pos : 0 < jEnd := by
    by_contra h0
    have hje : jEnd = 0 := by omega
    have h0eq : Sum.inr kStart = (Sum.inr kEnd : AugV D) :=
      h0_idx.symm.trans (by simpa [hje] using hjEnd_eq)
    exact hkne (Sum.inr.inj h0eq)
  have hStartSet_ne : ((Finset.range jEnd).filter (fun i =>
      ∃ hi : i < seq.length, seq[i]'hi = Sum.inr kStart)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjEnd_pos, hlen_pos, h0_idx⟩⟩
  let startSet : Finset ℕ := (Finset.range jEnd).filter (fun i =>
      ∃ hi : i < seq.length, seq[i]'hi = Sum.inr kStart)
  have hStartSet_ne' : startSet.Nonempty := hStartSet_ne
  let iStart : ℕ := startSet.max' hStartSet_ne'
  have hiStart_mem := Finset.max'_mem startSet hStartSet_ne'
  have hiStart_lt : iStart < jEnd := Finset.mem_range.mp (Finset.mem_filter.mp hiStart_mem).1
  have hiStart_eq : seq[iStart]'(by omega) = Sum.inr kStart := (Finset.mem_filter.mp hiStart_mem).2.2
  have hiStart_max : ∀ r : ℕ, iStart < r → r < jEnd → ∀ hr : r < seq.length,
      seq[r]'hr ≠ Sum.inr kStart := by
    intro r hr1 hr2 hrl hEq
    have hle := Finset.le_max' startSet r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr2, ⟨hrl, hEq⟩⟩)
    omega
  have hgap : iStart + 1 < jEnd := by
    by_contra hng
    have heq : iStart + 1 = jEnd := by omega
    rcases hstep iStart (by omega) with hEq | ⟨_, _, _, hno⟩
    · rw [hiStart_eq] at hEq
      have : seq[iStart + 1]'(by omega) = Sum.inr kEnd := by simpa [heq] using hjEnd_eq
      rw [this] at hEq
      exact hkne (Sum.inr.inj hEq)
    · exact hno ⟨hiStart_eq, by simpa [heq] using hjEnd_eq⟩
  have hinl : ∀ (r : ℕ), iStart < r → ∀ (hr2 : r < jEnd), ∃ v : D.V, seq[r]'(by omega) = Sum.inl v := by
    intro r hr1 hr2
    have hrl : r < seq.length := by have := hjEnd_lt; omega
    cases hval : seq[r]'hrl with
    | inl v => exact ⟨v, rfl⟩
    | inr k =>
      rcases honly _ (List.getElem_mem _) k hval with rfl | rfl
      · exact (hiStart_max r hr1 hr2 hrl hval).elim
      · exact (hjEnd_min r hr2 hrl hval).elim
  let m : ℕ := jEnd - iStart - 1
  have hm_pos : 0 < m := by omega
  let raw : List D.V := (List.range m).map fun t =>
    if h : iStart + 1 + t < jEnd then Classical.choose (hinl (iStart + 1 + t) (by omega) h)
    else Classical.choose (hinl (iStart + 1) (by omega) hgap)
  have hraw_len : raw.length = m := by simp [raw]
  have hraw_ne : raw ≠ [] := by intro h; rw [h] at hraw_len; simp at hraw_len; omega
  have hraw_get : ∀ (t : ℕ) (ht : t < m),
      seq[iStart + 1 + t]'(by omega) = Sum.inl (raw[t]'(by omega)) := by
    intro t ht
    have h1 : raw[t]'(by omega) =
        Classical.choose (hinl (iStart + 1 + t) (by omega) (by omega)) := by
      simp [raw, List.getElem_map, List.getElem_range, show iStart + 1 + t < jEnd by omega]
    rw [h1]
    exact Classical.choose_spec (hinl (iStart + 1 + t) (by omega) (by omega))
  have hraw_step : ∀ (t : ℕ) (ht : t + 1 < raw.length),
      raw[t] = raw[t + 1] ∨ D.G.Adj raw[t] raw[t + 1] := by
    intro t ht
    have ht' : t + 1 < m := by omega
    have h0 := hraw_get t (by omega)
    have h1 := hraw_get (t + 1) ht'
    have hidx : iStart + 1 + t + 1 = iStart + 1 + (t + 1) := by omega
    rcases hstep (iStart + 1 + t) (by omega) with hEq | ⟨hadj, _, _, _⟩
    · simp only [hidx] at hEq
      rw [h0, h1] at hEq
      exact Or.inl (Sum.inl.inj hEq)
    · by_cases heqv : raw[t]'(by omega) = raw[t + 1]'(by omega)
      · exact Or.inl heqv
      · exact Or.inr (hadj _ _ h0 (by simpa [hidx] using h1) heqv)
  refine ⟨dedupAdj raw, dedupAdj_ne_nil hraw_ne, dedupAdj_isVertexWalk D.G hraw_step, ?_, ?_, ?_⟩
  · intro v hv
    have hvraw : v ∈ raw := dedupAdj_mem hv
    rcases List.mem_iff_getElem.mp hvraw with ⟨t, ht, rfl⟩
    have hseq := hraw_get t (by omega)
    have hc := hcol (seq[iStart + 1 + t]'(by omega)) (List.getElem_mem _)
    rw [hseq] at hc
    exact hc
  · refine ⟨raw[0]'(by omega), ?_, ?_⟩
    · rw [dedupAdj_head?, List.head?_eq_getElem?]
      simp [List.getElem?_eq_getElem (by omega : 0 < raw.length)]
    · have h0 := hraw_get 0 hm_pos
      simp only [Nat.add_zero] at h0
      rcases hstep iStart (by omega) with hEq | ⟨_, hA, _, _⟩
      · rw [hiStart_eq, h0] at hEq; cases hEq
      · exact hA _ hiStart_eq h0
  · refine ⟨raw[m - 1]'(by omega), ?_, ?_⟩
    · rw [dedupAdj_getLast?, List.getLast?_eq_getElem?]
      simp [hraw_len, List.getElem?_eq_getElem (by omega : m - 1 < raw.length)]
    · have hlastR := hraw_get (m - 1) (by omega)
      have hidx : iStart + 1 + (m - 1) + 1 = jEnd := by omega
      rcases hstep (iStart + 1 + (m - 1)) (by omega) with hEq | ⟨_, _, hB, _⟩
      · simp only [hidx] at hEq
        rw [hlastR, hjEnd_eq] at hEq; cases hEq
      · exact hB _ hlastR (by simpa [hidx] using hjEnd_eq)

end HexProof

/-- **Lemma 2.20 (`lem:hex-indicator`), Part 1 (Hex Duality)**:
For every 2-coloring `ω : D.V → Bool`, either there is a black primal path in `D` joining
`I₁` to `I₃`, or there is a white primal path in `D` joining `I₂` to `I₄`. -/
theorem hex_duality (D : TriangulatedDiskQuad) (ω : D.V → Bool) :
    D.HasMonoPath ω true D.arc1 D.arc3 ∨ D.HasMonoPath ω false D.arc2 D.arc4 := by
  let S : Set (AugF D × Fin 3) :=
    {d | augCol D ω (augVerts D d.1 (d.2 + 1)) = false ∧
         augCol D ω (augVerts D d.1 (d.2 + 2)) = true}
  let step : (AugF D × Fin 3) → Option (AugF D × Fin 3) :=
    fun d => oppAugDart D (d.1, exitSpoke D ω d.1 d.2)
  let x₀ : AugF D × Fin 3 := (Sum.inr (Sum.inr 1), 2)
  have hx₀ : x₀ ∈ S := by
    change augCol D ω (augSide D x₀).1 = false ∧ augCol D ω (augSide D x₀).2 = true
    rw [augSide_corner]; exact ⟨rfl, rfl⟩
  have hclosed : ∀ x ∈ S, ∀ y, step x = some y → y ∈ S := by
    intro x hx y hst
    by_cases hout : isOuterDart D (x.1, exitSpoke D ω x.1 x.2)
    · simp [step, oppAugDart, hout] at hst
    · simp only [step, oppAugDart, hout, ↓reduceDIte, Option.some.injEq] at hst
      subst hst
      have hspec := Classical.choose_spec (exists_opp_augDart D (x.1, exitSpoke D ω x.1 x.2) hout)
      have hex := exitSpoke_spec D ω x.1 x.2 hx.1 hx.2
      have h1 : augVerts D _ (_ + 1) = augVerts D x.1 (exitSpoke D ω x.1 x.2 + 2) :=
        congrArg Prod.fst hspec.2
      have h2 : augVerts D _ (_ + 2) = augVerts D x.1 (exitSpoke D ω x.1 x.2 + 1) :=
        congrArg Prod.snd hspec.2
      exact ⟨by rw [h1]; exact hex.2.1, by rw [h2]; exact hex.1⟩
  have hinj : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ y, step x₁ = some y → step x₂ = some y → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ y h1 h2
    by_cases hout1 : isOuterDart D (x₁.1, exitSpoke D ω x₁.1 x₁.2)
    · simp [step, oppAugDart, hout1] at h1
    by_cases hout2 : isOuterDart D (x₂.1, exitSpoke D ω x₂.1 x₂.2)
    · simp [step, oppAugDart, hout2] at h2
    simp only [step, oppAugDart, hout1, hout2, ↓reduceDIte, Option.some.injEq] at h1 h2
    have hs1 := (Classical.choose_spec (exists_opp_augDart D (x₁.1, exitSpoke D ω x₁.1 x₁.2) hout1)).2
    have hs2 := (Classical.choose_spec (exists_opp_augDart D (x₂.1, exitSpoke D ω x₂.1 x₂.2) hout2)).2
    rw [h1] at hs1; rw [h2] at hs2
    have hswap : (augSide D (x₁.1, exitSpoke D ω x₁.1 x₁.2)).swap =
        (augSide D (x₂.1, exitSpoke D ω x₂.1 x₂.2)).swap := hs1.symm.trans hs2
    have hside : augSide D (x₁.1, exitSpoke D ω x₁.1 x₁.2) =
        augSide D (x₂.1, exitSpoke D ω x₂.1 x₂.2) := Prod.swap_injective hswap
    have hdart := augSide_unique D _ _ hside
    have hf : x₁.1 = x₂.1 := (Prod.mk.inj hdart).1
    have hex1 := (exitSpoke_spec D ω x₁.1 x₁.2 hx₁.1 hx₁.2).2.2
    have hex2 := (exitSpoke_spec D ω x₂.1 x₂.2 hx₂.1 hx₂.2).2.2
    have hsp : exitSpoke D ω x₁.1 x₁.2 = exitSpoke D ω x₂.1 x₂.2 := (Prod.mk.inj hdart).2
    rcases x₁ with ⟨f₁, j₁⟩; rcases x₂ with ⟨f₂, j₂⟩
    dsimp only at hf hsp hex1 hex2
    subst hf
    exact Prod.ext rfl (hex1.symm.trans (by rw [hsp]; exact hex2))
  have hstart : ∀ x ∈ S, step x ≠ some x₀ := by
    intro x _ hst
    by_cases hout : isOuterDart D (x.1, exitSpoke D ω x.1 x.2)
    · simp [step, oppAugDart, hout] at hst
    · simp only [step, oppAugDart, hout, ↓reduceDIte, Option.some.injEq] at hst
      have hnot := (Classical.choose_spec (exists_opp_augDart D (x.1, exitSpoke D ω x.1 x.2) hout)).1
      rw [hst] at hnot
      exact hnot ⟨1, rfl⟩
  rcases exists_terminal_chain step hclosed hinj hx₀ hstart with
    ⟨L, hLne, hLhead, hLS, hLstep, d_end, hd_last, hd_none⟩
  have hd_mem : d_end ∈ L := List.mem_of_getLast? hd_last
  have hd_S : d_end ∈ S := hLS d_end hd_mem
  have hd_out : isOuterDart D (d_end.1, exitSpoke D ω d_end.1 d_end.2) := by
    by_contra hout
    simp [step, oppAugDart, hout] at hd_none
  rcases hd_out with ⟨k_end, hk_end⟩
  have hex_end := exitSpoke_spec D ω d_end.1 d_end.2 hd_S.1 hd_S.2
  have hcol_end : augCol D ω (augSide D (Sum.inr (Sum.inr k_end), 2)).1 = true ∧
      augCol D ω (augSide D (Sum.inr (Sum.inr k_end), 2)).2 = false := by
    have h1 : augSide D (d_end.1, exitSpoke D ω d_end.1 d_end.2) =
        augSide D (Sum.inr (Sum.inr k_end), 2) := congrArg (augSide D) hk_end
    exact ⟨by rw [← congrArg Prod.fst h1]; exact hex_end.1,
           by rw [← congrArg Prod.snd h1]; exact hex_end.2.1⟩
  have hstep_same_tri : ∀ (d d' : AugF D × Fin 3), d ∈ S → step d = some d' →
      (∃ i₁ i₂ : Fin 3, augVerts D d.1 (d.2 + 2) = augVerts D d.1 i₁ ∧
        augVerts D d'.1 (d'.2 + 2) = augVerts D d.1 i₂) ∧
      (∃ i₁ i₂ : Fin 3, augVerts D d.1 (d.2 + 1) = augVerts D d.1 i₁ ∧
        augVerts D d'.1 (d'.2 + 1) = augVerts D d.1 i₂) := by
    intro d d' _ hst
    by_cases hout : isOuterDart D (d.1, exitSpoke D ω d.1 d.2)
    · simp [step, oppAugDart, hout] at hst
    · simp only [step, oppAugDart, hout, ↓reduceDIte, Option.some.injEq] at hst
      subst hst
      have hspec := (Classical.choose_spec (exists_opp_augDart D (d.1, exitSpoke D ω d.1 d.2) hout)).2
      have hW : augVerts D _ (_ + 1) = augVerts D d.1 (exitSpoke D ω d.1 d.2 + 2) :=
        congrArg Prod.fst hspec
      have hB : augVerts D _ (_ + 2) = augVerts D d.1 (exitSpoke D ω d.1 d.2 + 1) :=
        congrArg Prod.snd hspec
      exact ⟨⟨d.2 + 2, exitSpoke D ω d.1 d.2 + 1, rfl, hB⟩,
             ⟨d.2 + 1, exitSpoke D ω d.1 d.2 + 2, rfl, hW⟩⟩
  have hlast_idx : L[L.length - 1]'(List.length_pos_iff.mpr hLne |> fun h => by omega) = d_end := by
    rw [List.getLast?_eq_getElem?] at hd_last
    have hlt : L.length - 1 < L.length := by
      have := List.length_pos_iff.mpr hLne; omega
    simp [List.getElem?_eq_getElem hlt] at hd_last
    exact hd_last
  -- Determine which of the two valid outer exit edges was reached: `k_end = 2` (Black) or `k_end = 0` (White)!
  fin_cases k_end
  · -- `k_end = 0`: outer exit `(Sum.inr 0, Sum.inr 3)` -> track WHITE endpoints (`W` = `j+1`) from `inr 1` to `inr 3`!
    right
    let seq : List (AugV D) := L.map (fun d => augVerts D d.1 (d.2 + 1)) ++ [Sum.inr 3]
    refine extract_mono_walk D ω false 1 3 (by decide) D.arc2 D.arc4 seq (by simp [seq]) ?_ ?_ ?_ ?_ ?_
    · rcases List.head?_eq_some_iff.mp hLhead with ⟨tl, hL⟩
      simp only [seq, hL, List.map_cons, List.cons_append, List.head?_cons]
      have : augVerts D x₀.1 (x₀.2 + 1) = Sum.inr 1 := congrArg Prod.fst (augSide_corner D 1 2)
      rw [this]
    · simp [seq]
    · intro x hx
      simp only [seq, List.mem_append, List.mem_map, List.mem_singleton] at hx
      rcases hx with ⟨d, hd, rfl⟩ | rfl
      · exact (hLS d hd).1
      · rfl
    · intro x hx k hxk
      have hc := (by
        simp only [seq, List.mem_append, List.mem_map, List.mem_singleton] at hx
        rcases hx with ⟨d, hd, rfl⟩ | rfl
        · exact (hLS d hd).1
        · rfl : augCol D ω x = false)
      rw [hxk] at hc
      fin_cases k <;> simp [augCol] at hc <;> decide
    · intro i hi
      simp only [seq, List.length_append, List.length_map, List.length_singleton] at hi
      by_cases hilt : i + 1 < L.length
      · have hi1 : seq[i]'(by simp [seq]; omega) = augVerts D L[i].1 (L[i].2 + 1) := by
          simp only [seq, List.getElem_append_left (by simp; omega : i < (L.map _).length),
            List.getElem_map]
        have hi2 : seq[i + 1]'(by simp [seq]; omega) = augVerts D L[i + 1].1 (L[i + 1].2 + 1) := by
          simp only [seq, List.getElem_append_left (by simp; omega : i + 1 < (L.map _).length),
            List.getElem_map]
        rw [hi1, hi2]
        rcases (hstep_same_tri L[i] L[i + 1] (hLS _ (List.getElem_mem _)) (hLstep i hilt)).2 with
          ⟨a, b, ha, hb⟩
        rw [ha, hb]
        refine Or.inr ⟨fun u v hu hv hne => augVerts_adj_inl D _ a b hu hv hne,
          fun v h1 h2 => (augVerts_arc_mem D _ a b h1 h2).2.1 rfl,
          fun v h1 h2 => (augVerts_arc_mem D _ b a h2 h1).2.2.2 rfl,
          fun ⟨h1, h2⟩ => (augVerts_no_opp_ext D _ a b h1 h2).2.2.1 ⟨rfl, rfl⟩⟩
      · have hi_eq : i = L.length - 1 := by omega
        have hi1 : seq[i]'(by simp [seq]; omega) = augVerts D d_end.1 (d_end.2 + 1) := by
          subst hi_eq
          have h1 : (L.map (fun d => augVerts D d.1 (d.2 + 1)) ++ [Sum.inr 3])[L.length - 1]'(by simp) =
              (L.map (fun d => augVerts D d.1 (d.2 + 1)))[L.length - 1]'(by rw [List.length_map]; omega) :=
            List.getElem_append_left (by rw [List.length_map]; omega)
          change (L.map (fun d => augVerts D d.1 (d.2 + 1)) ++ [Sum.inr 3])[L.length - 1]'(by simp) = _
          rw [h1, List.getElem_map, hlast_idx]
        have hi2 : seq[i + 1]'(by simp [seq]; omega) = Sum.inr 3 := by
          have hsub : i + 1 = L.length := by omega
          simp [seq, hsub]
        have hendW : (Sum.inr 3 : AugV D) = augVerts D d_end.1 (exitSpoke D ω d_end.1 d_end.2 + 2) := by
          have h1 := congrArg Prod.snd (congrArg (augSide D) hk_end)
          rw [augSide_corner] at h1
          exact h1.symm
        rw [hi1, hi2]
        refine Or.inr ⟨fun _ _ _ hv _ => (by cases hv),
          fun _ _ h2 => (by cases h2),
          fun v h1 _ => (augVerts_arc_mem D _ _ _ hendW.symm h1).2.2.2 rfl,
          fun ⟨h1, _⟩ => (augVerts_no_opp_ext D _ _ _ h1 hendW.symm).2.2.1 ⟨rfl, rfl⟩⟩
  · -- `k_end = 1`: impossible since outer side 1 is `(W, B)`, not `(B, W)`!
    rw [augSide_corner] at hcol_end; simp [augCol] at hcol_end
  · -- `k_end = 2`: outer exit `(Sum.inr 2, Sum.inr 1)` -> track BLACK endpoints (`B` = `j+2`) from `inr 0` to `inr 2`!
    left
    let seq : List (AugV D) := L.map (fun d => augVerts D d.1 (d.2 + 2)) ++ [Sum.inr 2]
    refine extract_mono_walk D ω true 0 2 (by decide) D.arc1 D.arc3 seq (by simp [seq]) ?_ ?_ ?_ ?_ ?_
    · rcases List.head?_eq_some_iff.mp hLhead with ⟨tl, hL⟩
      simp only [seq, hL, List.map_cons, List.cons_append, List.head?_cons]
      have : augVerts D x₀.1 (x₀.2 + 2) = Sum.inr 0 := congrArg Prod.snd (augSide_corner D 1 2)
      rw [this]
    · simp [seq]
    · intro x hx
      simp only [seq, List.mem_append, List.mem_map, List.mem_singleton] at hx
      rcases hx with ⟨d, hd, rfl⟩ | rfl
      · exact (hLS d hd).2
      · rfl
    · intro x hx k hxk
      have hc := (by
        simp only [seq, List.mem_append, List.mem_map, List.mem_singleton] at hx
        rcases hx with ⟨d, hd, rfl⟩ | rfl
        · exact (hLS d hd).2
        · rfl : augCol D ω x = true)
      rw [hxk] at hc
      fin_cases k <;> simp [augCol] at hc <;> decide
    · intro i hi
      simp only [seq, List.length_append, List.length_map, List.length_singleton] at hi
      by_cases hilt : i + 1 < L.length
      · have hi1 : seq[i]'(by simp [seq]; omega) = augVerts D L[i].1 (L[i].2 + 2) := by
          simp only [seq, List.getElem_append_left (by simp; omega : i < (L.map _).length),
            List.getElem_map]
        have hi2 : seq[i + 1]'(by simp [seq]; omega) = augVerts D L[i + 1].1 (L[i + 1].2 + 2) := by
          simp only [seq, List.getElem_append_left (by simp; omega : i + 1 < (L.map _).length),
            List.getElem_map]
        rw [hi1, hi2]
        rcases (hstep_same_tri L[i] L[i + 1] (hLS _ (List.getElem_mem _)) (hLstep i hilt)).1 with
          ⟨a, b, ha, hb⟩
        rw [ha, hb]
        refine Or.inr ⟨fun u v hu hv hne => augVerts_adj_inl D _ a b hu hv hne,
          fun v h1 h2 => (augVerts_arc_mem D _ a b h1 h2).1 rfl,
          fun v h1 h2 => (augVerts_arc_mem D _ b a h2 h1).2.2.1 rfl,
          fun ⟨h1, h2⟩ => (augVerts_no_opp_ext D _ a b h1 h2).1 ⟨rfl, rfl⟩⟩
      · have hi_eq : i = L.length - 1 := by omega
        have hi1 : seq[i]'(by simp [seq]; omega) = augVerts D d_end.1 (d_end.2 + 2) := by
          subst hi_eq
          have h1 : (L.map (fun d => augVerts D d.1 (d.2 + 2)) ++ [Sum.inr 2])[L.length - 1]'(by simp) =
              (L.map (fun d => augVerts D d.1 (d.2 + 2)))[L.length - 1]'(by rw [List.length_map]; omega) :=
            List.getElem_append_left (by rw [List.length_map]; omega)
          change (L.map (fun d => augVerts D d.1 (d.2 + 2)) ++ [Sum.inr 2])[L.length - 1]'(by simp) = _
          rw [h1, List.getElem_map, hlast_idx]
        have hi2 : seq[i + 1]'(by simp [seq]; omega) = Sum.inr 2 := by
          have hsub : i + 1 = L.length := by omega
          simp [seq, hsub]
        have hendB : (Sum.inr 2 : AugV D) = augVerts D d_end.1 (exitSpoke D ω d_end.1 d_end.2 + 1) := by
          have h1 := congrArg Prod.fst (congrArg (augSide D) hk_end)
          rw [augSide_corner] at h1
          exact h1.symm
        rw [hi1, hi2]
        refine Or.inr ⟨fun _ _ _ hv _ => (by cases hv),
          fun _ _ h2 => (by cases h2),
          fun v h1 _ => (augVerts_arc_mem D _ _ _ hendB.symm h1).2.2.1 rfl,
          fun ⟨h1, _⟩ => (augVerts_no_opp_ext D _ _ _ h1 hendB.symm).1 ⟨rfl, rfl⟩⟩
  · -- `k_end = 3`: impossible since outer side 3 is `(W, B)`, not `(B, W)`!
    rw [augSide_corner] at hcol_end; simp [augCol] at hcol_end

theorem indicator_crossing (D : TriangulatedDiskQuad) (X : Finset D.V)
    (hX : ∀ l : List D.V, l ≠ [] → IsVertexWalk D.G l →
      (∃ u ∈ l.head?, u ∈ D.arc2) → (∃ w ∈ l.getLast?, w ∈ D.arc4) →
      ∃ v ∈ l, v ∈ X) :
    D.HasPathIn X D.arc1 D.arc3 := by
  have h := D.hex_duality (fun v => decide (v ∈ X))
  rcases h with ⟨l, hne, hwalk, hcol, h1, h3⟩ | ⟨l, hne, hwalk, hcol, h2, h4⟩
  · exact ⟨l, hne, hwalk, fun v hv => by simpa using hcol v hv, h1, h3⟩
  · exfalso
    rcases hX l hne hwalk h2 h4 with ⟨v, hvl, hvX⟩
    have hv := hcol v hvl
    simp [hvX] at hv

end TriangulatedDiskQuad

/-! ### 2. Leftmost-Path Decomposition and Lemma 2.21 (`lem:ordered-colors`) -/

structure PlanarRectCrossingSystem where
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  IsCrossing : Finset V → Prop
  LeftOf : Finset V → Finset V → Prop
  strictLeft : Finset V → Finset V
  strictRight : Finset V → Finset V
  partition_disj_L : ∀ γ, Disjoint γ (strictLeft γ)
  partition_disj_R : ∀ γ, Disjoint γ (strictRight γ)
  partition_disj_LR : ∀ γ, Disjoint (strictLeft γ) (strictRight γ)
  exists_leftmost : ∀ (U : Finset V) (c : Bool) (ω : V → Bool),
    (∃ γ, IsCrossing γ ∧ γ ⊆ U ∧ ∀ v ∈ γ, ω v = c) →
    ∃! γStar, IsCrossing γStar ∧ γStar ⊆ U ∧ (∀ v ∈ γStar, ω v = c) ∧
      (∀ γ, IsCrossing γ → γ ⊆ U → (∀ v ∈ γ, ω v = c) →
        ∀ γ', IsCrossing γ' → γ' ⊆ U → LeftOf γ γ' → γ' ⊆ strictRight γStar) ∧
      (∀ ω' : V → Bool,
        (∀ v ∈ γStar ∪ (strictLeft γStar ∩ U), ω' v = ω v) →
        ∀ γ, IsCrossing γ → γ ⊆ U → (∀ v ∈ γ, ω' v = c) →
          ∀ γ', IsCrossing γ' → γ' ⊆ U → LeftOf γ γ' → γ' ⊆ strictRight γStar)
  leftOf_subset_right : ∀ {γ₁ γ₂}, LeftOf γ₁ γ₂ → γ₂ ⊆ strictRight γ₁
  strictRight_mono : ∀ {γ₁ γ₂}, γ₂ ⊆ strictRight γ₁ → strictRight γ₂ ⊆ strictRight γ₁
  leftOf_of_subset_right : ∀ {γ₁ γ₂}, IsCrossing γ₁ → IsCrossing γ₂ →
    γ₂ ⊆ strictRight γ₁ → LeftOf γ₁ γ₂

attribute [instance] PlanarRectCrossingSystem.fintypeV PlanarRectCrossingSystem.decEqV

namespace PlanarRectCrossingSystem

def HasOrderedCrossings (R : PlanarRectCrossingSystem) (U : Finset R.V) {k : ℕ}
    (τ : Fin k → Bool) (ω : R.V → Bool) : Prop :=
  ∃ γ : Fin k → Finset R.V,
    (∀ i, R.IsCrossing (γ i) ∧ γ i ⊆ U ∧ ∀ v ∈ γ i, ω v = τ i) ∧
    (∀ i j : Fin k, i.val < j.val → R.LeftOf (γ i) (γ j))

noncomputable def orderedCrossingProb (R : PlanarRectCrossingSystem) (U : Finset R.V) {k : ℕ}
    (τ : Fin k → Bool) : ℝ := by
  classical
  exact (1 / (2 ^ Fintype.card R.V : ℝ)) *
    ((Finset.univ.filter (fun ω : R.V → Bool => R.HasOrderedCrossings U τ ω)).card : ℝ)

private def IsLeftmostCrossing (R : PlanarRectCrossingSystem) (U : Finset R.V) (c : Bool)
    (γStar : Finset R.V) (ω : R.V → Bool) : Prop :=
  R.IsCrossing γStar ∧ γStar ⊆ U ∧ (∀ v ∈ γStar, ω v = c) ∧
    (∀ γ, R.IsCrossing γ → γ ⊆ U → (∀ v ∈ γ, ω v = c) →
      ∀ γ', R.IsCrossing γ' → γ' ⊆ U → R.LeftOf γ γ' → γ' ⊆ R.strictRight γStar) ∧
    (∀ ω' : R.V → Bool,
      (∀ v ∈ γStar ∪ (R.strictLeft γStar ∩ U), ω' v = ω v) →
      ∀ γ, R.IsCrossing γ → γ ⊆ U → (∀ v ∈ γ, ω' v = c) →
        ∀ γ', R.IsCrossing γ' → γ' ⊆ U → R.LeftOf γ γ' → γ' ⊆ R.strictRight γStar)

private lemma isLeftmostCrossing_depends (R : PlanarRectCrossingSystem) (U : Finset R.V) (c : Bool)
    (γStar : Finset R.V) :
    DependsOnFinset {ω | IsLeftmostCrossing R U c γStar ω}
      (γStar ∪ (R.strictLeft γStar ∩ U)) := by
  intro ω₁ ω₂ hEq
  have h12 : ∀ (ωa ωb : R.V → Bool),
      (∀ v ∈ γStar ∪ (R.strictLeft γStar ∩ U), ωa v = ωb v) →
      IsLeftmostCrossing R U c γStar ωa → IsLeftmostCrossing R U c γStar ωb := by
    intro ωa ωb hab ⟨hcr, hsub, hcol, _, hstab⟩
    refine ⟨hcr, hsub, fun v hv => by rw [← hab v (Finset.mem_union_left _ hv), hcol v hv],
      hstab ωb (fun v hv => (hab v hv).symm),
      fun ω' hω' => hstab ω' (fun v hv => (hω' v hv).trans (hab v hv).symm)⟩
  exact ⟨h12 ω₁ ω₂ hEq, h12 ω₂ ω₁ (fun v hv => (hEq v hv).symm)⟩

private lemma hasOrderedCrossings_depends (R : PlanarRectCrossingSystem) (U : Finset R.V)
    {k : ℕ} (τ : Fin k → Bool) :
    DependsOnFinset {ω | R.HasOrderedCrossings U τ ω} U := by
  intro ω₁ ω₂ hEq
  constructor
  · rintro ⟨γ, hγ, hord⟩
    exact ⟨γ, fun i => ⟨(hγ i).1, (hγ i).2.1, fun v hv => by
      rw [← hEq v ((hγ i).2.1 hv), (hγ i).2.2 v hv]⟩, hord⟩
  · rintro ⟨γ, hγ, hord⟩
    exact ⟨γ, fun i => ⟨(hγ i).1, (hγ i).2.1, fun v hv => by
      rw [hEq v ((hγ i).2.1 hv), (hγ i).2.2 v hv]⟩, hord⟩

private lemma card_inter_eq_mul_of_disjoint (R : PlanarRectCrossingSystem)
    {A B : Set (R.V → Bool)} {S₁ S₂ : Finset R.V}
    (hdisj : Disjoint S₁ S₂) (hA : DependsOnFinset A S₁) (hB : DependsOnFinset B S₂) :
    (1 / (2 ^ Fintype.card R.V : ℝ)) *
        ((Finset.univ.filter (fun ω : R.V → Bool => ω ∈ A ∧ ω ∈ B)).card : ℝ) =
      ((1 / (2 ^ Fintype.card R.V : ℝ)) *
        ((Finset.univ.filter (fun ω : R.V → Bool => ω ∈ A)).card : ℝ)) *
      ((1 / (2 ^ Fintype.card R.V : ℝ)) *
        ((Finset.univ.filter (fun ω : R.V → Bool => ω ∈ B)).card : ℝ)) := by
  let p := PeriodicTriangulation.halfParam
  have hprob_eq : ∀ (E : Set (R.V → Bool)) (S : Finset R.V), DependsOnFinset E S →
      (1 / (2 ^ Fintype.card R.V : ℝ)) *
        ((Finset.univ.filter (fun ω : R.V → Bool => ω ∈ E)).card : ℝ) =
      finBoolExp p S (fun ω => if ω ∈ E then (1 : ℝ) else 0) := by
    intro E S hES
    have hsub := finBoolExp_subset p (Finset.subset_univ S)
      (fun ω : R.V → Bool => if ω ∈ E then (1 : ℝ) else 0)
      (fun ω₁ ω₂ h => by simp [hES ω₁ ω₂ h])
    rw [← hsub]
    unfold finBoolExp
    let e : (↥(Finset.univ : Finset R.V) → Bool) ≃ (R.V → Bool) :=
      { toFun := fun f v => f ⟨v, Finset.mem_univ v⟩
        invFun := fun ω v => ω v.1
        left_inv := fun f => by ext ⟨v, hv⟩; rfl
        right_inv := fun ω => by ext v; rfl }
    rw [← Equiv.sum_comp e.symm]
    have hw : ∀ ω : R.V → Bool,
        (∏ v : ↥(Finset.univ : Finset R.V), bitWeight p (e.symm ω v)) =
        1 / (2 ^ Fintype.card R.V : ℝ) := by
      intro ω
      have h1 : ∀ v : ↥(Finset.univ : Finset R.V), bitWeight p (e.symm ω v) = (1 / 2 : ℝ) := by
        intro v; cases ω v.1 <;> simp [e, bitWeight, p, PeriodicTriangulation.halfParam] <;> norm_num
      simp_rw [h1]; simp
    simp_rw [hw]
    rw [← Finset.mul_sum]
    congr 1
    have hext : ∀ ω : R.V → Bool, extendFalse Finset.univ (e.symm ω) = ω := by
      intro ω; ext v; simp [extendFalse, e]
    simp_rw [hext, Finset.sum_boole]
  have hAB : DependsOnFinset (A ∩ B) (S₁ ∪ S₂) := fun ω₁ ω₂ h =>
    and_congr (hA ω₁ ω₂ fun v hv => h v (Finset.mem_union_left S₂ hv))
              (hB ω₁ ω₂ fun v hv => h v (Finset.mem_union_right S₁ hv))
  have h1 := hprob_eq (A ∩ B) (S₁ ∪ S₂) hAB
  have h2 := hprob_eq A S₁ hA
  have h3 := hprob_eq B S₂ hB
  have hcard_eq :
      (Finset.univ.filter (fun ω : R.V → Bool => ω ∈ A ∧ ω ∈ B)).card =
      (Finset.univ.filter (fun ω : R.V → Bool => ω ∈ A ∩ B)).card := rfl
  have hL : (1 / (2 ^ Fintype.card R.V : ℝ)) *
      ((Finset.univ.filter (fun ω : R.V → Bool => ω ∈ A ∧ ω ∈ B)).card : ℝ) =
      finBoolExp p (S₁ ∪ S₂) (fun ω => if ω ∈ A ∩ B then (1 : ℝ) else 0) := by
    rw [hcard_eq]; convert h1
  have hA' : (1 / (2 ^ Fintype.card R.V : ℝ)) *
      ((Finset.univ.filter (fun ω : R.V → Bool => ω ∈ A)).card : ℝ) =
      finBoolExp p S₁ (fun ω => if ω ∈ A then (1 : ℝ) else 0) := by convert h2
  have hB' : (1 / (2 ^ Fintype.card R.V : ℝ)) *
      ((Finset.univ.filter (fun ω : R.V → Bool => ω ∈ B)).card : ℝ) =
      finBoolExp p S₂ (fun ω => if ω ∈ B then (1 : ℝ) else 0) := by convert h3
  rw [hL, hA', hB']
  have hmul : (fun ω : R.V → Bool => if ω ∈ A ∩ B then (1 : ℝ) else 0) =
      fun ω => (if ω ∈ A then (1 : ℝ) else 0) * (if ω ∈ B then (1 : ℝ) else 0) := by
    funext ω; by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha, hb]
  rw [hmul]
  exact finBoolExp_mul_of_disjoint p hdisj _ _
    (fun ω₁ ω₂ h => by simp [hA ω₁ ω₂ h])
    (fun ω₁ ω₂ h => by simp [hB ω₁ ω₂ h])

private lemma orderedCrossingProb_flip (R : PlanarRectCrossingSystem) (U : Finset R.V)
    {k : ℕ} (τ : Fin k → Bool) :
    R.orderedCrossingProb U (fun i => !τ i) = R.orderedCrossingProb U τ := by
  unfold orderedCrossingProb
  congr 1; congr 1
  refine Finset.card_bij (fun ω _ => flipConfig ω) ?_ ?_ ?_
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rcases hω with ⟨γ, hγ, hord⟩
    exact ⟨γ, fun i => ⟨(hγ i).1, (hγ i).2.1, fun v hv => by simp [flipConfig, (hγ i).2.2 v hv]⟩, hord⟩
  · intro ω₁ _ ω₂ _ h
    ext v; have hv := congrFun h v; simp only [flipConfig, Bool.not_inj_iff] at hv; exact hv
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    refine ⟨flipConfig ω, ?_, by ext v; simp [flipConfig]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hω with ⟨γ, hγ, hord⟩
    exact ⟨γ, fun i => ⟨(hγ i).1, (hγ i).2.1, fun v hv => by simp [flipConfig, (hγ i).2.2 v hv]⟩, hord⟩

/-- **Lemma 2.21 (`lem:ordered-colors`)**: For every `k` and any two color sequences
`τ₁, τ₂ : Fin k → Bool`, the fair probability of `k` ordered vertex-disjoint crossings with
colors `τ₁` equals that for `τ₂`. -/
theorem ordered_colors_invariance (R : PlanarRectCrossingSystem) :
    ∀ {k : ℕ} (U : Finset R.V) (τ₁ τ₂ : Fin k → Bool),
      R.orderedCrossingProb U τ₁ = R.orderedCrossingProb U τ₂ := by
  intro k
  induction k with
  | zero =>
    intro U τ₁ τ₂
    have h : τ₁ = τ₂ := Subsingleton.elim _ _
    rw [h]
  | succ k ih =>
    intro U τ₁ τ₂
    suffices hsame : ∀ (τa τb : Fin (k + 1) → Bool), τa 0 = τb 0 →
        R.orderedCrossingProb U τa = R.orderedCrossingProb U τb by
      by_cases h0 : τ₁ 0 = τ₂ 0
      · exact hsame τ₁ τ₂ h0
      · rw [← orderedCrossingProb_flip R U τ₂]
        apply hsame
        cases h1 : τ₁ 0 <;> cases h2 : τ₂ 0 <;> simp_all
    intro τa τb h0
    set c : Bool := τa 0
    have hdecomp : ∀ (τ : Fin (k + 1) → Bool), τ 0 = c →
        R.orderedCrossingProb U τ =
          ∑ γStar : Finset R.V,
            ((1 / (2 ^ Fintype.card R.V : ℝ)) *
              ((Finset.univ.filter (fun ω => IsLeftmostCrossing R U c γStar ω)).card : ℝ)) *
            R.orderedCrossingProb (R.strictRight γStar ∩ U) (Fin.tail τ) := by
      intro τ hτ0
      have hiff : ∀ ω : R.V → Bool,
          R.HasOrderedCrossings U τ ω ↔
            ∃ γStar : Finset R.V, IsLeftmostCrossing R U c γStar ω ∧
              R.HasOrderedCrossings (R.strictRight γStar ∩ U) (Fin.tail τ) ω := by
        intro ω
        constructor
        · rintro ⟨γ, hγ, hord⟩
          have hex : ∃ g, R.IsCrossing g ∧ g ⊆ U ∧ ∀ v ∈ g, ω v = c :=
            ⟨γ 0, (hγ 0).1, (hγ 0).2.1, fun v hv => (hγ 0).2.2 v hv |>.trans hτ0⟩
          rcases R.exists_leftmost U c ω hex with ⟨γStar, hleft, _⟩
          refine ⟨γStar, hleft, fun i => γ i.succ, fun i => ?_,
            fun i j hij => hord i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)⟩
          have hsubR : γ i.succ ⊆ R.strictRight γStar :=
            hleft.2.2.2.1 (γ 0) (hγ 0).1 (hγ 0).2.1
              (fun v hv => (hγ 0).2.2 v hv |>.trans hτ0)
              (γ i.succ) (hγ i.succ).1 (hγ i.succ).2.1 (hord 0 i.succ (Fin.succ_pos i))
          exact ⟨(hγ i.succ).1, Finset.subset_inter hsubR (hγ i.succ).2.1, (hγ i.succ).2.2⟩
        · rintro ⟨γStar, hleft, γ', hγ', hord'⟩
          refine ⟨Fin.cons γStar γ', ?_, ?_⟩
          · intro i
            refine Fin.cases ?_ ?_ i
            · exact ⟨hleft.1, hleft.2.1, fun v hv => (hleft.2.2.1 v hv).trans hτ0.symm⟩
            · intro j
              exact ⟨(hγ' j).1, (Finset.subset_inter_iff.mp (hγ' j).2.1).2, (hγ' j).2.2⟩
          · intro i j
            refine Fin.cases ?_ (fun i' => ?_) i
            · refine Fin.cases (fun h => by simp at h) (fun j' _ => ?_) j
              exact R.leftOf_of_subset_right hleft.1 (hγ' j').1
                (Finset.subset_inter_iff.mp (hγ' j').2.1).1
            · refine Fin.cases (fun h => by simp at h) (fun j' hij => ?_) j
              exact hord' i' j' (by simpa [Fin.val_succ] using hij)
      have hcard :
          (Finset.univ.filter (fun ω : R.V → Bool => R.HasOrderedCrossings U τ ω)).card =
          ∑ γStar : Finset R.V,
            (Finset.univ.filter (fun ω : R.V → Bool =>
              IsLeftmostCrossing R U c γStar ω ∧
              R.HasOrderedCrossings (R.strictRight γStar ∩ U) (Fin.tail τ) ω)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext ω; simp [Finset.mem_biUnion, hiff]
        · intro g₁ _ g₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro ω h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          have hex : ∃ g, R.IsCrossing g ∧ g ⊆ U ∧ ∀ v ∈ g, ω v = c :=
            ⟨g₁, h1.1.1, h1.1.2.1, h1.1.2.2.1⟩
          rcases R.exists_leftmost U c ω hex with ⟨g₀, _, huniq⟩
          exact hne ((huniq g₁ h1.1).trans (huniq g₂ h2.1).symm)
      unfold orderedCrossingProb
      rw [hcard, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γStar _ => ?_
      have hdisj : Disjoint (γStar ∪ (R.strictLeft γStar ∩ U)) (R.strictRight γStar ∩ U) := by
        rw [Finset.disjoint_union_left]
        exact ⟨Disjoint.mono_right Finset.inter_subset_left (R.partition_disj_R γStar),
               Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
                 (R.partition_disj_LR γStar)⟩
      have hfac := card_inter_eq_mul_of_disjoint R hdisj
        (isLeftmostCrossing_depends R U c γStar)
        (hasOrderedCrossings_depends R (R.strictRight γStar ∩ U) (Fin.tail τ))
      simpa only [Set.mem_ofPred_eq] using hfac
    rw [hdecomp τa rfl, hdecomp τb h0.symm]
    refine Finset.sum_congr rfl fun γStar _ => ?_
    rw [ih (R.strictRight γStar ∩ U) (Fin.tail τa) (Fin.tail τb)]

end PlanarRectCrossingSystem

end PercolationRSW
