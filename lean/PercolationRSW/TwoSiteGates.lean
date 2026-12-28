-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Defs
public import PercolationRSW.Menger

@[expose] public section

/-!
# Walk trimming and conditional results for Lemma 2.24

The facing-arm argument uses the assumed connectivity of the opposite
vertices. Menger's theorem gives the cut in the induced graph. The last
implication uses a separate duality hypothesis for the circuit predicate.
-/

namespace PercolationRSW

open SimpleGraph

/-! ### 1. General Walk-to-Arm Trimming and Triangle Diameter Bound -/

/-- Shifting any two vertices by the same lattice vector preserves Euclidean distance. -/
lemma PeriodicTriangulation.dist_shiftV (T : PeriodicTriangulation) (a : ℤ × ℤ) (u v : T.V) :
    ‖T.pos (T.shiftV a u) - T.pos (T.shiftV a v)‖ = ‖T.pos u - T.pos v‖ := by
  rw [T.shiftV_pos, T.shiftV_pos]
  congr 1
  ring

/-- Every pair of vertices of any triangle `t : T.F` has Euclidean distance at most `T.dMax`. -/
theorem PeriodicTriangulation.tri_vertex_dist_le_dMax (T : PeriodicTriangulation)
    (t : T.F) (i j : Fin 3) :
    ‖T.pos (T.triVerts t i) - T.pos (T.triVerts t j)‖ ≤ T.dMax := by
  obtain ⟨⟨a, t₀⟩, ⟨ht₀_mem, hshift⟩, _⟩ := T.fundFaces_tile t
  have hdiam_le : triDiam (T.triPos t₀) ≤ T.dMax :=
    Finset.le_sup' (f := fun u => triDiam (T.triPos u)) ht₀_mem
  have hdist_eq : ‖T.pos (T.triVerts t i) - T.pos (T.triVerts t j)‖ =
      ‖T.pos (T.triVerts t₀ i) - T.pos (T.triVerts t₀ j)‖ := by
    rw [← hshift, T.shiftF_verts, T.shiftF_verts, T.dist_shiftV]
  rw [hdist_eq]
  have hside : ‖T.pos (T.triVerts t₀ i) - T.pos (T.triVerts t₀ j)‖ ≤ triDiam (T.triPos t₀) := by
    unfold triDiam PeriodicTriangulation.triPos
    fin_cases i <;> fin_cases j <;> simp only [sub_self, norm_zero, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk]
    · exact le_trans (norm_nonneg _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
    · rw [norm_sub_rev]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    · rw [norm_sub_rev]; exact le_trans (le_max_right _ _) (le_max_right _ _)
    · exact le_trans (norm_nonneg _) (le_max_left _ _)
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · rw [norm_sub_rev]; exact le_max_left _ _
    · exact le_trans (norm_nonneg _) (le_max_left _ _)
  exact le_trans hside hdiam_le

/-- `0 < T.dMax` (since every triangle has positive area, hence nonzero side length). -/
theorem PeriodicTriangulation.dMax_nonneg (T : PeriodicTriangulation) : 0 ≤ T.dMax := by
  rcases T.fundFaces_nonempty with ⟨t₀, ht₀⟩
  have h0 : 0 ≤ ‖T.pos (T.triVerts t₀ 0) - T.pos (T.triVerts t₀ 1)‖ := norm_nonneg _
  exact le_trans h0 (T.tri_vertex_dist_le_dMax t₀ 0 1)

/-- Convert a `SimpleGraph.Walk` to its vertex list `support`, which satisfies `IsVertexWalk`. -/
lemma isVertexWalk_of_walk {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    IsVertexWalk G w.support := by
  induction w with
  | nil =>
    intro i hi
    simp at hi
  | @cons a b c hab w ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [Walk.support_cons, List.getElem_cons_zero]
      cases w with
      | nil => exact hab
      | cons _ _ => exact hab
    | succ k =>
      simp only [Walk.support_cons, List.getElem_cons_succ]
      exact ih k (by simpa using hi)

/-- Extract a `SimpleGraph.Walk` from a nonempty `IsVertexWalk`. -/
lemma walk_of_isVertexWalk {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V) (hl : l ≠ []) (_hw : IsVertexWalk G l),
      ∃ w : G.Walk (l.head hl) (l.getLast hl), w.support = l
  | [], hl, _ => absurd rfl hl
  | [a], _, _ => ⟨Walk.nil, rfl⟩
  | a :: b :: rest, _, hw => by
    have hab : G.Adj a b := hw 0 (by simp)
    have hw' : IsVertexWalk G (b :: rest) := fun i hi => by
      have := hw (i + 1) (by simpa using hi)
      simpa using this
    obtain ⟨w', hw'sup⟩ := walk_of_isVertexWalk (b :: rest) (List.cons_ne_nil _ _) hw'
    refine ⟨Walk.cons (show G.Adj ((a :: b :: rest).head _) _ from hab) w', ?_⟩
    exact congrArg (a :: ·) hw'sup

/-- **Walk-to-Arm Trimming Lemma**:
Any monochromatic walk `l` of color `c` in `U ⊆ ℂ` starting inside `B(x, r)` and ending outside
`B(x, R)` (with `r < R`) trims to a simple arm `l'` satisfying `IsArmIn T U c x r R ω l'`. -/
theorem exists_arm_of_monochromatic_walk (T : PeriodicTriangulation) (U : Set ℂ) (c : Bool)
    (x : ℂ) {r R : ℝ} (hrR : r < R) (ω : T.V → Bool)
    {u v : T.V} (w : T.G.Walk u v)
    (hcolor : ∀ z ∈ w.support, ω z = c ∧ T.pos z ∈ U)
    (hu : ‖T.pos u - x‖ < r) (hv : R ≤ ‖T.pos v - x‖) :
    ∃ l : List T.V, IsArmIn T U c x r R ω l := by
  classical
  -- Step 1: Bypass cycles so `l₀ = w.bypass.support` is simple (`Nodup`)!
  let wb := w.bypass
  let l₀ := wb.support
  have hnodup₀ : l₀.Nodup := w.bypass_isPath.support_nodup
  have hwalk₀ : IsVertexWalk T.G l₀ := isVertexWalk_of_walk wb
  have hsub₀ : ∀ z ∈ l₀, z ∈ w.support := fun z hz => w.support_bypass_subset_support hz
  have hcol₀ : ∀ z ∈ l₀, ω z = c ∧ T.pos z ∈ U := fun z hz => hcolor z (hsub₀ z hz)
  have hne₀ : l₀ ≠ [] := wb.support_ne_nil
  have hlen₀_pos : 0 < l₀.length := List.length_pos_of_ne_nil hne₀
  have hhead₀ : l₀[0] = u := by simp [l₀]
  have hlast₀ : l₀[l₀.length - 1] = v := by
    have hgl := wb.getLast_support
    rw [List.getLast_eq_getElem] at hgl
    exact hgl
  -- Step 2: Let `i₀` be the LAST index in `l₀` with `‖pos l₀[i] - x‖ < r`.
  let S_in : Finset (Fin l₀.length) :=
    Finset.univ.filter (fun i : Fin l₀.length => ‖T.pos l₀[i.val] - x‖ < r)
  have hS_in_ne : S_in.Nonempty := by
    refine ⟨⟨0, hlen₀_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [hhead₀] using hu
  let i₀ : Fin l₀.length := S_in.max' hS_in_ne
  have hi₀_in : ‖T.pos l₀[i₀.val] - x‖ < r := (Finset.mem_filter.mp (Finset.max'_mem S_in hS_in_ne)).2
  have hi₀_max : ∀ j : Fin l₀.length, i₀ < j → r ≤ ‖T.pos l₀[j.val] - x‖ := by
    intro j hj
    by_contra hlt
    push Not at hlt
    have hj_mem : j ∈ S_in := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hle : j ≤ i₀ := Finset.le_max' S_in j hj_mem
    exact not_lt_of_ge hle hj
  -- Step 3: Let `i₁` be the FIRST index `> i₀` with `R ≤ ‖pos l₀[i] - x‖`.
  let S_out : Finset (Fin l₀.length) :=
    Finset.univ.filter (fun j : Fin l₀.length => i₀ < j ∧ R ≤ ‖T.pos l₀[j.val] - x‖)
  have hi₀_lt_last : i₀.val < l₀.length - 1 := by
    by_contra hge
    have heq : i₀.val = l₀.length - 1 := by omega
    have hv_eq : l₀[i₀.val] = v := by
      have : l₀[i₀.val] = l₀[l₀.length - 1] := by congr 1
      rw [this, hlast₀]
    rw [hv_eq] at hi₀_in
    linarith
  have hS_out_ne : S_out.Nonempty := by
    refine ⟨⟨l₀.length - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · exact hi₀_lt_last
    · simpa [hlast₀] using hv
  let i₁ : Fin l₀.length := S_out.min' hS_out_ne
  have hi₁_spec := (Finset.mem_filter.mp (Finset.min'_mem S_out hS_out_ne)).2
  have hi₀_lt_i₁ : i₀.val < i₁.val := hi₁_spec.1
  have hi₁_out : R ≤ ‖T.pos l₀[i₁.val] - x‖ := hi₁_spec.2
  have hi₁_min : ∀ j : Fin l₀.length, i₀ < j → j < i₁ → ‖T.pos l₀[j.val] - x‖ < R := by
    intro j hj0 hj1
    by_contra hge
    push Not at hge
    have hj_mem : j ∈ S_out := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0, hge⟩
    have hle : i₁ ≤ j := Finset.min'_le S_out j hj_mem
    exact not_lt_of_ge hle hj1
  -- Step 4: Slice `l = (l₀.drop i₀.val).take (i₁.val - i₀.val + 1)`.
  let l : List T.V := (l₀.drop i₀.val).take (i₁.val - i₀.val + 1)
  have hl_len : l.length = i₁.val - i₀.val + 1 := by
    simp only [l, List.length_take, List.length_drop]
    omega
  have hl_get : ∀ (k : ℕ) (hk : k < l.length), l[k] = l₀[i₀.val + k]'(by omega) := by
    intro k hk
    simp only [l, List.getElem_take, List.getElem_drop]
  have hl_mem : ∀ z ∈ l, z ∈ l₀ := fun z hz =>
    List.mem_of_mem_drop (List.mem_of_mem_take hz)
  refine ⟨l, ?_⟩
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `l.Nodup`
    exact hnodup₀.drop.take
  · -- `IsVertexWalk T.G l`
    intro k hk
    rw [hl_get k (by omega), hl_get (k + 1) hk]
    have hstep := hwalk₀ (i₀.val + k) (by omega)
    simpa [Nat.add_assoc] using hstep
  · -- Color & `U`
    intro z hz
    exact hcol₀ z (hl_mem z hz)
  · -- Internal vertices stay in `B(x, R) \ B(x, r)`
    intro k hk0 hk1
    rw [hl_get k (by omega)]
    let j : Fin l₀.length := ⟨i₀.val + k, by omega⟩
    have hj0 : i₀ < j := by show i₀.val < i₀.val + k; omega
    have hj1 : j < i₁ := by show i₀.val + k < i₁.val; omega
    exact ⟨hi₀_max j hj0, hi₁_min j hj0 hj1⟩
  · -- Start vertex inside `B(x, r)`
    refine ⟨l[0]'(by omega), Or.inl rfl, ?_⟩
    rw [hl_get 0 (by omega)]
    simpa using hi₀_in
  · -- End vertex outside `B(x, R)`
    refine ⟨l[l.length - 1]'(by omega), Or.inl rfl, ?_⟩
    rw [hl_get (l.length - 1) (by omega)]
    have hidx : i₀.val + (l.length - 1) = i₁.val := by omega
    simpa [hidx] using hi₁_out

/-! ### 2. Lemma 2.24(1): Facing Arms of a Monochromatic Rim -/

/-- **Lemma 2.24(1) (`lem:two-site-gates`, facing arms)**. Let a walk `P` of color `c` meet
both `B(x, s)` and the complement of `B(x, S)`, with `s + 2 * T.dMax < S - 2 * T.dMax`. For each
directed step `(u, v)` take the left-hand triangle `t`, with `T.triVerts t (j + 1) = u` and
`T.triVerts t (j + 2) = v`. If all the third vertices `T.triVerts t j` belong to one
`!c`-cluster, there are arms of both colors across the annulus with radii
`s + 2 * T.dMax` and `S - 2 * T.dMax`. -/
theorem facing_arms_of_rim (T : PeriodicTriangulation) (c : Bool) (x : ℂ) {s S : ℝ}
    (hsS : s + 2 * T.dMax < S - 2 * T.dMax) (ω : T.V → Bool)
    (P : List T.V) (hP_len : 2 ≤ P.length) (hP_walk : IsVertexWalk T.G P)
    (hP_col : ∀ v ∈ P, ω v = c)
    (hP_in : ∃ v ∈ P, ‖T.pos v - x‖ < s)
    (hP_out : ∃ v ∈ P, S ≤ ‖T.pos v - x‖)
    (hfacing_conn : ∀ (i₁ i₂ : ℕ) (hi₁ : i₁ + 1 < P.length) (hi₂ : i₂ + 1 < P.length)
      (t₁ t₂ : T.F) (j₁ j₂ : Fin 3),
      T.triVerts t₁ (j₁ + 1) = P[i₁] → T.triVerts t₁ (j₁ + 2) = P[i₁ + 1] →
      T.triVerts t₂ (j₂ + 1) = P[i₂] → T.triVerts t₂ (j₂ + 2) = P[i₂ + 1] →
      ∃ w : T.G.Walk (T.triVerts t₁ j₁) (T.triVerts t₂ j₂),
        ∀ z ∈ w.support, ω z = !c) :
    (∃ l₁ : List T.V, IsArmIn T Set.univ c x (s + 2 * T.dMax) (S - 2 * T.dMax) ω l₁) ∧
    (∃ l₂ : List T.V, IsArmIn T Set.univ (!c) x (s + 2 * T.dMax) (S - 2 * T.dMax) ω l₂) := by
  have hd : 0 ≤ T.dMax := T.dMax_nonneg
  -- Extract indices `k_in, k_out` in `P` visiting `B(x, s)` and leaving `B(x, S)`
  rcases hP_in with ⟨v_in, hv_in_mem, hv_in_dist⟩
  rcases hP_out with ⟨v_out, hv_out_mem, hv_out_dist⟩
  obtain ⟨k_in, hk_in_lt, hk_in_eq⟩ := List.getElem_of_mem hv_in_mem
  obtain ⟨k_out, hk_out_lt, hk_out_eq⟩ := List.getElem_of_mem hv_out_mem
  -- Pick edge indices `e_in, e_out` incident to `P[k_in]` and `P[k_out]`
  have hedge_of_idx : ∀ (k : ℕ) (hk : k < P.length),
      ∃ e : ℕ, ∃ he : e + 1 < P.length, P[e] = P[k] ∨ P[e + 1] = P[k] := by
    intro k hk
    by_cases hlast : k + 1 < P.length
    · exact ⟨k, hlast, Or.inl rfl⟩
    · refine ⟨k - 1, by omega, Or.inr ?_⟩
      congr 1; omega
  -- Helper: extract a walk along `P` between any two indices `a, b < P.length`
  have hwalk_P : ∀ (a b : ℕ) (ha : a < P.length) (hb : b < P.length),
      ∃ w : T.G.Walk P[a] P[b], ∀ z ∈ w.support, ω z = c ∧ T.pos z ∈ (Set.univ : Set ℂ) := by
    have hstep_le : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b < P.length),
        ∃ w : T.G.Walk P[a] P[b], ∀ z ∈ w.support, ω z = c ∧ T.pos z ∈ (Set.univ : Set ℂ) := by
      intro a b hab
      induction b with
      | zero =>
        intro hb
        have ha0 : a = 0 := by omega
        subst ha0
        exact ⟨Walk.nil, fun z hz => by
          have : z = P[0] := by simpa using hz
          subst this; exact ⟨hP_col _ (List.getElem_mem hb), trivial⟩⟩
      | succ b ih =>
        intro hb
        by_cases heq : a = b + 1
        · subst heq
          exact ⟨Walk.nil, fun z hz => by
            have : z = P[b + 1] := by simpa using hz
            subst this; exact ⟨hP_col _ (List.getElem_mem hb), trivial⟩⟩
        · obtain ⟨w, hw⟩ := ih (by omega) (by omega)
          have hadj : T.G.Adj P[b] P[b + 1] := hP_walk b hb
          refine ⟨w.append (Walk.cons hadj Walk.nil), fun z hz => ?_⟩
          have hz' : z ∈ w.support ∨ z = P[b + 1] := by
            simpa [Walk.support_append] using hz
          rcases hz' with hz1 | rfl
          · exact hw z hz1
          · exact ⟨hP_col _ (List.getElem_mem hb), trivial⟩
    intro a b ha hb
    by_cases hab : a ≤ b
    · exact hstep_le a b hab hb
    · obtain ⟨w, hw⟩ := hstep_le b a (by omega) ha
      refine ⟨w.reverse, fun z hz => hw z ?_⟩
      simpa [Walk.support_reverse] using hz
  constructor
  · -- Part (a): Black (`c`) arm trimmed from `P`
    obtain ⟨wB, hwB⟩ := hwalk_P k_in k_out hk_in_lt hk_out_lt
    have huB : ‖T.pos P[k_in] - x‖ < s + 2 * T.dMax := by rw [hk_in_eq]; linarith
    have hvB : S - 2 * T.dMax ≤ ‖T.pos P[k_out] - x‖ := by rw [hk_out_eq]; linarith
    exact exists_arm_of_monochromatic_walk T Set.univ c x hsS ω wB hwB huB hvB
  · -- Part (b): White (`!c`) arm trimmed from the white walk connecting `w_in` to `w_out`
    obtain ⟨e_in, he_in, hinc_in⟩ := hedge_of_idx k_in hk_in_lt
    obtain ⟨e_out, he_out, hinc_out⟩ := hedge_of_idx k_out hk_out_lt
    obtain ⟨⟨t_in, j_in⟩, ⟨ht_in1, ht_in2⟩, _⟩ := T.edge_two_faces (hP_walk e_in he_in)
    obtain ⟨⟨t_out, j_out⟩, ⟨ht_out1, ht_out2⟩, _⟩ := T.edge_two_faces (hP_walk e_out he_out)
    obtain ⟨wW, hwW⟩ := hfacing_conn e_in e_out he_in he_out t_in t_out j_in j_out
      ht_in1 ht_in2 ht_out1 ht_out2
    -- Distance bound for `w_in = T.triVerts t_in j_in`: `‖pos w_in - x‖ < s + 2 dMax`
    have huW : ‖T.pos (T.triVerts t_in j_in) - x‖ < s + 2 * T.dMax := by
      have htri : ‖T.pos (T.triVerts t_in j_in) - T.pos P[k_in]‖ ≤ T.dMax := by
        rcases hinc_in with h1 | h2
        · rw [← h1, ← ht_in1]; exact T.tri_vertex_dist_le_dMax t_in j_in (j_in + 1)
        · rw [← h2, ← ht_in2]; exact T.tri_vertex_dist_le_dMax t_in j_in (j_in + 2)
      have htri_ineq : ‖T.pos (T.triVerts t_in j_in) - x‖ ≤
          ‖T.pos (T.triVerts t_in j_in) - T.pos P[k_in]‖ + ‖T.pos P[k_in] - x‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (T.pos (T.triVerts t_in j_in) - T.pos P[k_in]) (T.pos P[k_in] - x)
      rw [hk_in_eq] at htri htri_ineq
      linarith
    -- Distance bound for `w_out = T.triVerts t_out j_out`: `S - 2 dMax ≤ ‖pos w_out - x‖`
    have hvW : S - 2 * T.dMax ≤ ‖T.pos (T.triVerts t_out j_out) - x‖ := by
      have htri : ‖T.pos P[k_out] - T.pos (T.triVerts t_out j_out)‖ ≤ T.dMax := by
        rcases hinc_out with h1 | h2
        · rw [← h1, ← ht_out1]; exact T.tri_vertex_dist_le_dMax t_out (j_out + 1) j_out
        · rw [← h2, ← ht_out2]; exact T.tri_vertex_dist_le_dMax t_out (j_out + 2) j_out
      have htri_ineq : ‖T.pos P[k_out] - x‖ ≤
          ‖T.pos P[k_out] - T.pos (T.triVerts t_out j_out)‖ +
            ‖T.pos (T.triVerts t_out j_out) - x‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (T.pos P[k_out] - T.pos (T.triVerts t_out j_out))
            (T.pos (T.triVerts t_out j_out) - x)
      rw [hk_out_eq] at htri htri_ineq
      linarith
    exact exists_arm_of_monochromatic_walk T Set.univ (!c) x hsS ω wW
      (fun z hz => ⟨hwW z hz, trivial⟩) huW hvW

/-! ### 3. Lemma 2.24(2): Menger Two-Site Cut & Two-Site Gates -/

/-- Contrapositive of Menger's theorem (`PercolationRSW.Menger.exists_disjointPaths`):
in any finite simple graph `K` on `V`, if there do not exist `k` mutually vertex-disjoint
`A`--`B` paths, then there exists a finite vertex separator `S : Finset V` of size `S.card < k`
meeting every `A`--`B` path. -/
theorem menger_exists_small_separator {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) (A B : Set V) (k : ℕ)
    (hno : ¬ Menger.HasDisjointPaths K A B k) :
    ∃ S : Finset V, S.card < k ∧ ∀ P : Menger.PathFromTo K A B, ∃ x ∈ P.walk.support, x ∈ S := by
  classical
  by_contra hall
  push Not at hall
  apply hno
  apply Menger.exists_disjointPaths K A B inferInstance k
  intro S hS_sep
  let Sfin : Finset V := S.toFinite.toFinset
  have hSfin_eq : (Sfin : Set V) = S := Set.Finite.coe_toFinset _
  have hncard : S.ncard = Sfin.card := by
    rw [← hSfin_eq, Set.ncard_coe_finset]
  rw [hncard]
  by_contra hlt
  push Not at hlt
  obtain ⟨P, hP⟩ := hall Sfin hlt
  obtain ⟨x, hx, hxS⟩ := hS_sep P
  exact hP x hx (by rwa [← hSfin_eq] at hxS)

/-- Induced monochromatic subgraph on the finite vertex set `{v ∈ A_verts | ω v = c}`. -/
def colorInducedGraph (T : PeriodicTriangulation) (A_verts : Finset T.V) (ω : T.V → Bool)
    (c : Bool) : SimpleGraph {v : T.V // v ∈ A_verts ∧ ω v = c} :=
  T.G.induce {v : T.V | v ∈ A_verts ∧ ω v = c}

/-- **Lemma 2.24(2) — Menger Two-Site Cut (`two_site_color_cut`)**:
Let `A_verts : Finset T.V` be any finite vertex set (e.g. a triangulated annulus `V(𝒜)`),
`C_in, C_out : Set T.V` two boundary sets, and `c : Bool` a color (`true` = black, `false` = white).
If the maximum number of mutually vertex-disjoint `c`-colored paths in `A_verts` joining
`C_in` to `C_out` is at most `2` (i.e. `¬ HasDisjointPaths ... 3`), then there exists a cut set
`K : Finset T.V` of at most `2` vertices in `A_verts` of color `c` such that recoloring `K` to
`!c` destroys EVERY `c`-colored walk in `A_verts` from `C_in` to `C_out`! -/
theorem two_site_color_cut (T : PeriodicTriangulation) (A_verts : Finset T.V)
    (C_in C_out : Set T.V) (ω : T.V → Bool) (c : Bool)
    (hno3 : ¬ Menger.HasDisjointPaths (colorInducedGraph T A_verts ω c)
        {v | v.1 ∈ C_in} {v | v.1 ∈ C_out} 3) :
    ∃ K : Finset T.V, K.card ≤ 2 ∧ (∀ v ∈ K, v ∈ A_verts ∧ ω v = c) ∧
      let ω' : T.V → Bool := fun v => if v ∈ K then !c else ω v
      ∀ (u v : T.V) (w : T.G.Walk u v),
        u ∈ C_in → v ∈ C_out → (∀ z ∈ w.support, z ∈ A_verts ∧ ω' z = c) → False := by
  classical
  let V_c := {v : T.V // v ∈ A_verts ∧ ω v = c}
  have _ : Finite V_c :=
    Finite.of_injective (fun x : V_c => (⟨x.1, x.2.1⟩ : {v : T.V // v ∈ A_verts}))
      (fun _ _ h => Subtype.ext (congrArg (fun y : {v : T.V // v ∈ A_verts} => y.1) h))
  let _ : Fintype V_c := Fintype.ofFinite V_c
  obtain ⟨S, hScard, hSsep⟩ := menger_exists_small_separator
    (colorInducedGraph T A_verts ω c) {v | v.1 ∈ C_in} {v | v.1 ∈ C_out} 3 hno3
  let K : Finset T.V := S.image Subtype.val
  refine ⟨K, ?_, ?_, ?_⟩
  · -- `K.card ≤ 2`
    exact Nat.le_of_lt_succ (lt_of_le_of_lt Finset.card_image_le hScard)
  · -- `∀ v ∈ K, v ∈ A_verts ∧ ω v = c`
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨⟨v', hv'⟩, _, rfl⟩
    exact hv'
  · -- Recoloring `K` to `!c` destroys every `c`-walk in `A_verts` from `C_in` to `C_out`
    intro ω' u v w hu hv hgood
    -- Every vertex of `w` has `z ∉ K` (since `ω' z = c ≠ !c`) and `z ∈ A_verts ∧ ω z = c`!
    have hnotK : ∀ z ∈ w.support, z ∉ K := by
      intro z hz hzK
      have h1 := (hgood z hz).2
      simp only [ω', hzK, ↓reduceIte] at h1
      cases c <;> simp at h1
    have horig : ∀ z ∈ w.support, z ∈ A_verts ∧ ω z = c := by
      intro z hz
      have h1 := hgood z hz
      have hnk := hnotK z hz
      refine ⟨h1.1, ?_⟩
      simpa [ω', hnk] using h1.2
    -- Lift `w` to a walk in `colorInducedGraph T A_verts ω c`!
    have hlift : ∀ {a b : T.V} (p : T.G.Walk a b)
        (hp : ∀ z ∈ p.support, z ∈ A_verts ∧ ω z = c),
        ∃ p' : (colorInducedGraph T A_verts ω c).Walk
            ⟨a, hp a (Walk.start_mem_support p)⟩ ⟨b, hp b (Walk.end_mem_support p)⟩,
          ∀ x ∈ p'.support, x.1 ∈ p.support := by
      intro a b p
      induction p with
      | @nil a =>
        intro hp
        refine ⟨Walk.nil, fun x hx => ?_⟩
        have hx' : x = ⟨a, hp a (Walk.start_mem_support (Walk.nil : T.G.Walk a a))⟩ := by
          simpa using hx
        rw [hx']; simp
      | @cons a b d hab q ih =>
        intro hp
        have hq : ∀ z ∈ q.support, z ∈ A_verts ∧ ω z = c :=
          fun z hz => hp z (by simp [hz])
        obtain ⟨q', hq'⟩ := ih hq
        have hab' : (colorInducedGraph T A_verts ω c).Adj
            ⟨a, hp a (Walk.start_mem_support (Walk.cons hab q))⟩
            ⟨b, hq b (Walk.start_mem_support q)⟩ := hab
        refine ⟨Walk.cons hab' q', fun x hx => ?_⟩
        simp only [Walk.support_cons, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (hq' x hx')
    obtain ⟨w', hw'⟩ := hlift w horig
    let P : Menger.PathFromTo (colorInducedGraph T A_verts ω c)
        {v | v.1 ∈ C_in} {v | v.1 ∈ C_out} :=
      ⟨⟨u, horig u (Walk.start_mem_support w)⟩,
       ⟨v, horig v (Walk.end_mem_support w)⟩,
       w'.bypass, w'.bypass_isPath, hu, hv⟩
    obtain ⟨x, hx_sup, hx_S⟩ := hSsep P
    have hx_w' : x ∈ w'.support := w'.support_bypass_subset_support hx_sup
    have hx_w : x.1 ∈ w.support := hw' x hx_w'
    have hx_K : x.1 ∈ K := Finset.mem_image.mpr ⟨x, hx_S, rfl⟩
    exact hnotK x.1 hx_w hx_K

/-- **Lemma 2.24(2) — Two-Site Black Cut** (specialization to `c = true`). -/
theorem two_site_black_cut (T : PeriodicTriangulation) (A_verts : Finset T.V)
    (C_in C_out : Set T.V) (ω : T.V → Bool)
    (hno3 : ¬ Menger.HasDisjointPaths (colorInducedGraph T A_verts ω true)
        {v | v.1 ∈ C_in} {v | v.1 ∈ C_out} 3) :
    ∃ K : Finset T.V, K.card ≤ 2 ∧ (∀ v ∈ K, v ∈ A_verts ∧ ω v = true) ∧
      let ω' : T.V → Bool := fun v => if v ∈ K then false else ω v
      ∀ (u v : T.V) (w : T.G.Walk u v),
        u ∈ C_in → v ∈ C_out → (∀ z ∈ w.support, z ∈ A_verts ∧ ω' z = true) → False :=
  two_site_color_cut T A_verts C_in C_out ω true hno3

/-- **Lemma 2.24(2) — Two-Site Gates Circuit**. The caller supplies an abstract predicate
`IsEssentialCircuit : List T.V → Prop`. For every coloring with no walk of color `c` from
`C_in` to `C_out` in `A_verts`, assume `hduality` gives a list of distinct vertices of color
`!c` in `A_verts` satisfying this predicate. If `ω` admits no three vertex-disjoint paths of
color `c` between these sets in `A_verts`, then some list `cyc` in `A_verts` satisfies `cyc.Nodup`
and `IsEssentialCircuit cyc`. At most two of its vertices have color `c` under `ω`. -/
theorem two_site_gates_circuit (T : PeriodicTriangulation) (A_verts : Finset T.V)
    (C_in C_out : Set T.V) (IsEssentialCircuit : List T.V → Prop)
    (ω : T.V → Bool) (c : Bool)
    (hno3 : ¬ Menger.HasDisjointPaths (colorInducedGraph T A_verts ω c)
        {v | v.1 ∈ C_in} {v | v.1 ∈ C_out} 3)
    (hduality : ∀ ω' : T.V → Bool,
      (∀ (u v : T.V) (w : T.G.Walk u v),
        u ∈ C_in → v ∈ C_out → (∀ z ∈ w.support, z ∈ A_verts ∧ ω' z = c) → False) →
      ∃ cyc : List T.V, cyc.Nodup ∧ IsEssentialCircuit cyc ∧
        (∀ v ∈ cyc, v ∈ A_verts ∧ ω' v = !c)) :
    ∃ cyc : List T.V, cyc.Nodup ∧ IsEssentialCircuit cyc ∧
      (∀ v ∈ cyc, v ∈ A_verts) ∧
      (cyc.toFinset.filter (fun v => ω v = c)).card ≤ 2 := by
  classical
  obtain ⟨K, hKcard, _, hcut⟩ := two_site_color_cut T A_verts C_in C_out ω c hno3
  let ω' : T.V → Bool := fun v => if v ∈ K then !c else ω v
  obtain ⟨cyc, hnodup, hess, hcyc_col⟩ := hduality ω' hcut
  refine ⟨cyc, hnodup, hess, fun v hv => (hcyc_col v hv).1, ?_⟩
  have hsub : cyc.toFinset.filter (fun v => ω v = c) ⊆ K := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hv_cyc, hωv⟩
    have hω'v : ω' v = !c := (hcyc_col v (List.mem_toFinset.mp hv_cyc)).2
    by_contra hnotK
    simp only [ω', hnotK, ↓reduceIte, hωv] at hω'v
    cases c <;> simp at hω'v
  exact le_trans (Finset.card_le_card hsub) hKcard

end PercolationRSW
