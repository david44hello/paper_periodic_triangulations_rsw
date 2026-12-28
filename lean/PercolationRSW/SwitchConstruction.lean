-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FiveArmSwitch
public import PercolationRSW.FiveArmCover

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Finding a five-arm switching vertex (Proposition 2.17)

Use a discrete form of the Hex argument on the whole patch. Count directed edges
between the two clusters attached to the two landing arcs. Interior edge counts
cancel in pairs. A face with nonzero count has a vertex outside both clusters,
which by propagation must be on the deleted part of the crossing. Alternating
endpoints then force this vertex to be both the first contact from one end
and the last from the other.

## Entry points

* `Landed.switch` proves equality of the two extremal contacts. The given
  landings need not be ordered. They can be walks in the whole upper disk.
  `Crown.landed` also handles the presentation by a smaller disk bounded by
  the two landing paths. Neither presentation needs a disk cut along the
  newly selected arm.
* `Floor.contact` proves the downward connection from a no-detour property
  in the closed lower disk. Alternatively `Middle.crosses_of_rails` and
  `Middle.prepare` construct a simple crossing with downward connections
  everywhere, before any upper landing data.
* `switchIn_of_walks` and `lower_switch_of_walks` use boundary indices,
  incoming walks, a lower disk and one bottom extension. For a separately
  extended horizontal crossing use `Stage.switchIn_of_floor` or
  `Stage.switchIn_of_frontier`. The upper crossing input is available from
  `FiveArmSwitch.Disk.OrderedArcs.crossing`.
* `global_of_witness` uses the selected arms and their Euclidean shell data.
  `Stage.global_of_floor` and `Stage.global_of_frontier` give versions using
  shell data for predetermined support sets.

The geometric construction of the initial disks, their placements and
inclusions, the incoming walks, and Euclidean shell separation are external
inputs. All path selection and disjointness arguments here are deterministic.
-/

namespace PercolationRSW.SwitchConstruction

open SimpleGraph FiveArmSwitch
open scoped Classical

variable {T : PeriodicTriangulation} {D : Region T} {ω : T.V → Bool}
  {a c : Bool} {U S : Set T.V} {v x y : T.V}

/-- Monochromatic connection in a specified region, with an extra support constraint.
Singleton walks are allowed. -/
def Reaches (D : Region T) (ω : T.V → Bool) (a : Bool) (U S : Set T.V) (x : T.V) : Prop :=
  ∃ z ∈ S, ∃ w : D.graph.Walk x z, ∀ y ∈ w.support, y ∈ D.vertices ∧ y ∈ U ∧ ω y = a

theorem Reaches.start (h : Reaches D ω a U S x) : x ∈ D.vertices ∧ x ∈ U ∧ ω x = a := by
  obtain ⟨_, _, w, hw⟩ := h
  exact hw _ w.start_mem_support

theorem Reaches.here (hx : x ∈ D.vertices) (hu : x ∈ U) (hc : ω x = a) (hs : x ∈ S) :
    Reaches D ω a U S x :=
  ⟨x, hs, .nil, by simpa using And.intro hx (And.intro hu hc)⟩

theorem Reaches.step (h : Reaches D ω a U S y) (hxy : D.graph.Adj x y)
    (hx : x ∈ D.vertices) (hu : x ∈ U) (hc : ω x = a) : Reaches D ω a U S x := by
  obtain ⟨z, hz, w, hw⟩ := h
  refine ⟨z, hz, .cons hxy w, ?_⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨hx, hu, hc⟩
  · exact hw b hb

/-- The first edge from the base to a monochromatic path. -/
def Contact (D : Region T) (ω : T.V → Bool) (a : Bool) (U S : Set T.V) (v : T.V) : Prop :=
  ∃ x, D.graph.Adj v x ∧ Reaches D ω a U S x

/-- A closed primal disk with a chosen first boundary vertex. -/
structure Patch (T : PeriodicTriangulation) where
  cyc : List T.V
  simple : T.IsSimplePrimalCycle cyc
  ccw : IsLexMaxCCW (cyc.map T.pos)

namespace Patch

variable (P : Patch T)

abbrev n := P.cyc.length
noncomputable abbrev faces := T.interiorFaces P.cyc
noncomputable abbrev disk := Disk.region T P.faces
abbrev B := Disk.boundaryAt P.simple 0

def arc (i j : ℕ) : Set T.V := P.B '' Set.Icc i j

lemma boundary : Disk.Boundary T P.faces P.n P.B :=
  Disk.boundary_of_cycle P.simple P.ccw 0

lemma inside (i : ℕ) : P.B i ∈ P.disk.vertices :=
  T.cyc_subset_vertsOfFaces P.simple P.ccw _ (List.getElem_mem _)

lemma close : P.B P.n = P.B 0 := by
  simp [B, Disk.boundaryAt, n]

def dart (d : T.F × Fin 3) (w : T.V → T.V → ℤ) : ℤ :=
  w (T.triVerts d.1 (d.2 + 1)) (T.triVerts d.1 (d.2 + 2))

/-- Discrete Stokes formula, with the actual edges of the interior faces. -/
theorem sum_boundary (w : T.V → T.V → ℤ) (skew : ∀ x y, w x y = -w y x)
    (zero : ∀ t ∈ P.faces, (∑ j : Fin 3, dart (T := T) (t,j) w) = 0) :
    ∑ i ∈ Finset.range P.n, w (P.B i) (P.B (i+1)) = 0 := by
  let all := P.faces ×ˢ (Finset.univ : Finset (Fin 3))
  let inner (d : T.F × Fin 3) := (T.oppFace d).1 ∈ P.faces
  let f (d : T.F × Fin 3) := dart (T := T) d w
  have full : ∑ d ∈ all, f d = 0 := by
    rw [Finset.sum_product]
    exact Finset.sum_eq_zero zero
  have cancel : ∑ d ∈ all.filter inner, f d = 0 := by
    have swap (d) (hd : d ∈ all.filter inner) : T.oppFace d ∈ all.filter inner := by
      simp only [all, inner, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true, T.oppFace_invol] at hd ⊢
      exact hd.symm
    have eq : ∑ d ∈ all.filter inner, f d = ∑ d ∈ all.filter inner, -f d := by
      refine Finset.sum_bij (fun d _ => T.oppFace d) swap ?_ ?_ ?_
      · intro d _ e _ h
        simpa only [T.oppFace_invol] using congrArg T.oppFace h
      · intro d hd
        exact ⟨_, swap d hd, T.oppFace_invol d⟩
      · rintro ⟨t,j⟩ _
        simp only [f, dart, T.oppFace_verts_1, T.oppFace_verts_2]
        exact skew _ _
    rw [Finset.sum_neg_distrib] at eq
    omega
  rw [← Finset.sum_filter_add_sum_filter_not all inner f, cancel, zero_add] at full
  rw [← full]
  choose t ht j hj hx hy using P.boundary.side
  refine Finset.sum_bij (fun i hi => (t i (Finset.mem_range.mp hi),
    j i (Finset.mem_range.mp hi))) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨ht _ _, Finset.mem_univ _⟩, hj _ _⟩
  · intro i hi l hl h
    have hi' := Finset.mem_range.mp hi
    have hl' := Finset.mem_range.mp hl
    apply P.boundary.inj i hi' l hl'
    rw [hx i hi', hx l hl', (Prod.mk.inj h).1, (Prod.mk.inj h).2]
  · rintro ⟨u,k⟩ h
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
    have hu := (Finset.mem_product.mp h₁).1
    obtain ⟨i, h₃, h₄⟩ := (T.exact_boundary_interiorFaces P.simple P.ccw).2 u hu k |>.mp h₂
    have e₁ : P.B i = T.triVerts u (k+1) := by
      simpa only [B, Disk.boundaryAt, Nat.add_zero, Nat.mod_eq_of_lt i.isLt] using h₃
    have e₂ : P.B (i.val+1) = T.triVerts u (k+2) := by
      simpa only [B, Disk.boundaryAt, Nat.add_zero] using h₄
    refine ⟨i.val, Finset.mem_range.mpr i.isLt, ?_⟩
    exact (T.edge_two_faces (P.simple.2.2 i)).unique
      (y₁ := (t i i.isLt, j i i.isLt)) (y₂ := (u,k))
      ⟨(hx i i.isLt).symm.trans (e₁.trans h₃.symm),
       (hy i i.isLt).symm.trans (e₂.trans h₄.symm)⟩ ⟨h₃.symm, h₄.symm⟩
  · intro i hi
    exact congrArg₂ w (hx i (Finset.mem_range.mp hi)) (hy i (Finset.mem_range.mp hi))

private noncomputable def bit (p : Prop) : ℤ := if p then 1 else 0

private noncomputable def flow (A Z : T.V → Prop) (x y : T.V) : ℤ :=
  bit (A x) * bit (Z y) - bit (Z x) * bit (A y)

/-- A nonzero signed count forces a face meeting both classes and their complement. -/
private theorem mixed (A Z : T.V → Prop) (disj : ∀ x, A x → ¬Z x)
    (count : ∑ i ∈ Finset.range P.n, flow (T := T) A Z (P.B i) (P.B (i+1)) ≠ 0) :
    ∃ t ∈ P.faces, ∃ i j k : Fin 3, A (T.triVerts t i) ∧ Z (T.triVerts t j) ∧
      ¬A (T.triVerts t k) ∧ ¬Z (T.triVerts t k) := by
  by_contra bad
  refine count (P.sum_boundary _ (by intros; unfold flow; ring) ?_)
  intro t ht
  by_cases ha : ∃ i, A (T.triVerts t i)
  · by_cases hz : ∃ j, Z (T.triVerts t j)
    · obtain ⟨i, hi⟩ := ha
      obtain ⟨j, hj⟩ := hz
      have one (k : Fin 3) : bit (Z (T.triVerts t k)) = 1 - bit (A (T.triVerts t k)) := by
        by_cases h : A (T.triVerts t k)
        · simp [bit, h, disj _ h]
        · have h' : Z (T.triVerts t k) := by
            by_contra h'
            exact bad ⟨t, ht, i, j, k, hi, hj, h, h'⟩
          simp [bit, h, h']
      simp only [Fin.sum_univ_three, dart, flow, one]
      norm_num
      ring
    · push Not at hz
      simp [dart, flow, bit, hz]
  · push Not at ha
    simp [dart, flow, bit, ha]

private theorem face_adj {t : T.F} (ht : t ∈ P.faces) {i j : Fin 3} (h : i ≠ j) :
    P.disk.graph.Adj (T.triVerts t i) (T.triVerts t j) := by
  apply (T.mem_edgesOfFaces_iff _ _).mpr
  refine ⟨t, ht, ?_⟩
  fin_cases i <;> fin_cases j <;> first
    | exact (h rfl).elim
    | exact ⟨0, rfl⟩
    | exact ⟨1, rfl⟩
    | exact ⟨2, rfl⟩
    | exact ⟨0, Sym2.eq_swap⟩
    | exact ⟨1, Sym2.eq_swap⟩
    | exact ⟨2, Sym2.eq_swap⟩

private theorem face_inside {t : T.F} (ht : t ∈ P.faces) (i : Fin 3) :
    T.triVerts t i ∈ P.disk.vertices :=
  (T.mem_vertsOfFaces_iff _ _).mpr ⟨t, ht, i, rfl⟩

lemma step {i : ℕ} (hi : i < P.n) : P.disk.graph.Adj (P.B i) (P.B (i+1)) := by
  obtain ⟨t, ht, j, _, hx, hy⟩ := P.boundary.side i hi
  rw [hx, hy]
  exact P.face_adj ht (by fin_cases j <;> decide)

/-- Propagation of a cluster on an arc gives the jump in the indicator of
the opposite cluster. The values at the shared corner work for either color. -/
private theorem count_one (A Z : T.V → Prop) (disj : ∀ x, A x → ¬Z x)
    {p : ℕ} (hp : p < P.n)
    (off : ¬A (P.B 0) ∧ ¬Z (P.B 0)) (last : ¬A (P.B (P.n-1)))
    (joint : A (P.B p) ∨ Z (P.B p))
    (left : ∀ i, i < p →
      (Z (P.B i) → A (P.B (i+1)) ∨ Z (P.B (i+1))) ∧
      (Z (P.B (i+1)) → A (P.B i) ∨ Z (P.B i)))
    (right : ∀ i, p ≤ i → i+1 < P.n →
      (A (P.B i) → A (P.B (i+1)) ∨ Z (P.B (i+1))) ∧
      (A (P.B (i+1)) → A (P.B i) ∨ Z (P.B i))) :
    ∑ i ∈ Finset.range P.n, flow (T := T) A Z (P.B i) (P.B (i+1)) = 1 := by
  have disj' (x) (h : Z x) : ¬ A x := fun h' => disj x h' h
  let H (i : ℕ) : ℤ :=
    if i ≤ p then bit (Z (P.B i)) else if i < P.n then 1 - bit (A (P.B i)) else 1
  have l (i) (hi : i ≤ p) : H i = bit (Z (P.B i)) := by simp [H, hi]
  have r (i) (hi : p ≤ i) (hn : i < P.n) : H i = 1 - bit (A (P.B i)) := by
    rcases hi.eq_or_lt with rfl | hlt
    · rw [l _ le_rfl]
      rcases joint with h | h
      · simp [bit, h, disj _ h]
      · simp [bit, h, disj' _ h]
    · simp [H, hn, hlt.not_ge]
  have h0 : H 0 = 0 := by rw [l _ (Nat.zero_le _)]; simp [bit, off.2]
  have hn : H P.n = 1 := by simp [H, hp.not_ge]
  have inc (i : ℕ) (hi : i < P.n) :
      flow (T := T) A Z (P.B i) (P.B (i+1)) = H (i+1) - H i := by
    by_cases h' : i < p
    · rw [l i h'.le, l (i+1) h']
      obtain ⟨h₁,h₂⟩ := left i h'
      by_cases hz : Z (P.B i) <;> by_cases hw : Z (P.B (i+1))
      · simp [flow, bit, hz, hw, disj' _ hz, disj' _ hw]
      · simp [flow, bit, hz, hw, (h₁ hz).resolve_right hw]
      · simp [flow, bit, hz, hw, (h₂ hw).resolve_right hz]
      · simp [flow, bit, hz, hw]
    rw [r i (by omega) hi]
    by_cases h'' : i+1 < P.n
    · rw [r (i+1) (by omega) h'']
      obtain ⟨h₁,h₂⟩ := right i (by omega) h''
      by_cases ha : A (P.B i) <;> by_cases hb : A (P.B (i+1))
      · simp [flow, bit, ha, hb, disj _ ha, disj _ hb]
      · simp [flow, bit, ha, hb, (h₁ ha).resolve_left hb]
      · simp [flow, bit, ha, hb, (h₂ hb).resolve_left ha]
      · simp [flow, bit, ha, hb]
    · have ha : ¬ A (P.B i) := by rw [show i = P.n-1 by omega]; exact last
      rw [show i+1 = P.n by omega, hn, P.close]
      simp [flow, bit, off.1, off.2, ha]
  calc
    _ = ∑ i ∈ Finset.range P.n, (H (i+1) - H i) :=
      Finset.sum_congr rfl fun i hi => inc i (Finset.mem_range.mp hi)
    _ = 1 := by rw [Finset.sum_range_sub, hn, h0, sub_zero]

private theorem either_color (x : T.V) (ω : T.V → Bool) (a : Bool) :
    ω x = a ∨ ω x = !a := by
  cases a <;> cases ω x <;> decide

/-- Count contacts on the full disk, allowing uncolored margins on either
side of the two target arcs. It suffices that each margin excludes the
cluster attached to the opposite arc. -/
theorem two_contacts_between {E : Set T.V} {m p l : ℕ}
    (hmp : m ≤ p) (hpl : p ≤ l) (hl : l < P.n)
    (free : ∀ i, m ≤ i → i ≤ l → P.B i ∉ E)
    (off : ¬ Reaches P.disk ω a Eᶜ (P.arc m p) (P.B 0))
    (early : ∀ i ≤ m, ¬ Reaches P.disk ω (!a) Eᶜ (P.arc p l) (P.B i))
    (late : ∀ i, l ≤ i → i < P.n → ¬ Reaches P.disk ω a Eᶜ (P.arc m p) (P.B i)) :
    ∃ v ∈ E, Contact P.disk ω a Eᶜ (P.arc m p) v ∧
      Contact P.disk ω (!a) Eᶜ (P.arc p l) v := by
  let A := Reaches P.disk ω a Eᶜ (P.arc m p)
  let Z := Reaches P.disk ω (!a) Eᶜ (P.arc p l)
  have disj (x) (ha : A x) (hz : Z x) : False := by
    have h := (Reaches.start ha).2.2.symm.trans (Reaches.start hz).2.2
    cases a <;> cases h
  have atA (i) (h₁ : m ≤ i) (h₂ : i ≤ p) (hc : ω (P.B i) = a) : A (P.B i) :=
    Reaches.here (P.inside i) (free _ h₁ (by omega)) hc ⟨i, ⟨h₁, h₂⟩, rfl⟩
  have atZ (i) (h₁ : p ≤ i) (h₂ : i ≤ l) (hc : ω (P.B i) = !a) : Z (P.B i) :=
    Reaches.here (P.inside i) (free _ (by omega) h₂) hc ⟨i, ⟨h₁, h₂⟩, rfl⟩
  have fromZ (i) (h₁ : m ≤ i) (h₂ : i ≤ p) {x} (h : P.disk.graph.Adj (P.B i) x)
      (hz : Z x) : A (P.B i) ∨ Z (P.B i) :=
    (either_color (P.B i) ω a).imp (atA i h₁ h₂)
      (Reaches.step hz h (P.inside i) (free i h₁ (by omega)))
  have fromA (i) (h₁ : p ≤ i) (h₂ : i ≤ l) {x} (h : P.disk.graph.Adj (P.B i) x)
      (ha : A x) : A (P.B i) ∨ Z (P.B i) :=
    (either_color (P.B i) ω a).imp
      (Reaches.step ha h (P.inside i) (free i (by omega) h₂)) (atZ i h₁ h₂)
  have hcount := P.count_one A Z disj (hpl.trans_lt hl) ⟨off, early _ (Nat.zero_le _)⟩
    (late _ (by omega) (by omega))
    ((either_color (P.B p) ω a).imp (atA p hmp le_rfl) (atZ p le_rfl hpl))
    (by
      intro i hi
      by_cases h : m ≤ i
      · exact ⟨fromZ _ (by omega) hi (P.step (by omega)).symm,
          fromZ _ h hi.le (P.step (by omega))⟩
      · exact ⟨fun hz => (early _ (by omega) hz).elim, fun hz => (early _ (by omega) hz).elim⟩)
    (by
      intro i hi hi'
      by_cases h : i+1 ≤ l
      · exact ⟨fromA _ (by omega) h (P.step (by omega)).symm,
          fromA _ hi (by omega) (P.step (by omega))⟩
      · exact ⟨fun ha => (late _ (by omega) (by omega) ha).elim,
          fun ha => (late _ (by omega) hi' ha).elim⟩)
  obtain ⟨t, ht, i, j, k, hi, hj, hki, hkj⟩ := P.mixed A Z disj (by omega)
  have ei := P.face_adj ht (show k ≠ i by rintro rfl; exact hki hi)
  have ej := P.face_adj ht (show k ≠ j by rintro rfl; exact hkj hj)
  refine ⟨_, ?_, ⟨_, ei, hi⟩, ⟨_, ej, hj⟩⟩
  by_contra h
  rcases either_color (T.triVerts t k) ω a with ha | hz
  · exact hki (Reaches.step hi ei (P.face_inside ht _) h ha)
  · exact hkj (Reaches.step hj ej (P.face_inside ht _) h hz)

/-- The two landing arcs run from index `m` through the shared corner `p`
and on to the last vertex. Delete `E`. The boundary before `m` may also
contain vertices proved inaccessible to both clusters. This extra latitude
allows the same lemma to be used below a lowest crossing. -/
theorem two_contacts {E : Set T.V} {m p : ℕ}
    (hm : 0 < m) (hmp : m ≤ p) (hp : p < P.n)
    (free : ∀ i, m ≤ i → i < P.n → P.B i ∉ E)
    (first : ω (P.B m) = a) (last : ω (P.B (P.n-1)) = !a)
    (off : ∀ i < m, ¬ Reaches P.disk ω a Eᶜ (P.arc m p) (P.B i) ∧
      ¬ Reaches P.disk ω (!a) Eᶜ (P.arc p (P.n-1)) (P.B i)) :
    ∃ v ∈ E, Contact P.disk ω a Eᶜ (P.arc m p) v ∧
      Contact P.disk ω (!a) Eᶜ (P.arc p (P.n-1)) v := by
  refine P.two_contacts_between hmp (show p ≤ P.n-1 by omega) (by omega)
    (fun i h h' => free i h (by omega)) (off 0 hm).1 ?_ ?_
  · intro i hi
    rcases hi.eq_or_lt with rfl | h
    · intro hz
      have bad := first.symm.trans hz.start.2.2
      cases a <;> cases bad
    · exact (off i h).2
  · intro i hi hi' ha
    rw [show i = P.n-1 by omega] at ha
    have bad := last.symm.trans ha.start.2.2
    cases a <;> cases bad

/-- A right-bound contact (to the earlier of the two arcs after the base) must
lie weakly to the right of every left-bound contact. The initial edges and all
boundary touches of both paths are allowed in the crossing theorem. -/
theorem contact_order {m p i j : ℕ} (hi : i < m) (hj : j < m)
    (ha : Contact P.disk ω a (P.arc 0 (m-1))ᶜ (P.arc m p) (P.B i))
    (hz : Contact P.disk ω (!a) (P.arc 0 (m-1))ᶜ (P.arc p (P.n-1)) (P.B j)) :
    j ≤ i := by
  by_contra! h
  rcases ha with ⟨x, hx, _, ⟨u, ⟨hu,hu'⟩, rfl⟩, w, hw⟩
  rcases hz with ⟨y, hy, _, ⟨t, ⟨ht,ht'⟩, rfl⟩, q, hq⟩
  have diff (b) (hb : b ∈ w.support) (hb' : b ∈ q.support) : False := by
    have he := (hw _ hb).2.2.symm.trans (hq _ hb').2.2
    cases a <;> cases he
  have hut : u < t := by
    apply lt_of_le_of_ne (hu'.trans ht)
    rintro rfl
    exact diff _ w.end_mem_support q.end_mem_support
  have meet := Disk.pathsMeet_of_cycle P.simple P.ccw 0 h (hj.trans_le hu) hut
    (show t ≤ P.n by omega)
  obtain ⟨b,hb,hb'⟩ := meet.walks (.cons hx w) (.cons hy q)
    (fun z h => (List.mem_cons.mp h).elim (fun he => he.symm ▸ P.inside i)
      (fun hz => (hw z hz).1))
    (fun z h => (List.mem_cons.mp h).elim (fun he => he.symm ▸ P.inside j)
      (fun hz => (hq z hz).1))
  rcases List.mem_cons.mp hb with rfl | hb
  · exact (List.mem_cons.mp hb').elim
      (fun he => h.ne (P.boundary.inj _ (by omega) _ (by omega) he))
      (fun hbi => (hq _ hbi).2.1 ⟨i, ⟨Nat.zero_le _, by omega⟩, rfl⟩)
  · rcases List.mem_cons.mp hb' with rfl | hb'
    · exact (hw _ hb).2.1 ⟨j, ⟨Nat.zero_le _, by omega⟩, rfl⟩
    · exact diff _ hb hb'

/-- On deleting the entire base, the two contact sets have a common extremum.
In particular the minimum and maximum are attained even for a one-vertex base. -/
theorem sweep {m p : ℕ} (hm : 0 < m) (hmp : m ≤ p) (hp : p < P.n)
    (first : ω (P.B m) = a) (last : ω (P.B (P.n-1)) = !a) :
    ∃ i, IsLeast {j | j < m ∧ Contact P.disk ω a (P.arc 0 (m-1))ᶜ (P.arc m p) (P.B j)} i ∧
      IsGreatest {j | j < m ∧ Contact P.disk ω (!a) (P.arc 0 (m-1))ᶜ
        (P.arc p (P.n-1)) (P.B j)} i := by
  have free (j) (hj : m ≤ j) (hj' : j < P.n) : P.B j ∉ P.arc 0 (m-1) := by
    rintro ⟨k, ⟨_, hk⟩, he⟩
    have := P.boundary.inj k (by omega) j hj' he
    omega
  have base (i) (hi : i < m) : P.B i ∈ P.arc 0 (m-1) :=
    ⟨i, ⟨Nat.zero_le _, by omega⟩, rfl⟩
  obtain ⟨_, ⟨i, ⟨_,hi⟩, rfl⟩, ha, hz⟩ := P.two_contacts hm hmp hp free first last
    (fun i hi => ⟨fun h => h.start.2.1 (base i hi), fun h => h.start.2.1 (base i hi)⟩)
  have hi' : i < m := by omega
  refine ⟨i, ⟨⟨hi', ha⟩, ?_⟩, ⟨⟨hi', hz⟩, ?_⟩⟩
  · exact fun _ hj => P.contact_order hj.1 hi' hj.2 hz
  · exact fun _ hj => P.contact_order hi' hj.1 ha hj.2

end Patch

/-- A finite segment as an actual walk, retaining its support bound. -/
theorem segment {V : Type*} {G : SimpleGraph V} (f : ℕ → V) {i j : ℕ} (h : i ≤ j)
    (step : ∀ k, i ≤ k → k < j → G.Adj (f k) (f (k+1))) :
    ∃ w : G.Walk (f i) (f j), ∀ x ∈ w.support, x ∈ f '' Set.Icc i j := by
  induction j, h using Nat.le_induction with
  | base =>
    refine ⟨.nil, ?_⟩
    simp
  | succ j hj ih =>
    obtain ⟨w, hw⟩ := ih (fun k hk hk' => step k hk (by omega))
    refine ⟨w.append (.cons (step j hj (by omega)) .nil), ?_⟩
    intro x hx
    simp only [Walk.mem_support_append_iff, Walk.support_cons, Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · obtain ⟨k, ⟨h₁,h₂⟩, rfl⟩ := hw _ hx
      exact ⟨k, ⟨h₁, by omega⟩, rfl⟩
    · exact ⟨j, ⟨hj, by omega⟩, rfl⟩
    · exact ⟨j+1, ⟨by omega, le_rfl⟩, rfl⟩

theorem Contact.extend {S' : Set T.V} (h : Contact D ω a U S v)
    (hland : ∀ z ∈ S, ω z = a → Reaches D ω a U S' z) :
    Contact D ω a U S' v := by
  obtain ⟨x, hx, z, hz, w, hw⟩ := h
  obtain ⟨b, hb, q, hq⟩ := hland z hz (hw _ w.end_mem_support).2.2
  refine ⟨x, hx, b, hb, w.append q, fun y hy => ?_⟩
  rw [Walk.mem_support_append_iff] at hy
  exact hy.elim (hw y) (hq y)

theorem Contact.mono {S' : Set T.V} (h : Contact D ω a U S v) (hs : S ⊆ S') :
    Contact D ω a U S' v := by
  obtain ⟨x, hx, z, hz, w, hw⟩ := h
  exact ⟨x, hx, z, hs hz, w, hw⟩

/-- Data on the upper disk, in counterclockwise order starting with the base.
Indices `0,...,m-1` lie on the crossing. Then follow the right landing path
to `r`, the two target arcs meeting at `p`, and the left landing path from `l`.
The two top arcs can be as short as one vertex. -/
structure Crown (T : PeriodicTriangulation) (ω : T.V → Bool) (a : Bool) where
  P : Patch T
  m : ℕ
  r : ℕ
  p : ℕ
  l : ℕ
  pos : 0 < m
  mr : m ≤ r
  rp : r ≤ p
  pl : p ≤ l
  last : l < P.n
  rightColor : ∀ i, m ≤ i → i ≤ r → ω (P.B i) = a
  leftColor : ∀ i, l ≤ i → i < P.n → ω (P.B i) = !a

namespace Crown

variable (C : Crown T ω a)

def base := C.P.arc 0 (C.m-1)
def right := C.P.arc C.r C.p
def left := C.P.arc C.p C.l

lemma on_base (i) (hi : i < C.m) : C.P.B i ∈ C.base :=
  ⟨i, ⟨Nat.zero_le _, by omega⟩, rfl⟩

lemma free (i) (hi : C.m ≤ i) (hn : i < C.P.n) : C.P.B i ∈ C.baseᶜ := by
  have := C.pos
  rintro ⟨j, ⟨_,hj⟩, he⟩
  have := C.P.boundary.inj j (by omega) i hn he
  omega

private lemma extend_right (z) (hz : z ∈ C.P.arc C.m C.p) (h : ω z = a) :
    Reaches C.P.disk ω a C.baseᶜ C.right z := by
  obtain ⟨i, ⟨hi, hi'⟩, rfl⟩ := hz
  have hr := C.rp
  have hp := C.pl
  have hn := C.last
  rcases le_total C.r i with hs | hs
  · exact Reaches.here (C.P.inside _) (C.free i hi (by omega)) h ⟨i, ⟨hs, hi'⟩, rfl⟩
  obtain ⟨w, hw⟩ := segment C.P.B hs (fun k _ _ => C.P.step (i := k) (by omega))
  refine ⟨_, ⟨C.r, ⟨le_rfl, hr⟩, rfl⟩, w, ?_⟩
  intro y hy
  obtain ⟨j, ⟨hj,hj'⟩, rfl⟩ := hw y hy
  exact ⟨C.P.inside _, C.free j (by omega) (by omega), C.rightColor j (by omega) hj'⟩

private lemma extend_left (z) (hz : z ∈ C.P.arc C.p (C.P.n-1)) (h : ω z = !a) :
    Reaches C.P.disk ω (!a) C.baseᶜ C.left z := by
  obtain ⟨i, ⟨hi, hi'⟩, rfl⟩ := hz
  have hr := C.mr
  have hp := C.rp
  have hl := C.pl
  have hn := C.last
  rcases le_total i C.l with hs | hs
  · exact Reaches.here (C.P.inside _) (C.free i (by omega) (by omega)) h
      ⟨i, ⟨hi, hs⟩, rfl⟩
  obtain ⟨w, hw⟩ := segment C.P.B hs (fun k _ _ => C.P.step (i := k) (by omega))
  refine ⟨_, ⟨C.l, ⟨C.pl, le_rfl⟩, rfl⟩, w.reverse, ?_⟩
  intro y hy
  rw [Walk.support_reverse, List.mem_reverse] at hy
  obtain ⟨j, ⟨hj,hj'⟩, rfl⟩ := hw y hy
  exact ⟨C.P.inside _, C.free j (by omega) (by omega), C.leftColor j hj (by omega)⟩

/-- The extremal contacts are taken with respect to the *actual* target sets,
after extending along the two given landing paths. Take `a = true` for the upper
bound. For the lower bound take `a = false` and `p = r`, so the left (black)
contact maximizes the index among paths to the entire top. -/
theorem switch :
    ∃ i, IsLeast {j | j < C.m ∧ Contact C.P.disk ω a C.baseᶜ C.right (C.P.B j)} i ∧
      IsGreatest {j | j < C.m ∧ Contact C.P.disk ω (!a) C.baseᶜ C.left (C.P.B j)} i := by
  have h := C.last
  obtain ⟨i, ha, hz⟩ := C.P.sweep C.pos (C.mr.trans C.rp) (C.pl.trans_lt C.last)
    (C.rightColor _ le_rfl C.mr) (C.leftColor _ (by omega) (by omega))
  refine ⟨i, ⟨⟨ha.1.1, ha.1.2.extend C.extend_right⟩, ?_⟩,
    ⟨⟨hz.1.1, hz.1.2.extend C.extend_left⟩, ?_⟩⟩
  · rintro j ⟨hj,hj'⟩
    refine ha.2 ⟨hj, hj'.mono ?_⟩
    rintro _ ⟨k, ⟨hk,hk'⟩, rfl⟩
    exact ⟨k, ⟨C.mr.trans hk, hk'⟩, rfl⟩
  · rintro j ⟨hj,hj'⟩
    refine hz.2 ⟨hj, hj'.mono ?_⟩
    rintro _ ⟨k, ⟨hk,hk'⟩, rfl⟩
    exact ⟨k, ⟨hk, by omega⟩, rfl⟩

end Crown

/-- The upper disk can also be supplied *before* trimming along the landing
paths. Delete the complete boundary run `0,...,m-1`. The two paths to
the specified top arcs may start anywhere along it. In particular no order
relation is assumed between the two attachment indices `i` and `j`. -/
structure Landed (T : PeriodicTriangulation) (ω : T.V → Bool) (a : Bool) where
  P : Patch T
  m : ℕ
  r : ℕ
  p : ℕ
  l : ℕ
  mr : m ≤ r
  rp : r ≤ p
  pl : p ≤ l
  last : l < P.n
  i : ℕ
  j : ℕ
  im : i < m
  jm : j < m
  toRight : Contact P.disk ω a (P.arc 0 (m-1))ᶜ (P.arc r p) (P.B j)
  toLeft : Contact P.disk ω (!a) (P.arc 0 (m-1))ᶜ (P.arc p l) (P.B i)

namespace Landed

variable (C : Landed T ω a)

/-- The full deleted segment. -/
def cut := C.P.arc 0 (C.m-1)
/-- Only this part between the given contacts needs a downward connection. -/
def base := C.P.arc C.i C.j
def right := C.P.arc C.r C.p
def left := C.P.arc C.p C.l

lemma on_cut (k) (hk : k < C.m) : C.P.B k ∈ C.cut :=
  ⟨k, ⟨Nat.zero_le _, by omega⟩, rfl⟩

lemma free (k) (hk : C.m ≤ k) (hn : k < C.P.n) : C.P.B k ∉ C.cut := by
  have := C.im
  rintro ⟨j, ⟨_,hj⟩, he⟩
  have := C.P.boundary.inj j (by omega) k hn he
  omega

/-- No assumption about the shape of the crossing is needed to order contacts. -/
theorem order {i j : ℕ} (hi : i < C.m) (hj : j < C.m)
    (hr : Contact C.P.disk ω a C.cutᶜ C.right (C.P.B j))
    (hl : Contact C.P.disk ω (!a) C.cutᶜ C.left (C.P.B i)) : i ≤ j := by
  refine C.P.contact_order (p := C.p) hj hi (hr.mono ?_) (hl.mono ?_)
  · rintro _ ⟨k, ⟨hk,hk'⟩, rfl⟩
    exact ⟨k, ⟨C.mr.trans hk, hk'⟩, rfl⟩
  · rintro _ ⟨k, ⟨hk,hk'⟩, rfl⟩
    have := C.last
    exact ⟨k, ⟨hk, by omega⟩, rfl⟩

lemma ordered : C.i ≤ C.j := C.order C.im C.jm C.toRight C.toLeft

lemma subset_cut : C.base ⊆ C.cut := by
  rintro _ ⟨k, ⟨_,hk⟩, rfl⟩
  exact C.on_cut k (hk.trans_lt C.jm)

/-- A left-target path cannot escape through the margin between the base
and the right target. It would cross the given right landing path. -/
lemma early (k : ℕ) (hk : k ≤ C.r) :
    ¬ Reaches C.P.disk ω (!a) C.cutᶜ C.left (C.P.B k) := by
  intro h
  have hmk : C.m ≤ k := le_of_not_gt fun ht => h.start.2.1 (C.on_cut k ht)
  obtain ⟨x,hx,_,⟨u,⟨hu,hu'⟩,rfl⟩,w,hw⟩ := C.toRight
  obtain ⟨_,⟨t,⟨ht,ht'⟩,rfl⟩,q,hq⟩ := h
  have diff (b) (hb : b ∈ w.support) (hb' : b ∈ q.support) : False := by
    have he := (hw _ hb).2.2.symm.trans (hq _ hb').2.2
    cases a <;> cases he
  have hku : k < u := lt_of_le_of_ne (hk.trans hu) (by
    rintro rfl
    exact diff _ w.end_mem_support q.start_mem_support)
  have hut : u < t := lt_of_le_of_ne (hu'.trans ht) (by
    rintro rfl
    exact diff _ w.end_mem_support q.end_mem_support)
  have meet := Disk.pathsMeet_of_cycle C.P.simple C.P.ccw 0 (C.jm.trans_le hmk)
    hku hut (ht'.trans C.last.le)
  obtain ⟨b,hb,hb'⟩ := meet.walks (.cons hx w) q
    (fun z hz => (List.mem_cons.mp hz).elim (fun he => he.symm ▸ C.P.inside C.j)
      (fun h => (hw z h).1)) (fun z h => (hq z h).1)
  rcases List.mem_cons.mp hb with rfl | hb
  · exact (hq _ hb').2.1 (C.on_cut _ C.jm)
  · exact diff _ hb hb'

/-- The symmetric margin exclusion uses the left landing path. -/
lemma late (k : ℕ) (hk : C.l ≤ k) (hn : k < C.P.n) :
    ¬ Reaches C.P.disk ω a C.cutᶜ C.right (C.P.B k) := by
  intro h
  obtain ⟨x,hx,_,⟨t,⟨ht,ht'⟩,rfl⟩,q,hq⟩ := C.toLeft
  obtain ⟨_,⟨u,⟨hu,hu'⟩,rfl⟩,w,hw⟩ := h
  have diff (b) (hb : b ∈ w.support) (hb' : b ∈ q.support) : False := by
    have he := (hw _ hb).2.2.symm.trans (hq _ hb').2.2
    cases a <;> cases he
  have hut : u < t := lt_of_le_of_ne (hu'.trans ht) (by
    rintro rfl
    exact diff _ w.end_mem_support q.end_mem_support)
  have htk : t < k := lt_of_le_of_ne (ht'.trans hk) (by
    intro he
    subst k
    exact diff _ w.start_mem_support q.end_mem_support)
  have meet := Disk.pathsMeet_of_cycle C.P.simple C.P.ccw 0
    (C.im.trans_le (C.mr.trans hu)) hut htk hn.le
  obtain ⟨b,hb,hb'⟩ := meet.walks (.cons hx q) w.reverse
    (fun z hz => (List.mem_cons.mp hz).elim (fun he => he.symm ▸ C.P.inside C.i)
      (fun h => (hq z h).1))
    (by simp only [Walk.support_reverse, List.mem_reverse]; exact fun z h => (hw z h).1)
  rw [Walk.support_reverse, List.mem_reverse] at hb'
  rcases List.mem_cons.mp hb with rfl | hb
  · exact (hw _ hb').2.1 (C.on_cut _ C.im)
  · exact diff _ hb' hb

/-- The first right contact on the *whole* deleted segment equals the last
left contact. Their common index lies between the original two landings.
The result includes the case of equal initial indices. -/
theorem switch :
    ∃ k, C.i ≤ k ∧ k ≤ C.j ∧
      IsLeast {b | b < C.m ∧ Contact C.P.disk ω a C.cutᶜ C.right (C.P.B b)} k ∧
      IsGreatest {b | b < C.m ∧ Contact C.P.disk ω (!a) C.cutᶜ C.left (C.P.B b)} k := by
  have hn := C.last
  have hi := C.im
  obtain ⟨_,⟨k,⟨_,hk⟩,rfl⟩,hr,hl⟩ :=
    C.P.two_contacts_between (E := C.cut) (ω := ω) (a := a) C.rp C.pl C.last
      (fun b h₁ h₂ => C.free b (C.mr.trans h₁) (h₂.trans_lt C.last))
      (fun h => h.start.2.1 (C.on_cut _ (by omega))) C.early C.late
  have hkm : k < C.m := by omega
  exact ⟨k, C.order C.im hkm hr C.toLeft, C.order hkm C.jm C.toRight hl,
    ⟨⟨hkm, hr⟩, fun _ h => C.order hkm h.1 h.2 hl⟩,
    ⟨⟨hkm, hl⟩, fun _ h => C.order h.1 hkm hr h.2⟩⟩

end Landed

/-- The small upper disk bounded by the two colored paths supplies the
two landing walks automatically, along its own boundary. -/
def Crown.landed (C : Crown T ω a) : Landed T ω a where
  P := C.P
  m := C.m
  r := C.r
  p := C.p
  l := C.l
  mr := C.mr
  rp := C.rp
  pl := C.pl
  last := C.last
  i := 0
  j := C.m-1
  im := C.pos
  jm := by have := C.pos; omega
  toRight := by
    have := C.pos
    have hm := (C.mr.trans (C.rp.trans C.pl)).trans_lt C.last
    have he := C.P.step (i := C.m-1) (by omega)
    rw [Nat.sub_add_cancel C.pos] at he
    exact ⟨_, he, C.extend_right _ ⟨C.m, ⟨le_rfl, C.mr.trans C.rp⟩, rfl⟩
      (C.rightColor _ le_rfl C.mr)⟩
  toLeft := by
    have := C.last
    have he := C.P.step (i := C.P.n-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ C.P.n), C.P.close] at he
    exact ⟨_, he.symm, C.extend_left _ ⟨C.P.n-1, ⟨C.pl.trans (by omega), le_rfl⟩, rfl⟩
      (C.leftColor _ (by omega) (by omega))⟩

/-- Lower subdisk. Start at the black end of the right rail, follow that rail,
the crossing (from right to left), then the left rail as far as its black end
at `h`. The remaining boundary is the bottom white crossing. -/
structure Floor (T : PeriodicTriangulation) (ω : T.V → Bool) (c : Bool) where
  P : Patch T
  h : ℕ
  room : h+1 < P.n
  black : ∀ i, i ≤ h → ω (P.B i) = c
  white : ∀ i, h < i → i < P.n → ω (P.B i) = !c

namespace Floor

variable (F : Floor T ω c)

def bottom := F.P.arc (F.h+1) (F.P.n-1)

/-- The deterministic no-detour property used of a lowest crossing. Only
simple paths in the *closed lower* disk with the two fixed endpoints matter. -/
def Through (v : T.V) : Prop :=
  ∀ w : F.P.disk.graph.Walk (F.P.B 0) (F.P.B F.h), w.IsPath →
    (∀ y ∈ w.support, ω y = c) → v ∈ w.support

/-- Deleting an unavoidable vertex prevents the prefix of the black boundary
from reaching the suffix. A detour would give an avoiding simple crossing by
attaching the two boundary segments and erasing loops. -/
private theorem blocked {i j : ℕ} (hi : i < F.h) (hj : j ≤ i)
    (h : F.Through (F.P.B i)) :
    ¬ Reaches F.P.disk ω c {F.P.B i}ᶜ (F.P.arc (i+1) (F.h+1)) (F.P.B j) := by
  have hn := F.room
  rintro ⟨_, ⟨k, ⟨hk,hk'⟩, rfl⟩, q, hq⟩
  have hji : j < i := lt_of_le_of_ne hj (by
    rintro rfl
    exact (hq _ q.start_mem_support).2.1 rfl)
  have hkh : k ≤ F.h := by
    by_contra! hlt
    have bad := (hq _ q.end_mem_support).2.2.symm.trans (F.white k hlt (by omega))
    cases c <;> cases bad
  obtain ⟨u, hu⟩ := segment F.P.B (Nat.zero_le j) (fun k _ _ => F.P.step (i := k) (by omega))
  obtain ⟨w, hw⟩ := segment F.P.B hkh (fun k _ _ => F.P.step (i := k) (by omega))
  let path := (u.append q).append w
  have good (x) (hx : x ∈ path.support) : ω x = c ∧ x ≠ F.P.B i := by
    simp only [path, Walk.mem_support_append_iff] at hx
    rcases hx with (hx | hx) | hx
    · obtain ⟨l, ⟨_,hl⟩, rfl⟩ := hu _ hx
      refine ⟨F.black _ (by omega), fun he => ?_⟩
      have := F.P.boundary.inj l (by omega) i (by omega) he
      omega
    · exact ⟨(hq _ hx).2.2, (hq _ hx).2.1⟩
    · obtain ⟨l, ⟨hl,hl'⟩, rfl⟩ := hw _ hx
      refine ⟨F.black _ hl', fun he => ?_⟩
      have := F.P.boundary.inj l (by omega) i (by omega) he
      omega
  have sub := path.support_bypass_subset_support
  have hit := h path.bypass path.bypass_isPath (fun x hx => (good _ (sub hx)).1)
  exact (good _ (sub hit)).2 rfl

/-- The lower white arm at *any* interior unavoidable site. -/
theorem contact {i : ℕ} (hi : i < F.h) (h : F.Through (F.P.B i)) :
    Contact F.P.disk ω (!c) {F.P.B i}ᶜ F.bottom (F.P.B i) := by
  have hn := F.room
  have free (j) (hj : i+1 ≤ j) (hj' : j < F.P.n) : F.P.B j ∉ ({F.P.B i} : Set T.V) := by
    intro he
    have := F.P.boundary.inj j hj' i (by omega) he
    omega
  obtain ⟨x,hx,_,hz⟩ := F.P.two_contacts (Nat.succ_pos i) (show i+1 ≤ F.h+1 by omega)
    hn free (F.black _ hi) (F.white _ (by omega) (by omega)) (by
      intro j hj
      refine ⟨F.blocked hi (by omega) h, fun h' => ?_⟩
      have bad := (F.black j (by omega)).symm.trans h'.start.2.2
      cases c <;> cases bad)
  rw [Set.mem_singleton_iff] at hx
  exact hx ▸ hz

end Floor

/-! ## An alternative construction of the crossing

One can construct a suitable crossing before the top landings are given.
In the entire middle disk start with *any* crossing, prolonged along the two
black rails to the neighbors of the white bottom boundary. The white component
of the bottom misses the opposite boundary by planarity. Its black neighbors
already contain an end-to-end crossing. This construction avoids having to
compare the areas below different crossings.
-/

/-- The boundary runs from one rail endpoint at 0 around the top to the other
at `h`, then along the white bottom. -/
structure Middle (T : PeriodicTriangulation) (ω : T.V → Bool) (c : Bool) where
  P : Patch T
  h : ℕ
  room : h+1 < P.n
  white : ∀ i, h < i → i < P.n → ω (P.B i) = !c

namespace Middle

variable (M : Middle T ω c)

def bottom := M.P.arc (M.h+1) (M.P.n-1)
def cluster := {x | Reaches M.P.disk ω (!c) Set.univ M.bottom x}
def fringe := {x | Contact M.P.disk ω (!c) Set.univ M.bottom x}
def crosses := Reaches M.P.disk ω c Set.univ {M.P.B M.h} (M.P.B 0)

lemma bottom_mem {j} (hj : M.h < j) (hn : j < M.P.n) : M.P.B j ∈ M.cluster :=
  Reaches.here (M.P.inside j) trivial (M.white j hj hn) ⟨j, ⟨hj, by omega⟩, rfl⟩

lemma misses (hc : M.crosses) (i) (hi : i ≤ M.h) : M.P.B i ∉ M.cluster := by
  obtain ⟨x, hx, w, hw⟩ := hc
  rw [Set.mem_singleton_iff] at hx
  subst x
  rintro ⟨_, ⟨j, ⟨hj,hj'⟩, rfl⟩, q, hq⟩
  have diff (z) (hz : z ∈ w.support) (hz' : z ∈ q.support) : False := by
    have he := (hw _ hz).2.2.symm.trans (hq _ hz').2.2
    cases c <;> cases he
  have h₁ : 0 < i := lt_of_le_of_ne (Nat.zero_le _) (by
    rintro rfl
    exact diff _ w.start_mem_support q.start_mem_support)
  have h₂ : i < M.h := lt_of_le_of_ne hi (by
    intro he
    subst i
    exact diff _ w.end_mem_support q.start_mem_support)
  have meet := Disk.pathsMeet_of_cycle M.P.simple M.P.ccw 0 h₁ h₂ hj
    (show j ≤ M.P.n by omega)
  obtain ⟨z,hz,hz'⟩ := meet.walks w q (fun z hz => (hw z hz).1) (fun z hz => (hq z hz).1)
  exact diff z hz hz'

open Patch in
/-- The entire black crossing can be taken on the vertex boundary of the
bottom white cluster. The input is just an arbitrary black crossing. -/
theorem frontier (hc : M.crosses) :
    ∃ w : M.P.disk.graph.Walk (M.P.B 0) (M.P.B M.h), w.IsPath ∧
      ∀ x ∈ w.support, x ∈ M.P.disk.vertices ∧ x ∈ M.fringe ∧ ω x = c := by
  let A := Reaches M.P.disk ω c M.fringe {M.P.B M.h}
  let Z := Reaches M.P.disk ω (!c) Set.univ M.bottom
  have disj (x) (ha : A x) (hz : Z x) : False := by
    have h := (Reaches.start ha).2.2.symm.trans (Reaches.start hz).2.2
    cases c <;> cases h
  have hn := M.room
  suffices h : A (M.P.B 0) by
    obtain ⟨x, hx, w, hw⟩ := h
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact ⟨w.bypass, w.bypass_isPath, fun x hx => hw x (w.support_bypass_subset_support hx)⟩
  by_contra h0
  have hA : A (M.P.B M.h) := by
    obtain ⟨x, hx, w, hw⟩ := hc
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact Reaches.here (M.P.inside _) ⟨_, M.P.step (by omega), M.bottom_mem (by omega) hn⟩
      (hw _ w.end_mem_support).2.2 rfl
  have hZ : Z (M.P.B (M.h+1)) := M.bottom_mem (by omega) hn
  have count : ∑ i ∈ Finset.range M.P.n, flow (T := T) A Z (M.P.B i) (M.P.B (i+1)) = 1 := by
    rw [Finset.sum_eq_single_of_mem M.h (Finset.mem_range.mpr (by omega))]
    · have hz : ¬ Z (M.P.B M.h) := disj _ hA
      simp [flow, bit, hA, hZ, hz]
    intro i hi hne
    have hi' := Finset.mem_range.mp hi
    rcases lt_or_gt_of_ne hne with h | h
    · have h₁ : ¬ Z (M.P.B i) := M.misses hc i h.le
      have h₂ : ¬ Z (M.P.B (i+1)) := M.misses hc _ h
      simp [flow, bit, h₁, h₂]
    · have h₁ : ¬ A (M.P.B i) := fun ha => disj _ ha (M.bottom_mem h hi')
      have h₂ : ¬ A (M.P.B (i+1)) := by
        rcases (show i+1 ≤ M.P.n by omega).eq_or_lt with he | hlt
        · rwa [he, M.P.close]
        · exact fun ha => disj _ ha (M.bottom_mem (by omega) hlt)
      simp [flow, bit, h₁, h₂]
  obtain ⟨t, ht, i, j, k, hi, hj, hki, hkj⟩ := M.P.mixed A Z disj (by omega)
  have ei := M.P.face_adj ht (show k ≠ i by rintro rfl; exact hki hi)
  have ej := M.P.face_adj ht (show k ≠ j by rintro rfl; exact hkj hj)
  rcases either_color (T.triVerts t k) ω c with ha | hz
  · exact hki (Reaches.step hi ei (M.P.face_inside ht _) ⟨_, ej, hj⟩ ha)
  · exact hkj (Reaches.step hj ej (M.P.face_inside ht _) trivial hz)

end Middle

/-! ## Splitting and joining walks in the ambient disk -/

/-- Extract a simple arm, retaining the auxiliary support bound. -/
theorem Contact.arm (h : Contact D ω a U S v) (hv : v ∉ U) :
    ∃ l, Arm D ω v a S l ∧ ∀ x ∈ l, x ∈ U := by
  obtain ⟨x, hx, z, hz, w, hw⟩ := h
  have sub := w.support_bypass_subset_support
  refine ⟨w.bypass.support, ⟨w.bypass.support_ne_nil, w.bypass_isPath.support_nodup,
    isVertexWalk_of_walk _, ?_, fun h => hv (hw _ (sub h)).2.1,
    fun _ h => (hw _ (sub h)).1, fun _ h => (hw _ (sub h)).2.2, ?_⟩,
    fun _ h => (hw _ (sub h)).2.1⟩
  · simpa using hx
  · simpa using hz

theorem Contact.enlarge {D' : Region T} {U' S' : Set T.V}
    (h : Contact D ω a U S v) (he : D.graph ≤ D'.graph)
    (hs : ∀ x ∈ D.vertices, x ∈ U → ω x = a → x ∈ D'.vertices ∧ x ∈ U')
    (ht : S ⊆ S') : Contact D' ω a U' S' v := by
  obtain ⟨x, hx, z, hz, w, hw⟩ := h
  refine ⟨x, he hx, z, ht hz, w.mapLe he, ?_⟩
  rw [Walk.support_mapLe_eq_support]
  intro y hy
  obtain ⟨hy₁,hy₂,hy₃⟩ := hw y hy
  obtain ⟨hd,hu⟩ := hs y hy₁ hy₂ hy₃
  exact ⟨hd,hu,hy₃⟩

/-- A way to continue the bottom white crossing to the fifth target.
Only the white vertices of the patch have to stay in `U`. -/
structure Outlet (D : Region T) (ω : T.V → Bool) (a : Bool)
    (P : Patch T) (bottom U S : Set T.V) : Prop where
  edges : P.disk.graph ≤ D.graph
  inside : ∀ x ∈ P.disk.vertices, ω x = a → x ∈ D.vertices ∧ x ∈ U
  exit : ∀ x ∈ bottom, Reaches D ω a U S x

theorem Outlet.join {P : Patch T} {bottom W : Set T.V}
    (o : Outlet D ω a P bottom U S) (h : Contact P.disk ω a W bottom v) :
    Contact D ω a U S v :=
  (h.enlarge o.edges (fun x hx _ => o.inside x hx) (Set.Subset.refl bottom)).extend
    (fun x hx _ => o.exit x hx)

/-- The full horizontal crossing, already prolonged to the two targets. -/
structure Span (D : Region T) (ω : T.V → Bool) (c : Bool) (L R : Set T.V) where
  x : T.V
  y : T.V
  left : x ∈ L
  right : y ∈ R
  path : D.graph.Walk x y
  simple : path.IsPath
  good : ∀ z ∈ path.support, z ∈ D.vertices ∧ ω z = c

variable {L R : Set T.V}

namespace Span

variable (H : Span D ω c L R)

def trace := {z | z ∈ H.path.support}
def inner := {z | z ∈ H.trace ∧ z ≠ H.x ∧ z ≠ H.y}

/-- The supports exclude the cut vertex itself. -/
def before (v) (hv : v ∈ H.trace) := {z | z ≠ v ∧ z ∈ (H.path.takeUntil v hv).support}
def after (v) (hv : v ∈ H.trace) := {z | z ≠ v ∧ z ∈ (H.path.dropUntil v hv).support}

lemma apart (hv : v ∈ H.trace) : Disjoint (H.before v hv) (H.after v hv) := by
  have hv' : v ∈ H.path.support := hv
  have hs : ((H.path.takeUntil v hv').append (H.path.dropUntil v hv')).IsPath := by
    rw [Walk.take_spec]; exact H.simple
  exact Set.disjoint_left.mpr fun _ hx hy =>
    hs.ne_of_mem_support_of_append hy.1 hx.2 hy.2 rfl

lemma before_sub (hv : v ∈ H.trace) : H.before v hv ⊆ H.trace :=
  fun _ h => H.path.support_takeUntil_subset_support hv h.2

lemma after_sub (hv : v ∈ H.trace) : H.after v hv ⊆ H.trace :=
  fun _ h => H.path.support_dropUntil_subset_support hv h.2

private lemma half {z : T.V} (p : D.graph.Walk v z)
    (hne : v ≠ z) (hs : p.IsPath) (hend : z ∈ S)
    (good : ∀ y ∈ p.support, y ∈ D.vertices ∧ ω y = c)
    (sub : ∀ y ∈ p.support, y ≠ v → y ∈ U) : Contact D ω c U S v := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons h q =>
    have hn := (List.nodup_cons.mp hs.support_nodup).1
    refine ⟨_, h, _, hend, q, fun y hy => ?_⟩
    have hy' := List.mem_cons_of_mem v hy
    exact ⟨(good _ hy').1, sub _ hy' (fun he => hn (he ▸ hy)), (good _ hy').2⟩

theorem split (hv : v ∈ H.inner) :
    Contact D ω c (H.after v hv.1) R v ∧ Contact D ω c (H.before v hv.1) L v := by
  have hv' : v ∈ H.path.support := hv.1
  have hs : ((H.path.takeUntil v hv').append (H.path.dropUntil v hv')).IsPath := by
    rw [Walk.take_spec]; exact H.simple
  constructor
  · exact half _ hv.2.2 hs.of_append_right H.right
      (fun _ h => H.good _ (H.path.support_dropUntil_subset_support hv.1 h))
      (fun _ h hne => ⟨hne,h⟩)
  · apply half (H.path.takeUntil v hv.1).reverse hv.2.1 hs.of_append_left.reverse H.left
    · simp only [Walk.support_reverse, List.mem_reverse]
      exact fun _ h => H.good _ (H.path.support_takeUntil_subset_support hv.1 h)
    · simp only [Walk.support_reverse, List.mem_reverse]
      exact fun _ h hne => ⟨hne,h⟩

end Span

/-- A path can be kept inside the part of its support region connected to the
prescribed target. This is useful when the regions for two colors overlap. -/
theorem Contact.tails (h : Contact D ω a U S v) :
    Contact D ω a {z | Reaches D ω a U S z} S v := by
  obtain ⟨x, hx, z, hz, w, hw⟩ := h
  refine ⟨x, hx, z, hz, w, fun y hy => ⟨(hw _ hy).1, ?_, (hw _ hy).2.2⟩⟩
  exact ⟨z, hz, w.dropUntil y hy, fun _ h => hw _ (w.support_dropUntil_subset_support hy h)⟩

/-- A horizontal crossing separates two target sets of the opposite color.
The two support regions need not be geometrically disjoint. -/
theorem Span.separates {W B V : Set T.V} (H : Span D ω c L R)
    (meet : ∀ w ∈ W, ∀ b ∈ B, ω w = !c → ω b = !c → PathsMeet D H.y w H.x b) :
    Disjoint {z | Reaches D ω (!c) U W z} {z | Reaches D ω (!c) V B z} := by
  apply Set.disjoint_left.mpr
  rintro x ⟨w, hw, p, hp⟩ ⟨b, hb, q, hq⟩
  have h := meet w hw b hb (hp _ p.end_mem_support).2.2 (hq _ q.end_mem_support).2.2
  have good (z) (hz : z ∈ (p.reverse.append q).support) : z ∈ D.vertices ∧ ω z = !c := by
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    exact hz.elim (fun h => ⟨(hp _ h).1, (hp _ h).2.2⟩)
      (fun h => ⟨(hq _ h).1, (hq _ h).2.2⟩)
  obtain ⟨z,hz,hz'⟩ := h.walks H.path.reverse (p.reverse.append q)
    (by simp only [Walk.support_reverse, List.mem_reverse]; exact fun z h => (H.good _ h).1)
    (fun _ h => (good _ h).1)
  rw [Walk.support_reverse, List.mem_reverse] at hz
  have bad := (H.good z hz).2.symm.trans (good z hz').2
  cases c <;> cases bad

variable {I : Fin 5 → Set T.V}

/-- Geometry at the time of the top sweep. The full extended crossing contains
the segment between the two contacts in its interior. The upper disk off its
deleted boundary run misses that crossing. One can take the entire upper disk
with two landing walks, or the smaller disk via `Crown.landed`. Targets are
indexed geometrically from the right, moving counterclockwise. -/
structure Stage (D : Region T) (I : Fin 5 → Set T.V) (ω : T.V → Bool) (c a : Bool) where
  H : Span D ω c (I 3) (I 0)
  C : Landed T ω a
  base : C.base ⊆ H.inner
  edges : C.P.disk.graph ≤ D.graph
  inside : ∀ z ∈ C.P.disk.vertices, z ∈ D.vertices
  clean : ∀ z ∈ C.P.disk.vertices, z ∉ C.cut → z ∉ H.trace
  right : C.right ⊆ I 1
  left : C.left ⊆ I 2

/-- In the lower construction the top right arm is white. -/
def colors (c a : Bool) : Fin 5 → Bool := ![c, a, !a, c, !c]

namespace Stage

variable (G : Stage D I ω c a)

def top := {z | z ∈ G.C.P.disk.vertices ∧ z ∉ G.C.cut}
def topRight := {z | Reaches D ω a G.top (I 1) z}
def topLeft := {z | Reaches D ω (!a) G.top (I 2) z}
def down (D : Region T) (I : Fin 5 → Set T.V) (ω : T.V → Bool) (c : Bool) (U : Set T.V) :=
  {z | Reaches D ω (!c) U (I 4) z}

/-- The bottom extension may run outside the lower disk. It suffices to separate
its white component from the two top components. -/
def Separated (U : Set T.V) : Prop :=
  Disjoint G.topRight (down D I ω c U) ∧ Disjoint G.topLeft (down D I ω c U)

theorem separated_of_disjoint (h : Disjoint G.top U) : G.Separated U := by
  constructor <;> apply Set.disjoint_left.mpr <;> intro z hz hz' <;>
    exact Set.disjoint_left.mp h (Reaches.start hz).2.1 (Reaches.start hz').2.1

/-- For the upper bound the same crossing condition used by the packing theorem
also separates the bottom and top white paths. -/
theorem separated_of_crossing (G : Stage D I ω c c) (h : Crossing D I) :
    G.Separated U := by
  constructor
  · apply Set.disjoint_left.mpr
    intro z hz hz'
    have bad := (Reaches.start hz).2.2.symm.trans (Reaches.start hz').2.2
    cases c <;> cases bad
  · apply G.H.separates
    intro w hw b hb hw' hb'
    have ne {x y} (h₁ : x ∈ G.H.path.support) (h₂ : ω y = !c) : x ≠ y := by
      rintro rfl
      have bad := (G.H.good _ h₁).2.symm.trans h₂
      cases c <;> cases bad
    exact h (.inl G.H.right) hw G.H.left hb
      (ne G.H.path.end_mem_support hw') (ne G.H.path.end_mem_support hb')
      (ne G.H.path.start_mem_support hw') (ne G.H.path.start_mem_support hb')

/-- Five explicit support sets at a candidate site. -/
def zones (U : Set T.V) (v : T.V) (hv : v ∈ G.C.base) : Fin 5 → Set T.V :=
  ![G.H.after v (G.base hv).1, G.topRight, G.topLeft, G.H.before v (G.base hv).1,
    down D I ω c U]

private theorem top_clean : Disjoint G.H.trace G.top :=
  Set.disjoint_left.mpr fun {z} hz hz' => G.clean z hz'.1 hz'.2 hz

private theorem down_clean : Disjoint G.H.trace (down D I ω c U) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have bad := (G.H.good z hz).2.symm.trans (Reaches.start hz').2.2
  cases c <;> cases bad

theorem zones_pairwise (sep : G.Separated U) (hv : v ∈ G.C.base) :
    Pairwise fun i j => Disjoint (G.zones U v hv i) (G.zones U v hv j) := by
  have after := G.H.after_sub (G.base hv).1
  have before := G.H.before_sub (G.base hv).1
  have right : G.topRight ⊆ G.top := fun _ h => (Reaches.start h).2.1
  have left : G.topLeft ⊆ G.top := fun _ h => (Reaches.start h).2.1
  have lr : Disjoint G.topRight G.topLeft := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have bad := (Reaches.start hz).2.2.symm.trans (Reaches.start hz').2.2
    cases a <;> cases bad
  have h₀₁ := G.top_clean.mono after right
  have h₀₂ := G.top_clean.mono after left
  have h₀₃ := (G.H.apart (G.base hv).1).symm
  have h₀₄ := (G.down_clean (U := U)).mono_left after
  have h₁₃ := (G.top_clean.mono before right).symm
  have h₂₃ := (G.top_clean.mono before left).symm
  have h₃₄ := (G.down_clean (U := U)).mono_left before
  have h₁₄ := sep.1
  have h₂₄ := sep.2
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | assumption
    | apply Disjoint.symm; assumption

lemma avoids (hv : v ∈ G.C.base) (i : Fin 5) : v ∉ G.zones U v hv i := by
  have ht : v ∈ G.H.trace := (G.base hv).1
  have nt : v ∉ G.top := fun h => h.2 (G.C.subset_cut hv)
  fin_cases i
  · exact fun h => h.1 rfl
  · exact fun h => nt (Reaches.start h).2.1
  · exact fun h => nt (Reaches.start h).2.1
  · exact fun h => h.1 rfl
  · exact fun h => Set.disjoint_left.mp G.down_clean ht h

/-- From a bottom connection at each candidate site, find a single site with
all five prescribed contacts. No position or disjointness hypothesis is used
to produce the contacts. -/
theorem contacts (bottom : ∀ z ∈ G.C.base, Contact D ω (!c) U (I 4) z) :
    ∃ v, ∃ hv : v ∈ G.C.base,
      ∀ i, Contact D ω (colors c a i) (G.zones U v hv i) (I i) v := by
  obtain ⟨j, hj, hj', hmin, hmax⟩ := G.C.switch
  have hv : G.C.P.B j ∈ G.C.base := ⟨j, ⟨hj,hj'⟩, rfl⟩
  obtain ⟨r,l⟩ := G.H.split (G.base hv)
  have ur := hmin.1.2.enlarge (U' := G.top) G.edges
    (fun x hx h _ => ⟨G.inside x hx, hx, h⟩) G.right
  have ul := hmax.1.2.enlarge (U' := G.top) G.edges
    (fun x hx h _ => ⟨G.inside x hx, hx, h⟩) G.left
  refine ⟨_, hv, fun i => ?_⟩
  fin_cases i
  · exact r
  · exact ur.tails
  · exact ul.tails
  · exact l
  · exact (bottom _ hv).tails

/-- Simple arms in geometric order, for either convention on the two top colors. -/
theorem five (sep : G.Separated U)
    (bottom : ∀ z ∈ G.C.base, Contact D ω (!c) U (I 4) z) :
    ∃ v, ∃ hv : v ∈ G.C.base, ∃ r : Fin 5 → List T.V,
      (∀ i, Arm D ω v (colors c a i) (I i) (r i) ∧
        ∀ z ∈ r i, z ∈ G.zones U v hv i) ∧
      ∀ i j, i ≠ j → ∀ z ∈ r i, z ∉ r j := by
  obtain ⟨v,hv,h⟩ := G.contacts bottom
  choose r hr using fun i => (h i).arm (G.avoids hv i)
  refine ⟨v,hv,r,hr,fun i j hij z hz hz' => ?_⟩
  exact Set.disjoint_left.mp (G.zones_pairwise sep hv hij) ((hr i).2 z hz) ((hr j).2 z hz')

/-- Switching event, including the dual choice of the central color. -/
theorem switch (G : Stage D I ω c c) (meet : Crossing D I)
    (bottom : ∀ z ∈ G.C.base, Contact D ω (!c) U (I 4) z) :
    ∃ v ∈ G.C.base, ω ∈ switchEvent D I c v := by
  obtain ⟨v, hv, r, hr, hdis⟩ := G.five (G.separated_of_crossing meet) bottom
  obtain ⟨hd,hc⟩ := G.H.good _ (G.base hv).1
  have hw : word c = colors c c := by cases c <;> rfl
  refine ⟨v, hv, r, hd, hc, fun i => ?_, hdis⟩
  rw [hw]
  exact (hr i).1

end Stage

/-- Only the lower-disk locations and the unavoidability test for the base
vertices are needed. The paths from them to the white bottom are derived. -/
def Floor.Under (F : Floor T ω c) (X : Set T.V) : Prop :=
  ∀ v ∈ X, ∃ i < F.h, F.P.B i = v ∧ F.Through v

theorem Floor.Under.descend {F : Floor T ω c} {X : Set T.V}
    (under : F.Under X) (o : Outlet D ω (!c) F.P F.bottom U S) :
    ∀ v ∈ X, Contact D ω (!c) U S v := by
  intro v hv
  obtain ⟨i, hi, rfl, h⟩ := under v hv
  exact o.join (F.contact hi h)

theorem Middle.descend (M : Middle T ω c) {X : Set T.V}
    (under : X ⊆ M.fringe) (o : Outlet D ω (!c) M.P M.bottom U S) :
    ∀ v ∈ X, Contact D ω (!c) U S v :=
  fun _ hv => o.join (under hv)

namespace Stage

/-- Upper construction on a lowest crossing with prescribed landings.
The location bound is only required on the given base segment. -/
theorem switchIn_of_floor (G : Stage D I ω c c) (meet : Crossing D I)
    (F : Floor T ω c) (low : F.Under G.C.base)
    (o : Outlet D ω (!c) F.P F.bottom U (I 4))
    {X : Set ℂ} (loc : ∀ v ∈ G.C.base, T.pos v ∈ X) :
    ω ∈ switchIn D I c X := by
  obtain ⟨v, hv, h⟩ := G.switch meet (low.descend o)
  exact ⟨v, loc _ hv, h⟩

/-- Version for a base segment of the frontier from `Middle.frontier`. -/
theorem switchIn_of_frontier (G : Stage D I ω c c) (meet : Crossing D I)
    (M : Middle T ω c) (low : G.C.base ⊆ M.fringe)
    (o : Outlet D ω (!c) M.P M.bottom U (I 4))
    {X : Set ℂ} (loc : ∀ v ∈ G.C.base, T.pos v ∈ X) :
    ω ∈ switchIn D I c X := by
  obtain ⟨v, hv, h⟩ := G.switch meet (M.descend low o)
  exact ⟨v, loc _ hv, h⟩

/-! ### Lower mass witness

The lower landings have black on the left and white on the right. In our
geometric indexing this is a shift by three of the word. A further
rotation is permitted to place the angular cut. The shell hypothesis below
is separate from the path argument, as in `FiveArmCover.globalWitness`.
-/

open FiveArmCover

variable (G : Stage D I ω true false) {R : ℝ}

/-- A sufficient geometric input on the explicit sets, with a freely chosen
center and cyclic starting index. It involves no choice of new paths. -/
def Shell (U : Set T.V) (R : ℝ) : Prop :=
  ∀ v (hv : v ∈ G.C.base), T.pos v ∈ openDisk 0 (3 * R / 4) ∧
    ∃ (x : ℂ) (s : ℝ) (k : Fin 5), ‖x - T.pos v‖ + R / 80 ≤ s ∧
      (∀ i, ∀ z ∈ I i, R / 8 + s ≤ ‖T.pos z - x‖) ∧
      Landings T (fun i => G.zones U v hv (i+k)) x (R / 8) s

theorem global (sep : G.Separated U) (shell : G.Shell U R)
    (bottom : ∀ z ∈ G.C.base, Contact D ω false U (I 4) z) :
    ω ∈ globalWitness T R := by
  obtain ⟨v,hv,h⟩ := G.contacts bottom
  obtain ⟨hloc,x,s,k,hs,hfar,hland⟩ := shell v hv
  refine ⟨v, hloc, x, s, fun i => G.zones U v hv (i+k), k+3, hs, ⟨?_, ?_⟩, hland⟩
  · intro i j hij
    exact G.zones_pairwise sep hv (fun he => hij (add_right_cancel he))
  intro i
  obtain ⟨u,hu,z,hz,w,hw⟩ := h (i+k)
  refine ⟨u, z, D.primal hu, hfar _ _ hz, w.mapLe D.primal, ?_⟩
  rw [Walk.support_mapLe_eq_support]
  intro y hy
  have hwrd (j : Fin 5) : colors true false j = word5Poly (j+3) := by fin_cases j <;> rfl
  exact ⟨(hw y hy).2.1, (hw y hy).2.2.trans ((hwrd _).trans
    (congrArg word5Poly (add_assoc i k 3)))⟩

theorem global_of_floor (F : Floor T ω true) (low : F.Under G.C.base)
    (o : Outlet D ω false F.P F.bottom U (I 4)) (sep : Disjoint G.top U)
    (shell : G.Shell U R) : ω ∈ globalWitness T R :=
  G.global (G.separated_of_disjoint sep) shell (low.descend o)

theorem global_of_frontier (M : Middle T ω true) (low : G.C.base ⊆ M.fringe)
    (o : Outlet D ω false M.P M.bottom U (I 4)) (sep : Disjoint G.top U)
    (shell : G.Shell U R) : ω ∈ globalWitness T R :=
  G.global (G.separated_of_disjoint sep) shell (M.descend low o)

end Stage

/-! ## Supplying the boundary data -/

namespace Patch

variable (P : Patch T)

/-- The actual simple path tracing a closed interval of the boundary. -/
theorem path {i j : ℕ} (h : i ≤ j) (hj : j < P.n) :
    ∃ w : P.disk.graph.Walk (P.B i) (P.B j), w.IsPath ∧
      ∀ x, x ∈ w.support ↔ x ∈ P.arc i j := by
  induction j, h using Nat.le_induction with
  | base =>
    refine ⟨.nil, by simp, ?_⟩
    simp [arc]
  | succ j h ih =>
    obtain ⟨w, hw, hs⟩ := ih (by omega)
    have fresh : P.B (j+1) ∉ w.support := by
      intro hx
      obtain ⟨k,⟨_,hk⟩,he⟩ := (hs _).mp hx
      have := P.boundary.inj k (by omega) (j+1) hj he
      omega
    have step := P.step (i := j) (by omega)
    refine ⟨w.concat step, hw.concat fresh step, fun x => ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton, hs]
    constructor
    · rintro (⟨k,⟨hk,hk'⟩,rfl⟩ | rfl)
      · exact ⟨k,⟨hk,by omega⟩,rfl⟩
      · exact ⟨j+1,⟨by omega,le_rfl⟩,rfl⟩
    · rintro ⟨k,⟨hk,hk'⟩,rfl⟩
      rcases hk'.eq_or_lt with he | he
      · exact Or.inr (congrArg P.B he)
      · exact Or.inl ⟨k,⟨hk,by omega⟩,rfl⟩

/-- Two specified vertices of one boundary interval can be joined within it. -/
theorem along {l u : ℕ} (hu : u < P.n) (hx : x ∈ P.arc l u) (hy : y ∈ P.arc l u) :
    ∃ w : P.disk.graph.Walk x y, ∀ z ∈ w.support, z ∈ P.arc l u := by
  obtain ⟨i, ⟨hi,hi'⟩, rfl⟩ := hx
  obtain ⟨j, ⟨hj,hj'⟩, rfl⟩ := hy
  rcases le_total i j with h | h
  · obtain ⟨w,_,hs⟩ := P.path h (hj'.trans_lt hu)
    refine ⟨w, fun z hz => ?_⟩
    obtain ⟨k,⟨hk,hk'⟩,rfl⟩ := (hs _).mp hz
    exact ⟨k, ⟨hi.trans hk,hk'.trans hj'⟩, rfl⟩
  · obtain ⟨w,_,hs⟩ := P.path h (hi'.trans_lt hu)
    refine ⟨w.reverse, fun z hz => ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hz
    obtain ⟨k,⟨hk,hk'⟩,rfl⟩ := (hs _).mp hz
    exact ⟨k, ⟨hj.trans hk,hk'.trans hi'⟩, rfl⟩

end Patch

/-- A single white extension from any vertex of the white bottom suffices.
There is no requirement that its early portion avoid the bottom. -/
theorem Outlet.of_anchor {P : Patch T} {l u : ℕ} (hu : u < P.n)
    (he : P.disk.graph ≤ D.graph)
    (hs : ∀ x ∈ P.disk.vertices, ω x = a → x ∈ D.vertices ∧ x ∈ U)
    (hcol : ∀ k, l ≤ k → k ≤ u → ω (P.B k) = a)
    (exit : ∃ y ∈ P.arc l u, Reaches D ω a U S y) :
    Outlet D ω a P (P.arc l u) U S := by
  refine ⟨he,hs,fun x hx => ?_⟩
  obtain ⟨y,hy,z,hz,w,hw⟩ := exit
  obtain ⟨q,hq⟩ := P.along hu hx hy
  refine ⟨z,hz,(q.mapLe he).append w, fun t ht => ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_mapLe_eq_support] at ht
  rcases ht with ht | ht
  · obtain ⟨k,⟨hk,hk'⟩,rfl⟩ := hq _ ht
    have hc := hcol k hk hk'
    obtain ⟨h₁,h₂⟩ := hs _ (P.inside _) hc
    exact ⟨h₁,h₂,hc⟩
  · exact hw _ ht

theorem Floor.outlet (F : Floor T ω c) (he : F.P.disk.graph ≤ D.graph)
    (hs : ∀ x ∈ F.P.disk.vertices, ω x = !c → x ∈ D.vertices ∧ x ∈ U)
    (exit : ∃ y ∈ F.bottom, Reaches D ω (!c) U S y) :
    Outlet D ω (!c) F.P F.bottom U S := by
  have := F.room
  exact Outlet.of_anchor (by omega) he hs (fun k h h' => F.white k h (by omega)) exit

theorem Middle.outlet (M : Middle T ω c) (he : M.P.disk.graph ≤ D.graph)
    (hs : ∀ x ∈ M.P.disk.vertices, ω x = !c → x ∈ D.vertices ∧ x ∈ U)
    (exit : ∃ y ∈ M.bottom, Reaches D ω (!c) U S y) :
    Outlet D ω (!c) M.P M.bottom U S := by
  have := M.room
  exact Outlet.of_anchor (by omega) he hs (fun k h h' => M.white k h (by omega)) exit

/-- Data for taking the *whole* upper disk. The horizontal crossing is its
deleted boundary run, with endpoints already on the target arcs. -/
structure Full (D : Region T) (I : Fin 5 → Set T.V) (c : Bool) (C : Landed T ω a) : Prop where
  start : C.P.B 0 ∈ I 3
  finish : C.P.B (C.m-1) ∈ I 0
  left : 0 < C.i
  right : C.j < C.m-1
  color : ∀ z ∈ C.cut, ω z = c
  edges : C.P.disk.graph ≤ D.graph
  inside : ∀ z ∈ C.P.disk.vertices, z ∈ D.vertices
  toRight : C.right ⊆ I 1
  toLeft : C.left ⊆ I 2

namespace Full

variable {C : Landed T ω a} (f : Full D I c C)

theorem path (C : Landed T ω a) :
    ∃ w : C.P.disk.graph.Walk (C.P.B 0) (C.P.B (C.m-1)), w.IsPath ∧
      ∀ x, x ∈ w.support ↔ x ∈ C.cut := by
  have := (C.mr.trans (C.rp.trans C.pl)).trans_lt C.last
  exact C.P.path (Nat.zero_le _) (by omega)

noncomputable def span : Span D ω c (I 3) (I 0) where
  x := C.P.B 0
  y := C.P.B (C.m-1)
  left := f.start
  right := f.finish
  path := (path C).choose.mapLe f.edges
  simple := (path C).choose_spec.1.mapLe _
  good := by
    rw [Walk.support_mapLe_eq_support]
    intro z hz
    have hc := ((path C).choose_spec.2 z).mp hz
    refine ⟨f.inside z ?_, f.color z hc⟩
    obtain ⟨k,_,rfl⟩ := hc
    exact C.P.inside k

lemma trace : f.span.trace = C.cut := by
  ext x
  change x ∈ ((path C).choose.mapLe f.edges).support ↔ _
  rw [Walk.support_mapLe_eq_support]
  exact (path C).choose_spec.2 x

/-- All the horizontal geometry in the stage follows just from boundary indices. -/
noncomputable def stage : Stage D I ω c a where
  H := f.span
  C := C
  base := by
    intro z hz
    refine ⟨f.trace.symm ▸ C.subset_cut hz, ?_⟩
    obtain ⟨k,⟨hk,hk'⟩,rfl⟩ := hz
    have := (C.mr.trans (C.rp.trans C.pl)).trans_lt C.last
    have := f.left
    have := f.right
    constructor
    · intro he
      have := C.P.boundary.inj k (by omega) 0 (by omega) he
      omega
    · intro he
      have := C.P.boundary.inj k (by omega) (C.m-1) (by omega) he
      omega
  edges := f.edges
  inside := f.inside
  clean := by rw [f.trace]; exact fun _ _ h => h
  right := f.toRight
  left := f.toLeft

end Full

/-! ## Trimming the incoming walks -/

/-- Split off the first edge entering `B`. The prefix is entirely outside,
even when the original walk returns to the same vertex later. -/
theorem first_entry {V : Type*} {G : SimpleGraph V} {x y : V} {B : Set V}
    (w : G.Walk x y) (hx : x ∉ B) (hit : ∃ z ∈ w.support, z ∈ B) :
    ∃ b ∈ B, ∃ u, ∃ q : G.Walk x u, ∃ e : G.Adj u b, ∃ r : G.Walk b y,
      w = q.append (.cons e r) ∧ ∀ z ∈ q.support, z ∉ B := by
  induction w with
  | nil =>
    obtain ⟨z,hz,hz'⟩ := hit
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact (hx (hz ▸ hz')).elim
  | @cons x u y h w ih =>
    by_cases hu : u ∈ B
    · exact ⟨u,hu,x,.nil,h,w,rfl,by simpa⟩
    obtain ⟨b,hb,v,q,e,r,he,hn⟩ := ih hu (by
      obtain ⟨z,hz,hz'⟩ := hit
      exact ⟨z,(List.mem_cons.mp hz).resolve_left (by rintro rfl; exact hx hz'), hz'⟩)
    refine ⟨b,hb,v,.cons h q,e,r,?_,fun z hz => ?_⟩
    · rw [he]; rfl
    · exact (List.mem_cons.mp hz).elim (fun h' => h'.symm ▸ hx) (hn z)

/-- A walk arriving from the target may touch the deleted segment many times.
No color condition is imposed on the deleted vertices themselves. -/
theorem first_contact {B : Set T.V} (w : D.graph.Walk x y)
    (hx : x ∈ S) (ho : x ∉ B) (hit : ∃ z ∈ w.support, z ∈ B)
    (good : ∀ z ∈ w.support, z ∉ B → z ∈ D.vertices ∧ ω z = a) :
    ∃ b ∈ B, b ∈ w.support ∧ Contact D ω a Bᶜ S b := by
  obtain ⟨b,hb,u,q,e,r,he,hn⟩ := first_entry w ho hit
  subst w
  refine ⟨b,hb,?_,u,e.symm,x,hx,q.reverse,fun z hz => ?_⟩
  · rw [Walk.mem_support_append_iff]
    exact .inr (List.mem_cons_of_mem _ r.start_mem_support)
  · rw [Walk.support_reverse, List.mem_reverse] at hz
    obtain ⟨hd,hc⟩ := good z (by rw [Walk.mem_support_append_iff]; exact .inl hz) (hn z hz)
    exact ⟨hd,hn z hz,hc⟩

namespace Patch

variable (P : Patch T)

/-- Incoming walk from a specified target. The interval `[lo, hi]` bounds
where this walk can meet the horizontal crossing, for instance by a strip
constraint. The walk need only *hit* the crossing. -/
def Incoming (ω : T.V → Bool) (a : Bool) (m lo hi : ℕ) (S : Set T.V) : Prop :=
  ∃ x ∈ S, ∃ y, ∃ w : P.disk.graph.Walk x y,
    (∃ z ∈ w.support, z ∈ P.arc 0 (m-1)) ∧
    (∀ z ∈ w.support, z ∉ P.arc 0 (m-1) → z ∈ P.disk.vertices ∧ ω z = a) ∧
    ∀ k < m, P.B k ∈ w.support → lo ≤ k ∧ k ≤ hi

variable {P} {m lo hi : ℕ}

theorem Incoming.trim (h : P.Incoming ω a m lo hi S) (hm : 0 < m)
    (outside : ∀ x ∈ S, x ∉ P.arc 0 (m-1)) :
    ∃ k, k < m ∧ lo ≤ k ∧ k ≤ hi ∧
      Contact P.disk ω a (P.arc 0 (m-1))ᶜ S (P.B k) := by
  obtain ⟨x,hx,y,w,hit,good,whereHit⟩ := h
  obtain ⟨_,⟨k,⟨_,hk⟩,rfl⟩,hw,hc⟩ := first_contact w hx (outside _ hx) hit good
  have hkm : k < m := by omega
  exact ⟨k,hkm,(whereHit k hkm hw).1,(whereHit k hkm hw).2,hc⟩

/-- Produce the ordered landings and their location interval directly from
two incoming walks. -/
theorem landings (P : Patch T) {r p l : ℕ}
    (hm : 0 < m) (mr : m ≤ r) (rp : r ≤ p) (pl : p ≤ l) (hl : l < P.n)
    (right : P.Incoming ω a m lo hi (P.arc r p))
    (left : P.Incoming ω (!a) m lo hi (P.arc p l)) :
    ∃ C : Landed T ω a, C.P = P ∧ C.m = m ∧ C.r = r ∧ C.p = p ∧ C.l = l ∧
      lo ≤ C.i ∧ C.j ≤ hi := by
  have outside (s t) (hs : m ≤ s) (ht : t < P.n) (x) (hx : x ∈ P.arc s t) :
      x ∉ P.arc 0 (m-1) := by
    obtain ⟨u,⟨hu,hu'⟩,rfl⟩ := hx
    rintro ⟨k,⟨_,hk⟩,he⟩
    have := P.boundary.inj k (by omega) u (by omega) he
    omega
  obtain ⟨j,hj,_,hj',hr⟩ := right.trim hm (outside _ _ mr (pl.trans_lt hl))
  obtain ⟨i,hi,hi',_,hw⟩ := left.trim hm (outside _ _ (mr.trans rp) hl)
  exact ⟨⟨P,m,r,p,l,mr,rp,pl,hl,i,j,hi,hj,hr,hw⟩,rfl,rfl,rfl,rfl,rfl,hi',hj'⟩

end Patch

/-- Build a stage from the whole upper disk and two incoming walks, without
assuming an ordering, a switch index, or a decomposition of the crossing. -/
theorem stage_of_walks (P : Patch T) {m r p l lo hi : ℕ}
    (hlo : 0 < lo) (hhi : hi < m-1)
    (mr : m ≤ r) (rp : r ≤ p) (pl : p ≤ l) (hl : l < P.n)
    (he : P.disk.graph ≤ D.graph) (hv : ∀ z ∈ P.disk.vertices, z ∈ D.vertices)
    (hc : ∀ z ∈ P.arc 0 (m-1), ω z = c)
    (h₀ : P.B (m-1) ∈ I 0) (h₁ : P.arc r p ⊆ I 1)
    (h₂ : P.arc p l ⊆ I 2) (h₃ : P.B 0 ∈ I 3)
    (right : P.Incoming ω a m lo hi (P.arc r p))
    (left : P.Incoming ω (!a) m lo hi (P.arc p l)) :
    ∃ G : Stage D I ω c a, G.C.base ⊆ P.arc lo hi ∧
      G.top = {z | z ∈ P.disk.vertices ∧ z ∉ P.arc 0 (m-1)} ∧ G.H.trace = P.arc 0 (m-1) := by
  obtain ⟨C,rfl,rfl,rfl,rfl,rfl,hlo',hhi'⟩ :=
    P.landings (by omega) mr rp pl hl right left
  have f : Full D I c C := ⟨h₃,h₀,hlo.trans_le hlo',hhi'.trans_lt hhi,hc,he,hv,h₁,h₂⟩
  refine ⟨f.stage, ?_, rfl, f.trace⟩
  rintro _ ⟨k,⟨hk,hk'⟩,rfl⟩
  exact ⟨k,⟨hlo'.trans hk,hk'.trans hhi'⟩,rfl⟩

/-- Upper-bound construction with only discrete data. The first two targets
in the upper disk meet at index `p`. Two incoming walks can land anywhere
in the specified interior interval. The lower input is a no-detour test on
that interval and *one* path from the white bottom to target 5. -/
theorem switchIn_of_walks (P : Patch T) {m r p l lo hi : ℕ}
    (hlo : 0 < lo) (hhi : hi < m-1)
    (mr : m ≤ r) (rp : r ≤ p) (pl : p ≤ l) (hl : l < P.n)
    (he : P.disk.graph ≤ D.graph) (hv : ∀ z ∈ P.disk.vertices, z ∈ D.vertices)
    (hc : ∀ z ∈ P.arc 0 (m-1), ω z = c)
    (h₀ : P.B (m-1) ∈ I 0) (h₁ : P.arc r p ⊆ I 1)
    (h₂ : P.arc p l ⊆ I 2) (h₃ : P.B 0 ∈ I 3)
    (right : P.Incoming ω c m lo hi (P.arc r p))
    (left : P.Incoming ω (!c) m lo hi (P.arc p l))
    (meet : Crossing D I) (F : Floor T ω c) (low : F.Under (P.arc lo hi))
    (fe : F.P.disk.graph ≤ D.graph) (fv : ∀ z ∈ F.P.disk.vertices, z ∈ D.vertices)
    (exit : ∃ y ∈ F.bottom, Reaches D ω (!c) Set.univ (I 4) y)
    {X : Set ℂ} (loc : ∀ z ∈ P.arc lo hi, T.pos z ∈ X) :
    ω ∈ switchIn D I c X := by
  obtain ⟨G,hG,_,_⟩ := stage_of_walks P hlo hhi mr rp pl hl he hv hc h₀ h₁ h₂ h₃ right left
  exact G.switchIn_of_floor meet F (fun z hz => low z (hG hz))
    (F.outlet fe (fun z hz _ => ⟨fv z hz,trivial⟩) exit) (fun z hz => loc z (hG hz))

/-! ## Using just the selected paths for the lower bound -/

/-- In the lower construction, rotate the geometric indexing by two. This
puts the two adjacent black arms first and gives the `Witness` itself,
without a shell or a distance assumption. -/
theorem Stage.rotated_switch (G : Stage D I ω c (!c)) (sep : G.Separated U)
    (bottom : ∀ z ∈ G.C.base, Contact D ω (!c) U (I 4) z) :
    ∃ v ∈ G.C.base, ω ∈ switchEvent D (fun i => I (i+2)) c v := by
  obtain ⟨v, hv, r, hr, hdis⟩ := G.five sep bottom
  obtain ⟨hd,hc⟩ := G.H.good _ (G.base hv).1
  have hw (i : Fin 5) : word c i = colors c (!c) (i+2) := by
    cases c <;> fin_cases i <;> rfl
  refine ⟨v, hv, fun i => r (i+2), hd, hc, fun i => ?_,
    fun i j hij => hdis _ _ (fun he => hij (add_right_cancel he))⟩
  rw [hw]
  exact (hr _).1

/-- Lower version, before checking the Euclidean shell. The white landing
on the right can have a singleton target (`r = p`) and the black target on
the left can occupy the entire top arc. -/
theorem lower_switch_of_walks (P : Patch T) {m r p l lo hi : ℕ}
    (hlo : 0 < lo) (hhi : hi < m-1)
    (mr : m ≤ r) (rp : r ≤ p) (pl : p ≤ l) (hl : l < P.n)
    (he : P.disk.graph ≤ D.graph) (hv : ∀ z ∈ P.disk.vertices, z ∈ D.vertices)
    (hc : ∀ z ∈ P.arc 0 (m-1), ω z = true)
    (h₀ : P.B (m-1) ∈ I 0) (h₁ : P.arc r p ⊆ I 1)
    (h₂ : P.arc p l ⊆ I 2) (h₃ : P.B 0 ∈ I 3)
    (right : P.Incoming ω false m lo hi (P.arc r p))
    (left : P.Incoming ω true m lo hi (P.arc p l))
    (F : Floor T ω true) (low : F.Under (P.arc lo hi))
    (fe : F.P.disk.graph ≤ D.graph)
    (fv : ∀ z ∈ F.P.disk.vertices, ω z = false → z ∈ D.vertices ∧ z ∈ U)
    (exit : ∃ y ∈ F.bottom, Reaches D ω false U (I 4) y)
    (sep : Disjoint {z | z ∈ P.disk.vertices ∧ z ∉ P.arc 0 (m-1)} U) :
    ∃ v ∈ P.arc lo hi, ω ∈ switchEvent D (fun i => I (i+2)) true v := by
  obtain ⟨G,hG,ht,_⟩ := stage_of_walks P hlo hhi mr rp pl hl he hv hc h₀ h₁ h₂ h₃ right left
  have ds : Disjoint G.top U := ht.symm ▸ sep
  obtain ⟨v,hv',hs⟩ := G.rotated_switch (G.separated_of_disjoint ds)
    (fun z hz => low.descend (F.outlet fe fv exit) z (hG hz))
  exact ⟨v,hG hv',hs⟩

open FiveArmCover

/-- A sufficient shell test on just the five selected lists. It can be used
after `lower_switch_of_walks`. A simultaneous cyclic rotation accounts for the angular cut. -/
theorem global_of_witness {r : Fin 5 → List T.V} (h : Witness D I true ω v r)
    {R s : ℝ} {x : ℂ} {k : Fin 5} (loc : T.pos v ∈ openDisk 0 (3 * R / 4))
    (hs : ‖x - T.pos v‖ + R / 80 ≤ s)
    (far : ∀ i, R / 8 + s ≤ ‖T.pos ((r i).getLast (h.arm i).ne) - x‖)
    (shell : Landings T (fun i => {z | z ∈ r (i+k)}) x (R / 8) s) :
    ω ∈ globalWitness T R := by
  refine ⟨v,loc,x,s,fun i => {z | z ∈ r (i+k)},k,hs,⟨?_,?_⟩,shell⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun {z} hz => h.disj _ _
      (fun he => hij (add_right_cancel he)) z hz
  intro i
  have a := h.arm (i+k)
  obtain ⟨w,hw⟩ := walk_of_isVertexWalk _ a.ne a.primal
  refine ⟨_,_,D.primal a.adj,far _,w,?_⟩
  rw [hw]
  exact fun z hz => ⟨hz,a.color _ hz⟩

/-- Prolong an arbitrary crossing between the two black rails to their ends
next to the white bottom. The rails are boundary intervals. -/
theorem Middle.crosses_of_rails (M : Middle T ω c) {r l : ℕ} (hr : r ≤ M.h)
    (right : ∀ k ≤ r, ω (M.P.B k) = c)
    (left : ∀ k, l ≤ k → k ≤ M.h → ω (M.P.B k) = c)
    (crossing : ∃ x ∈ M.P.arc 0 r, Reaches M.P.disk ω c Set.univ (M.P.arc l M.h) x) :
    M.crosses := by
  have hn := M.room
  obtain ⟨x,hx,y,hy,w,hw⟩ := crossing
  have ⟨k,⟨hk,hk'⟩,_⟩ := hy
  obtain ⟨u,hu⟩ := M.P.along (show r < M.P.n by omega)
    ⟨0,⟨le_rfl,Nat.zero_le _⟩,rfl⟩ hx
  obtain ⟨v,hv⟩ := M.P.along (show M.h < M.P.n by omega) hy
    ⟨M.h,⟨hk.trans hk',le_rfl⟩,rfl⟩
  refine ⟨_,rfl,(u.append w).append v,fun z hz => ?_⟩
  simp only [Walk.mem_support_append_iff] at hz
  rcases hz with (hz | hz) | hz
  · obtain ⟨i,⟨_,hi⟩,rfl⟩ := hu z hz
    exact ⟨M.P.inside _,trivial,right i hi⟩
  · exact hw z hz
  · obtain ⟨i,⟨hi,hi'⟩,rfl⟩ := hv z hz
    exact ⟨M.P.inside _,trivial,left i hi hi'⟩

/-- Choose the horizontal path *before* any upper landings. Every site
already has its lower arm in the ambient graph. No lowest-path selection
or lower-subdisk hypothesis is needed in this version. -/
theorem Middle.prepare (M : Middle T ω c) (h : M.crosses)
    (o : Outlet D ω (!c) M.P M.bottom U S)
    (inside : ∀ x ∈ M.P.disk.vertices, x ∈ D.vertices) :
    ∃ w : D.graph.Walk (M.P.B 0) (M.P.B M.h), w.IsPath ∧
      ∀ z ∈ w.support, z ∈ D.vertices ∧ ω z = c ∧ z ∈ M.fringe ∧
        Contact D ω (!c) U S z := by
  obtain ⟨w,hw,hs⟩ := M.frontier h
  refine ⟨w.mapLe o.edges,hw.mapLe _,?_⟩
  rw [Walk.support_mapLe_eq_support]
  intro z hz
  obtain ⟨hd,hf,hc⟩ := hs z hz
  exact ⟨inside z hd,hc,hf,o.join hf⟩

end PercolationRSW.SwitchConstruction
