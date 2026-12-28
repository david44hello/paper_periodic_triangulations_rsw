-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FlatFan

@[expose] public section

/-!
# Routing all arrivals to flat windows

An anchor belongs to a single tree. Appending the reserved terminal
crossing cannot meet an original prefix because every point after the
anchor has positive signed level. The old and new lists have the same
head and the same colour.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat.Panels

open GuardAnnuli ScreenGates Assign

variable {T : PeriodicTriangulation} {out : Bool} {R t η : ℝ}
  {ω : T.V → Bool} {m : ℕ} {word : Fin m → Bool} {src p : Fin m → List T.V}
  {P : Panels T out R t η ω} {index : Fin m ↪ P.Port}

variable (arr : ∀ a, Arrival T out R t (src a))
  (paint : ∀ a, ∀ v ∈ src a, ω v = word a)
  (paths : Paths p)
  (via : ∀ a, Via T.G (P.node (index a)) (P.site (index a)) (src a) (p a))

def path (P : Panels T out R t η ω) (index : Fin m ↪ P.Port)
    (p : Fin m → List T.V) (a : Fin m) : List T.V :=
  let tail : List T.V := P.rest (index a)
  p a ++ tail

include via

theorem keep (a) (v) (hv : v ∈ P.path index p a) :
    v ∈ src a ∨ v ∈ P.tree (index a) := by
  rcases List.mem_append.mp hv with h|h
  · exact ((via a).support _ h).imp_right Or.inl
  · exact Or.inr (Or.inr h)

theorem meet (a) : ∃ v ∈ src a, Side R t (index a).1 (T.pos v) := by
  obtain ⟨_,x,_,_,e,_,_,_,h⟩ := via a
  exact ⟨x,by rw [e]; simp,P.side (i := index a) (Or.inl (h _ List.mem_cons_self))⟩

include arr

theorem append_walk (a : Fin m) :
    IsVertexWalk T.G (P.path index p a) ∧ (P.path index p a).head? = (src a).head? ∧
    P.site (index a) :: P.rest (index a) <:+ P.path index p a := by
  obtain ⟨u,hu⟩ := List.getLast?_eq_some_iff.mp (via a).finish
  have hw : (p a).IsChain T.G.Adj := by
    rw [List.isChain_iff_getElem]
    exact (via a).walk (arr a).walk
  have hq : (P.site (index a) :: P.rest (index a)).IsChain T.G.Adj := by
    rw [List.isChain_iff_getElem]
    exact (P.launch (index a).1).walk _
  have head := (via a).head
  dsimp only [path]
  erw [hu,List.append_assoc,List.singleton_append]
  rw [hu] at hw head
  refine ⟨?_,?_,⟨u,rfl⟩⟩
  · exact fun i hi => (List.isChain_split.mpr ⟨hw,hq⟩).getElem i hi
  · cases u <;> exact head

theorem rest_free (a b : Fin m) : (p a).Disjoint (P.rest (index b)) := by
  intro v hv hh
  rcases (via a).support _ hv with hv|hv
  · linarith [P.level_rest (index b) _ hh,(arr a).below v hv,T.dMax_pos]
  · exact P.tail_off (index b) (index a) v hh hv

include paths in
theorem append_paths : Paths (P.path index p) := by
  constructor
  · intro a
    exact (paths.simple a).append ((P.launch (index a).1).simple (index a).2).tail
      (fun _ h => rest_free arr via a a h)
  · intro a b h v hv hw
    rcases List.mem_append.mp hv with hv|hv <;> rcases List.mem_append.mp hw with hw|hw
    · exact paths.disjoint a b h hv hw
    · exact rest_free arr via a b hv hw
    · exact rest_free arr via b a hw hv
    · exact Set.disjoint_left.mp (P.disjoint (i := index a) (j := index b) (index.injective.ne h))
        (Or.inr hv) (Or.inr hw)

theorem window (a : Fin m) :
    FreeEnd T out R t η (index a).1 (P.point (index a)) (P.path index p a) := by
  let i := index a
  let f := i.1
  let A := P.launch f
  let J := P.panel f
  have hpos := mul_pos P.pos (show 0 < 8*R by linarith [P.size.rp])
  have h₀ := A.hit_re i.2
  have h₁ := A.hit_margin i.2
  have h₂ := A.across i.2
  have h₃ := A.ball i.2
  have h₄ := A.edge i.2
  rw [J.scale] at h₀ h₁ h₂ h₃
  rw [J.lower,J.upper] at h₁
  refine ⟨h₀,h₁,⟨_,(append_walk arr via a).2.2,h₂,?_,?_⟩,?_,?_⟩
  · intro v hv
    have h := h₃ v hv
    rw [f.position out R T v] at h
    exact h
  · obtain ⟨hl,h⟩ := h₄
    refine ⟨hl,?_⟩
    rw [← f.position out R T _,← f.position out R T _]
    exact h
  · intro v hv hh
    have h := (keep via a v hv).resolve_left (fun h => hh.not_ge ((arr a).below v h))
    exact ⟨P.side (i := index a) h,P.cap _ v h hh⟩
  · intro v hv
    rcases keep via a v hv with h|h
    · linarith [(arr a).below v h,T.dMax_pos]
    · exact P.bound _ _ h

include paths paint in
theorem served : Served T out R t η ω word src (P.path index p)
    (fun a => (index a).1) (fun a => P.point (index a)) := by
  refine ⟨append_paths arr paths via,fun a => (append_walk arr via a).2.1,
    fun a => (append_walk arr via a).1,?_,?_,window arr via,
    fun _ _ h => P.spaced (index.injective.ne h)⟩
  · intro a v hv
    let i := index a
    have h := (via a).color (paint a) ((P.fronts i.1).mono i.2)
    rcases List.mem_append.mp hv with hv|hv
    · exact h v hv
    · exact ((P.launch i.1).rest_color i.2 _ hv).trans
        (h _ (List.mem_of_mem_getLast? (via a).finish))
  · intro a v hv
    exact (keep via a v hv).imp_right fun h => ⟨P.side (i := index a) h,meet via a⟩

omit arr via in
theorem serve (P : Panels T out R t η ω) (arr : ∀ a, Arrival T out R t (src a))
    (dis : ∀ a b, a ≠ b → (src a).Disjoint (src b))
    (paint : ∀ a, ∀ v ∈ src a, ω v = word a) :
    ∃ paths f z, Served T out R t η ω word src paths f z := by
  obtain ⟨index,p,hp,via⟩ := P.assign arr dis paint
  exact ⟨_,_,_,served arr paint hp via⟩

end PercolationRSW.ArmSweep.Flat.Panels
