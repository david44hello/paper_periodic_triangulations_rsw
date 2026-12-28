-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SweepBranch

@[expose] public section

/-!
# Simultaneous assignment for several different boundary portions

Take a finite collection of sweeps in one ambient graph. A trimmed leg
can use any of their domains. Its first contact within that domain is
distinct from the contacts of all other legs. This also applies if the
new paths approach different faces than the old paths.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep

open Reroute Assign
open scoped Classical

variable {V I : Type} {G : SimpleGraph V} {ω : V → Bool}
  {m : ℕ} {word : Fin m → Bool} {original : Fin m → List V}

/-- A completed sweep with its connected targets, stopped at the
anchors. Nothing to do with paths outside this one domain is assumed. -/
structure Front (G : SimpleGraph V) (ω : V → Bool) where
  D : Domain V
  n : ℕ
  F : Family V n
  drawing : Drawing D F
  shield : F.Shield
  k : ℕ
  f : History n k
  run : F.Run ω f
  halt : ∀ i, F.Monochrome ω i → ∃ x ∈ F.path i, x ∈ F.total f
  tree : Fin k → Set V
  site : Fin k → V
  contains : ∀ i, ∀ x ∈ F.path (f i).1, x ∈ tree i
  targets : Targets G tree site
  mono : ∀ i, ∀ x ∈ tree i, ω x = ω (site i)

namespace Front

variable (P : Front G ω) {l l' : List V}

/-- A proper crossing lying on the path and the number of the first
selected crossing it meets. -/
def Contact (l : List V) (i : Fin P.k) : Prop :=
  ∃ a, P.F.Monochrome ω a ∧ P.F.path a ⊆ l ∧ P.F.Avoids (P.F.used P.f i) a ∧
    ∃ x ∈ P.F.path (P.f i).1, x ∈ P.F.path a

theorem contact (hc : ∃ p ⊆ l, Crossing P.D p) {c : Bool} (hm : ∀ x ∈ l, ω x = c) :
    ∃ i, P.Contact l i := by
  obtain ⟨p,hp,hc⟩ := hc
  obtain ⟨a,rfl⟩ := P.drawing.complete _ hc
  have ha : P.F.Monochrome ω a :=
    fun v hv => (hm v (hp hv)).trans (hm _ (hp (P.F.onPath _))).symm
  obtain ⟨e,he⟩ := P.shield.contacts P.run P.halt (fun _ : Fin 1 => a)
    (fun _ => ha) (fun i k h => (h (Subsingleton.elim i k)).elim)
  exact ⟨e 0,a,ha,hp,he 0⟩

variable {P} {i : Fin P.k}

theorem Contact.touch (h : P.Contact l i) : ∃ v ∈ l, v ∈ P.tree i := by
  obtain ⟨a,_,hs,_,x,hx,hx'⟩ := h
  exact ⟨x,hs hx',P.contains i x hx⟩

theorem Contact.clash (h : P.Contact l i) (h' : P.Contact l' i) (hd : l.Disjoint l') :
    False := by
  obtain ⟨a,ha,hs,hu,x,hx,hxa⟩ := h
  obtain ⟨b,hb,hs',hu',y,hy,hyb⟩ := h'
  have d : (P.F.path a).Disjoint (P.F.path b) := fun _ hv hw => hd (hs hv) (hs' hw)
  rcases lt_trichotomy a b with hab|hab|hab
  · exact P.shield.single (P.run i).1 ha hu hab d hy hyb
  · subst b
    exact d hxa hxa
  · exact P.shield.single (P.run i).1 hb hu' hab d.symm hx hxa

variable (B : I → Front G ω)

abbrev Port := Σ i, Fin (B i).k

def covered (l : List V) : Prop := ∃ i, ∃ q ⊆ l, Crossing (B i).D q

def node (a : Port B) := (B a.1).tree a.2
def tip (a : Port B) := (B a.1).site a.2

theorem count {t : ℕ} (e : Port B ≃ Fin t)
    {out : Fin m → List V} (paths : Paths out)
    (color : ∀ i, ∀ v ∈ out i, ω v = word i)
    (legs : ∀ i, covered B (out i)) :
    m ≤ (touched (node B ∘ e.symm) out).ncard := by
  have pick (a : Fin m) : ∃ p : Port B, (B p.1).Contact (out a) p.2 := by
    obtain ⟨i,h⟩ := legs a
    obtain ⟨u,hu⟩ := (B i).contact h (color a)
    exact ⟨⟨i,u⟩,hu⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro a b heq
    by_contra ne
    have hb := hf b
    rw [← heq] at hb
    exact (hf a).clash hb (paths.disjoint a b ne)
  have sub : Set.range (e ∘ f) ⊆ touched (node B ∘ e.symm) out := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨v,hv,ht⟩ := (hf a).touch
    refine ⟨a,v,hv,?_⟩
    change v ∈ node B (e.symm (e (f a)))
    rw [e.symm_apply_apply]
    exact ht
  have h := Set.ncard_le_ncard sub (Set.toFinite _)
  rw [Set.ncard_range_of_injective (e.injective.comp inj), Nat.card_fin] at h
  exact h

theorem node_disjoint (sep : ∀ i j, i ≠ j → ∀ u v, Disjoint ((B i).tree u) ((B j).tree v)) :
    Pairwise fun u v => Disjoint (node B u) (node B v) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  by_cases eq : i = j
  · subst j
    exact (B i).targets.disjoint fun e => h (congrArg (Sigma.mk i) (show u = v from e))
  · exact sep i j eq u v

/-- The local geometric input concerns a single original path and at
most one target. It need not be checked on tuples of paths. -/
theorem assign_all [Fintype I]
    (sep : ∀ i j, i ≠ j → ∀ u v, Disjoint ((B i).tree u) ((B j).tree v))
    (src : Paths original) (paint : ∀ a, ∀ v ∈ original a, ω v = word a)
    (cross : ∀ a, covered B (original a))
    (via : ∀ a (u : Port B) l, Via G (node B u) (tip B u) (original a) l →
      l.Nodup → covered B l) :
    ∃ (index : Fin m ↪ Port B) (out : Fin m → List V), Paths out ∧ ∀ a,
      Via G (node B (index a)) (tip B (index a)) (original a) (out a) := by
  let e := Fintype.equivFin (Port B)
  have tar : Targets G (node B ∘ e.symm) (tip B ∘ e.symm) :=
    ⟨fun _ _ h => node_disjoint B sep (e.symm.injective.ne h),
      fun u => (B (e.symm u).1).targets.tip _,fun u => (B (e.symm u).1).targets.link _⟩
  have bound (out) (ho : Admissible G (node B ∘ e.symm) (tip B ∘ e.symm) original out) :
      m ≤ (touched (node B ∘ e.symm) out).ncard := by
    apply count B (word := word) e ho.toPaths
    · intro a
      rcases ho.route a with h|⟨u,h⟩
      · rw [h]; exact paint a
      · exact h.color (paint a) ((B (e.symm u).1).mono _)
    · intro a
      rcases ho.route a with h|⟨u,h⟩
      · rw [h]; exact cross a
      · exact via a (e.symm u) _ h (ho.simple a)
  obtain ⟨index,out,h,_⟩ := assign tar src bound
  exact ⟨⟨e.symm ∘ index,e.symm.injective.comp h.injective⟩,out,h.toPaths,h.via⟩

end Front
end PercolationRSW.ArmSweep
