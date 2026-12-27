-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.FixedLandings

@[expose] public section

/-!
# Attaching guards after separation

The central paths need only pass near the two prescribed points. The
circuits about these points can be bought in the same terminals as the
turning paths. Their entire supports are disjoint from every other lane
and from the unconfined middle of the old paths.
-/

namespace PercolationRSW.Annular.Turn

open MeasureTheory RadialArm RadialArm.ArcTubes PeriodicTriangulation
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {j : ℕ} {φ a b s R r t η δ ε : ℝ} {x z : ℂ}
  {H : Set ℂ} {I J : Fin j → AngleArc} {U V W : Ends j} {i : Fin j}
  {ω : T.V → Bool} {word : Fin j → Bool} {c : Bool}

variable {A : Fin j → AngleArc} {L P Q : Fin j → Set T.V} {q : ℝ}
  {θ : Parameters} {D : Event T}
  {α : ℝ} {S : Set T.V} {v : T.V} {ψ : ℝ}

def Close (T : PeriodicTriangulation) (S : Set T.V) (ψ : ℝ) (x : ℂ) (ε t : ℝ) : Prop :=
  ∃ v ∈ S, ‖T.pos v - rayFoot ψ x t‖ < 4*ε*t

structure Bare (T : PeriodicTriangulation) (ω : T.V → Bool) (H : Set ℂ) (x : ℂ)
    (word : Fin j → Bool) (V : Ends j) (ε a b : ℝ) (L : Fin j → Set T.V) : Prop where
  cross : ∀ i, CrossingSet T ω H x (word i) (6*a) b (L i)
  apart : Pairwise fun i k => Disjoint (L i) (L k)
  support : ∀ i v, v ∈ L i → v ∈ band T x (6*a) b
  bounds : ∀ i v, v ∈ L i → 4*a ≤ ‖T.pos v-x‖ ∧ ‖T.pos v-x‖ ≤ 5*b/4
  first : ∀ i v, v ∈ L i → ‖T.pos v-x‖ ≤ 9*a → T.pos v ∈ V.area i
  last : ∀ i v, v ∈ L i → 2*b/3 ≤ ‖T.pos v-x‖ → T.pos v ∈ V.area i
  near : ∀ i, Close T (L i) (V.axis i) x ε (6*a)
  far : ∀ i, Close T (L i) (V.axis i) x ε b

def bare (T : PeriodicTriangulation) (H : Set ℂ) (x : ℂ) (word : Fin j → Bool)
    (V : Ends j) (ε a b : ℝ) : Event T :=
  {ω | ∃ L, Bare T ω H x word V ε a b L}

theorem Bare.transfer {σ : T.V → Bool} (h : Bare T ω H x word V ε a b L)
    (hc : ∀ i z, z ∈ L i → σ z = word i) : Bare T σ H x word V ε a b L :=
  {h with cross := fun i => { h.cross i with color := hc i } }

theorem bare_dep : DependsOnFinset (bare T H x word V ε a b) (band T x (6*a) b) := by
  intro ω σ he
  constructor
  · rintro ⟨L,h⟩
    exact ⟨L,h.transfer fun i z hz => (he z (h.support _ _ hz)).symm.trans ((h.cross i).color _ hz)⟩
  · rintro ⟨L,h⟩
    exact ⟨L,h.transfer fun i z hz => (he z (h.support _ _ hz)).trans ((h.cross i).color _ hz)⟩

variable (g : Connect φ H x η I A J U V W a b)

include g in
theorem bare_only {k : Fin j} (h : Bare T ω H x word V ε a b L)
    (hv : v ∈ L i) (hw : v ∈ support T φ H x I A J a b k) : i = k := by
  obtain ⟨hl,hu⟩ := h.bounds _ _ hv
  by_contra hn
  apply Set.disjoint_left.mp (g.left.last.disjoint hn)
  · rcases Finset.mem_union.mp hw with hw|hw
    · exact h.first _ _ hv (by linarith [(info hw).2.1,g.pos])
    · exact h.last _ _ hv (by linarith [(info hw).1,g.pos'])
  · rcases Finset.mem_union.mp hw with hw|hw
    · exact (last_zone g.left g.pos (by linarith [g.pos])).mp (info hw).2.2
    · exact (first_zone g.right g.pos' (by linarith [g.pos'])).mp (info hw).2.2

include g in
theorem bare_stable :
    Stable (bare T H x word V ε a b) (support T φ H x I A J a b) word := by
  rintro c ω σ he hd ⟨L,h⟩
  refine ⟨L,h.transfer ?_⟩
  intro i v hv
  have hc := (h.cross i).color v hv
  by_cases heq : ω v = σ v
  · exact heq.symm.trans hc
  obtain ⟨k,hk,hm⟩ := hd v heq
  rw [bare_only g h hv hm,hk] at hc ⊢
  exact he _ hc

theorem Close.hit {K : Set T.V} (hl : Linked T S) (h : Close T S ψ x ε t)
    (he : 0 < ε) (ht : 0 < t) (hg : Guard T K ψ x ε t)
    (far : ∃ w ∈ S, 8*ε*t ≤ ‖T.pos w-rayFoot ψ x t‖) :
    ∃ z ∈ S, z ∈ K := by
  obtain ⟨u,hu,hu'⟩ := h
  obtain ⟨v,hv,hv'⟩ := far
  obtain ⟨p,hp⟩ := hl u hu v hv
  have hn : 2 ≤ p.support.length := by
    cases p with
    | nil => linarith [mul_pos he ht]
    | cons => simp [SimpleGraph.Walk.length_support]
  obtain ⟨z,hz,hk⟩ := hg _ hn (isVertexWalk_of_walk p) (by simpa using hu')
    (by simpa [SimpleGraph.Walk.length_support] using hv')
  exact ⟨z,hp z hz,hk⟩

def shell (T : PeriodicTriangulation) (x : ℂ) (ψ ε t : ℝ) :=
  T.annulusVertsFinset (rayFoot ψ x t) (4*ε*t) (8*ε*t)

theorem shell_near (hv : v ∈ shell T x ψ ε t) : ‖T.pos v-rayFoot ψ x t‖ ≤ 8*ε*t :=
  (Finset.mem_filter.mp hv).2.2.le

theorem shell_edge (hv : v ∈ shell T x ψ ε t) : ∃ w, T.G.Adj v w := by
  have h := (Finset.mem_filter.mp hv).1
  unfold ballVertsFinset at h
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image] at h
  obtain ⟨⟨d,_,f,_,j,_,hj⟩,_⟩ := h
  rw [← hj,← T.shiftF_verts]
  exact ⟨_,T.tri_adj (T.shiftF d f) j (j+1) (by fin_cases j <;> decide)⟩

theorem gate_set (h : ω ∈ gate T x c ψ ε t) :
    ∃ K : Set T.V, Linked T K ∧ Guard T K ψ x ε t ∧
      ∀ v ∈ K, ω v = c ∧ v ∈ shell T x ψ ε t := by
  obtain ⟨l,hn,hw,hc,hg⟩ := guard_of_circuit h
  refine ⟨_,Linked.list hw,hg,fun v hv => ?_⟩
  obtain ⟨hcol,hi,ho⟩ := hc v hv
  have edge : ∃ u, T.G.Adj v u := by
    obtain ⟨m,hm,rfl⟩ := List.getElem_of_mem (show v ∈ l from hv)
    by_cases h' : m+1 < l.length
    · exact ⟨_,hw m h'⟩
    exact ⟨l[m-1]'(by omega),by simpa only [show m-1+1=m by omega] using
      (hw (m-1) (by omega)).symm⟩
  obtain ⟨u,e⟩ := edge
  exact ⟨hcol,Finset.mem_filter.mpr ⟨T.mem_ballVertsFinset_of_adj _ _ e ho.le,hi,ho⟩⟩

structure AtEnds (φ : ℝ) (H : Set ℂ) (x : ℂ) (η α ε : ℝ) (I A J : Fin j → AngleArc)
    (U V W : Ends j) (a b : ℝ) : Prop extends Connect φ H x η I A J U V W a b where
  middle : Chart φ H x α A V
  posG : 0 < ε
  smallG : ε ≤ 1/128
  narrowG : ε ≤ α/128

variable (f : AtEnds φ H x η α ε I A J U V W a b)

def innerSet (T : PeriodicTriangulation) (V : Ends j) (x : ℂ) (ε a : ℝ) (i : Fin j) :=
  shell T x (V.axis i) ε (6*a)

def outerSet (T : PeriodicTriangulation) (V : Ends j) (x : ℂ) (ε b : ℝ) (i : Fin j) :=
  shell T x (V.axis i) ε b

include f in
theorem shell_info (hv : v ∈ innerSet T V x ε a i ∨ v ∈ outerSet T V x ε b i) :
    v ∈ support T φ H x I A J a b i ∧ v ∈ band T x (6*a) b ∧
      T.pos v ∈ V.area i ∧ 4*a ≤ ‖T.pos v-x‖ ∧ ‖T.pos v-x‖ ≤ 5*b/4 := by
  have ha := f.pos
  have hb := f.toConnect.pos'
  have hfar := f.far
  have hα : 0 < α := by linarith [f.posG,f.narrowG]
  have mem {t u : ℝ} (he : ∃ w, T.G.Adj v w) (hi : t ≤ ‖T.pos v-x‖) (ho : ‖T.pos v-x‖ < u) :
      v ∈ T.annulusVertsFinset x t u := by
    obtain ⟨w,e⟩ := he
    exact Finset.mem_filter.mpr ⟨T.mem_ballVertsFinset_of_adj _ _ e ho.le,hi,ho⟩
  rcases hv with hv | hv
  · have h := shell_near hv
    have hm := f.middle.disk (i := i) (by positivity) hα f.smallG f.narrowG h
    obtain ⟨hl,hu⟩ := disk_band (by positivity) f.smallG h
    exact ⟨Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨
      mem (shell_edge hv) (by linarith) (by linarith),
      (last_zone f.left ha (by linarith)).mpr hm⟩),
      mem (shell_edge hv) (by linarith) (by linarith),hm,by linarith,by linarith⟩
  · have h := shell_near hv
    have hm := f.middle.disk (i := i) hb hα f.smallG f.narrowG h
    obtain ⟨hl,hu⟩ := disk_band hb f.smallG h
    exact ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨
      mem (shell_edge hv) (by linarith) (by linarith),
      (first_zone f.right hb (by linarith)).mpr hm⟩),
      mem (shell_edge hv) (by linarith) (by linarith),hm,by linarith,by linarith⟩

def guards (T : PeriodicTriangulation) (V : Ends j) (x : ℂ) (word : Fin j → Bool)
    (ε a b : ℝ) (i : Fin j) :=
  gate T x (word i) (V.axis i) ε (6*a) ∩ gate T x (word i) (V.axis i) ε b

include f in
theorem add_guards :
    bare T H x word V ε a b ∩ (⋂ i, guards T V x word ε a b i) ⊆
      centerEvent T H x word V ε a b := by
  rintro ω ⟨⟨L,h⟩,hg⟩
  choose P hp gp cp using fun i => gate_set (Set.mem_iInter.mp hg i).1
  choose Q hq gq cq using fun i => gate_set (Set.mem_iInter.mp hg i).2
  let F := fun i => L i ∪ P i ∪ Q i
  have sub (i) : L i ⊆ F i := fun _ hv => Or.inl (Or.inl hv)
  have ha := f.pos
  have hb := f.toConnect.pos'
  have hfar := f.far
  have hs := f.smallG
  have link (i) : Linked T (F i) := by
    have h₁ : ∃ v ∈ L i, v ∈ P i := by
      apply (h.near i).hit (h.cross i).linked f.posG (by positivity) (gp i)
      obtain ⟨v,hv,hd⟩ := (h.cross i).far
      have ht := norm_add_le (T.pos v-rayFoot (V.axis i) x (6*a)) (rayFoot (V.axis i) x (6*a)-x)
      rw [sub_add_sub_cancel,norm_rayFoot _ _ (by positivity)] at ht
      exact ⟨v,hv,by linarith [mul_le_mul_of_nonneg_right hs ha.le]⟩
    have h₂ : ∃ v ∈ L i, v ∈ Q i := by
      apply (h.far i).hit (h.cross i).linked f.posG hb (gq i)
      obtain ⟨v,hv,hd⟩ := (h.cross i).near
      have ht := norm_add_le (rayFoot (V.axis i) x b-T.pos v) (T.pos v-x)
      rw [sub_add_sub_cancel,norm_rayFoot _ _ hb.le,norm_sub_rev _ (T.pos v)] at ht
      exact ⟨v,hv,by linarith [mul_le_mul_of_nonneg_right hs hb.le]⟩
    obtain ⟨v,hv,hq'⟩ := h₂
    exact ((h.cross i).linked.union (hp i) h₁).union (hq i) ⟨v,Or.inl hv,hq'⟩
  have cases' (i) (v) (hv : v ∈ F i) : v ∈ L i ∨
      (ω v = word i ∧ (v ∈ innerSet T V x ε a i ∨ v ∈ outerSet T V x ε b i)) := by
    rcases hv with (hv|hv)|hv
    · exact Or.inl hv
    · exact Or.inr ⟨(cp i v hv).1,Or.inl (cp i v hv).2⟩
    · exact Or.inr ⟨(cq i v hv).1,Or.inr (cq i v hv).2⟩
  have hd : Pairwise fun i k => Disjoint (F i) (F k) := by
    intro i k hik
    refine Set.disjoint_left.mpr fun v hv hw => ?_
    rcases cases' i v hv with hi | hi <;> rcases cases' k v hw with hk | hk
    · exact Set.disjoint_left.mp (h.apart hik) hi hk
    · exact hik (bare_only f.toConnect h hi (shell_info f hk.2).1)
    · exact hik (bare_only f.toConnect h hk (shell_info f hi.2).1).symm
    · exact Finset.disjoint_left.mp (disjoint f.toConnect hik)
        (shell_info f hi.2).1 (shell_info f hk.2).1
  have hc (i) : CrossingSet T ω H x (word i) (6*a) b (F i) := by
    refine ⟨link i,?_,?_,(h.cross i).near.imp (fun _ hv => ⟨sub i hv.1,hv.2⟩),
      (h.cross i).far.imp (fun _ hv => ⟨sub i hv.1,hv.2⟩)⟩
    · exact fun v hv => (cases' i v hv).elim ((h.cross i).color _) And.left
    · intro v hv
      rcases cases' i v hv with hm | hm
      · exact (h.cross i).inside v hm
      · exact ((f.middle.area i _).mp (shell_info f hm.2).2.2.1).1
  refine ⟨F, ⟨hc,hd,?_,?_,?_,fun i => (gp i).mono (fun _ h => Or.inl (Or.inr h)),
    fun i => (gq i).mono (fun _ h => Or.inr h)⟩,?_⟩
  · exact fun i v hv => (cases' i v hv).elim (h.support i v) (fun k => (shell_info f k.2).2.1)
  · intro i v hv he
    exact (cases' i v hv).elim (fun hl => h.first i v hl (by linarith))
      (fun k => (shell_info f k.2).2.2.1)
  · intro i v hv he
    exact (cases' i v hv).elim (fun hl => h.last i v hl he)
      (fun k => (shell_info f k.2).2.2.1)
  · exact fun i v hv => (cases' i v hv).elim (h.bounds i v) (fun k => (shell_info f k.2).2.2.2)

include f in
theorem guard_dep (i : Fin j) :
    DependsOnFinset (guards T V x word ε a b i) (support T φ H x I A J a b i) := by
  intro ω σ he
  exact and_congr
    (dependsOnFinset_annulusCircuit T _ _ _ _ ω σ fun v hv =>
      he v (shell_info f (i := i) (Or.inl hv)).1)
    (dependsOnFinset_annulusCircuit T _ _ _ _ ω σ fun v hv =>
      he v (shell_info f (i := i) (Or.inr hv)).1)

def GuardPrice (T : PeriodicTriangulation) (ε d s : ℝ) : Prop :=
  ∀ {t : ℝ}, s ≤ t → ∀ (x : ℂ) (c : Bool) (ψ : ℝ), Bound halfParam c (gate T x c ψ ε t) d

theorem guard_price (hBR : BollobasRiordanLR T) (he : 0 < ε) :
    ∃ d s : ℝ, 0 < d ∧ GuardPrice T ε d s := by
  obtain ⟨_,r₁,d,_,_,_,hd,_,hc⟩ := thm_thm_2_13_all_scales_rsw T hBR
  refine ⟨d,3*r₁ 7 / (4*ε),hd,?_⟩
  intro t ht x c ψ
  apply circuit_bound hd.le
  rw [show 8*ε*t = 2*(4*ε*t) by ring]
  exact hc _ _ _ (by rw [mul_comm (4*ε)]; exact (div_le_iff₀ (by positivity : 0 < 4*ε)).mp ht)

include f in
theorem bare_corridors {d m : ℝ}
    (h : Rates T η δ q s) (hq : 0 < q) (ha : s ≤ a) (hd : δ ≤ ε)
    (cost : GuardPrice T ε d m) (hd' : 0 < d) (hm : m ≤ a) (word : Fin j → Bool) :
    ∃ e : ArmSeparation.Corridors T (bare T H x word V ε a b)
        (guarded T H x word U W δ a (6*b)),
      (q*d * (q*d))^j ≤ T.critMeasure.real e.black * T.critMeasure.real e.white := by
  let P := paid T φ H x I A U V word δ a
  let Q := paid T φ H x A J V W word δ b
  let Z := guards T V x word ε a b
  have hp := f.pos
  have hb : a ≤ b := by linarith [f.far]
  have bound (i) : Bound halfParam (word i) ((P i ∩ Q i) ∩ Z i) (q*d * (q*d)) := by
    rw [show q*d*(q*d) = (q*q)*(d*d) by ring]
    exact ((h f.left ha word i).inter (h f.right (ha.trans hb) word i)).inter
      ((cost (by linarith : m ≤ 6*a) x _ _).inter (cost (hm.trans hb) x _ _))
  refine combine (p := fun i => (P i ∩ Q i) ∩ Z i) (by positivity) bound
    ?_ (disjoint f.toConnect) ⟨_,bare_dep⟩ (bare_stable f.toConnect) ?_
  · intro i ω σ he'
    exact and_congr (and_congr (piece_dep ω σ fun v hv => he' v (Finset.mem_union_left _ hv))
      (piece_dep ω σ fun v hv => he' v (Finset.mem_union_right _ hv)))
      (guard_dep f i ω σ he')
  · rintro ω ⟨hl,he'⟩
    obtain ⟨L,hm'⟩ := add_guards f (word := word) (show
      ω ∈ bare T H x word V ε a b ∩ (⋂ i, Z i) from
        ⟨hl,Set.mem_iInter.mpr fun i => (Set.mem_iInter.mp he' i).2⟩)
    choose l hleft using fun i => (Set.mem_iInter.mp he' i).1.1
    choose p hright using fun i => (Set.mem_iInter.mp he' i).1.2
    exact ⟨_,bundle f.toConnect hm' hleft hright hd f.smallG⟩

end

end PercolationRSW.Annular.Turn
