-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ScreenGates
public import PercolationRSW.ArmSeparationInduction

@[expose] public section

/-!
# From the outward sweep to a free half-square landing

The catalogue is fixed before sampling. The full drawing and its placement
may be chosen after seeing the input paths. We cut these paths at their first
outer visit and apply the same successful sweep to every such choice.

The output event only keeps the paths and their actual landing faces. The
history, revealed colors, gates and original paths do not enter the event.
This matters both for localization and for local monotonicity on the grid.
-/

namespace PercolationRSW.SweepPass

open GuardAnnuli ArmSweep ArmSweep.Reroute ScreenGates
open ArmSeparation (Grid gridLanding sectionOn)
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {p : unitInterval} {j m l : ℕ}
  {r R N M s L η : ℝ} {profile : ℝ → ℝ} {word : Fin j → Bool}
  {ω σ : T.V → Bool} {starts : Set (Fin j → T.V)}

abbrev Event (T : PeriodicTriangulation) := ArmSeparation.Event T

/-- A catalogue for the annulus at N. The perturbation can vary with N. -/
structure Test (T : PeriodicTriangulation) (N : ℝ) where
  n : ℕ
  F : Family T.V n
  ε : ℝ
  shift : ε ∈ Set.Icc 0 T.dMax
  fit : Fits T N ε F

def Test.good (C : Test T N) (m : ℕ) (η : ℝ) : Event T :=
  trial T C.F m N C.ε η

/-- The uncolored path data. The admissible ordered start tuples can encode
a prescribed inner landing. Both radii allow for the last edge of a cut. -/
structure Bundle (T : PeriodicTriangulation) {j : ℕ} (starts : Set (Fin j → T.V)) (r : ℝ) where
  start : Fin j → T.V
  permitted : start ∈ starts
  close : ∀ i, box (T.pos (start i)) ≤ r + T.dMax
  path : Fin j → List T.V
  head : ∀ i, (path i).head? = some (start i)
  walk : ∀ i, IsVertexWalk T.G (path i)
  simple : ∀ i, (path i).Nodup
  domain : ∀ i, ∀ v ∈ path i, 0 < (T.pos v).im ∧ r - T.dMax ≤ box (T.pos v)
  interior : ∀ i, ∀ v ∈ path i, v ≠ start i → r < box (T.pos v)
  disjoint : ∀ i k, i ≠ k → (path i).Disjoint (path k)

def Bundle.Paint (B : Bundle T starts r) (word : Fin j → Bool) (ω : T.V → Bool) : Prop :=
  ∀ i, ∀ v ∈ B.path i, ω v = word i

def Bundle.Reaches (B : Bundle T starts r) (R : ℝ) : Prop :=
  ∀ i, ∃ v ∈ B.path i, R - T.dMax ≤ box (T.pos v)

def source (T : PeriodicTriangulation) {j : ℕ} (starts : Set (Fin j → T.V))
    (word : Fin j → Bool) (r R : ℝ) : Event T :=
  {ω | ∃ B : Bundle T starts r, B.Reaches R ∧ B.Paint word ω}

/-- The remaining uncolored construction at one trial. The full drawing
contains each input path up to the buffered level. An edge leaving that
level starts on the outer boundary. No choice of cut or rerouting is input. -/
structure DrawingFor (C : Test T N) (B : Bundle T starts r) where
  D : Domain T.V
  drawing : Drawing D C.F
  place : Placement drawing B.start
  geometry : Geometry T C.ε (2*N) drawing
  turns : TurnOrder place
  contains : ∀ i, ∀ v ∈ B.path i, box (T.pos v) < outer T C.ε (2*N) → v ∈ D.region
  edge : ∀ i, ∀ u ∈ B.path i, ∀ v ∈ B.path i, T.G.Adj u v →
    box (T.pos u) < outer T C.ε (2*N) → box (T.pos v) < outer T C.ε (2*N) → D.G.Adj u v

variable {C : Test T N} {B : Bundle T starts r}

theorem DrawingFor.initial (G : DrawingFor C B) (hs : r ≤ N) (i : Fin j) :
    B.start i ∉ G.D.belt := by
  intro hb
  have h := ((G.geometry.belt _).mp hb).1.2.1
  linarith [C.shift.1, B.close i, T.dMax_pos]

theorem DrawingFor.exit (G : DrawingFor C B) (hm : 200*T.dMax ≤ 2*N)
    (i : Fin j) (u : T.V) (hu : u ∈ B.path i) (v : T.V) (hv : v ∈ B.path i)
    (hadj : T.G.Adj u v) (hin : box (T.pos u) < outer T C.ε (2*N))
    (hout : outer T C.ε (2*N) ≤ box (T.pos v)) : u ∈ G.D.outer := by
  have hy := (B.domain i v hv).1
  have hg := G.geometry.generic v ⟨u,hadj.symm⟩ hy
  refine G.geometry.outside ?_ hadj hy (lt_of_le_of_ne hout hg.symm)
  refine (G.geometry.belt u).mpr ⟨⟨(B.domain i u hu).1, ?_, hin⟩, v, hadj⟩
  unfold outer at hout
  linarith [box_le (T.pos v) (T.pos u), T.edge_dist_le_dMax hadj.symm, C.shift.2, T.dMax_pos]

/-- Use the first index reaching the outer vertex set or the level itself.
The second alternative alone would already put the preceding vertex in
the outer set, so the cut always retains a genuine outer vertex. -/
theorem DrawingFor.cut (G : DrawingFor C B) (hs : r ≤ N)
    (hm : 200*T.dMax ≤ 2*N) (hR : 4*N ≤ R) (hr : B.Reaches R)
    (hcol : B.Paint word ω) (i : Fin j) :
    ∃ q, q <+: B.path i ∧ Arm G.D ω (B.start i) (word i) q := by
  let P := B.path i
  let h := outer T C.ε (2*N)
  let K := Finset.univ.filter fun k : Fin P.length =>
    P[k.val] ∈ G.D.outer ∨ h ≤ box (T.pos P[k.val])
  have hpos := T.dMax_pos
  have hin : box (T.pos (B.start i)) < h := by
    unfold h outer
    linarith [C.shift.2, B.close i]
  have hn : K.Nonempty := by
    obtain ⟨v,hv,hfar⟩ := hr i
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hv
    refine ⟨⟨k,hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩⟩
    change outer T C.ε (2*N) ≤ box (T.pos (B.path i)[k])
    unfold outer
    linarith [C.shift.1]
  let k := K.min' hn
  have hk := k.isLt
  have he : P[k.val] ∈ G.D.outer ∨ h ≤ box (T.pos P[k.val]) :=
    (Finset.mem_filter.mp (Finset.min'_mem K hn)).2
  have first (a : ℕ) (ha : a < k.val) :
      P[a]'(by omega) ∉ G.D.outer ∧ box (T.pos (P[a]'(by omega))) < h := by
    by_contra! hh
    have hmem : (⟨a,by omega⟩ : Fin P.length) ∈ K := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, or_iff_not_imp_left.mpr hh⟩
    exact (not_le.mpr ha) (Finset.min'_le K _ hmem)
  have h₀ : P[0]'(by omega) = B.start i := by
    have hne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hhead : P.head? = some (B.start i) := B.head i
    rw [List.head?_eq_some_head hne, List.head_eq_getElem] at hhead
    exact Option.some.inj hhead
  have hlast : box (T.pos P[k.val]) < h := by
    by_contra! hbad
    have hk' : 0 < k.val := by
      by_contra! hz
      simp only [show k.val = 0 by omega, h₀] at hbad
      exact hin.not_ge hbad
    have hprev := first (k.val-1) (by omega)
    have hadj : T.G.Adj (P[k.val-1]'(by omega)) P[k.val] := by
      have e := B.walk i (k.val-1) (by change _ < P.length; omega)
      simpa only [show k.val-1+1 = k.val by omega] using e
    exact hprev.1 (G.exit hm i _ (List.getElem_mem _) _ (List.getElem_mem _) hadj hprev.2 hbad)
  have hout := he.resolve_right hlast.not_ge
  have below (a : ℕ) (ha : a ≤ k.val) : box (T.pos (P[a]'(by omega))) < h := by
    rcases ha.eq_or_lt with rfl | ha
    · exact hlast
    · exact (first _ ha).2
  let q := P.take (k.val+1)
  have len : q.length = k.val+1 := by simp [q, List.length_take, Nat.succ_le_of_lt hk]
  have hpre : q <+: B.path i := List.take_prefix _ _
  have last : q.getLast? = some P[k.val] := by
    rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega)),
      List.getLast_eq_getElem]
    simp only [q, List.getElem_take, show q.length - 1 = k.val by omega]
  refine ⟨q,hpre,⟨⟨(B.simple i).take, ?_, ?_, ?_, G.initial hs i,
    ⟨_,hout,last⟩, ?_⟩, fun v hv => hcol i v (hpre.subset hv)⟩⟩
  · intro a ha
    simp only [q, List.getElem_take]
    exact G.edge i _ (List.getElem_mem _) _ (List.getElem_mem _)
      (B.walk i a (by change _ < P.length; omega)) (below _ (by omega)) (below _ (by omega))
  · intro v hv
    apply G.contains i v (hpre.subset hv)
    obtain ⟨a,ha,rfl⟩ := List.getElem_of_mem hv
    simp only [q, List.getElem_take]
    exact below _ (by omega)
  · simpa only [q, P, List.head?_take, Nat.succ_ne_zero, ↓reduceIte] using B.head i
  · intro v hv hv'
    obtain ⟨a,ha,rfl⟩ := List.getElem_of_mem hv
    simp only [q, List.getElem_take] at hv' ⊢
    have e : a = k.val := by
      by_contra hne
      exact (first a (by omega)).1 hv'
    subst a
    exact last

theorem DrawingFor.cut_all (G : DrawingFor C B) (hs : r ≤ N)
    (hm : 200*T.dMax ≤ 2*N) (hR : 4*N ≤ R) (hr : B.Reaches R)
    (hcol : B.Paint word ω) :
    ∃ q : Fin j → List T.V, (∀ i, q i <+: B.path i) ∧ Arms G.D ω B.start word q := by
  choose q hq hq' using G.cut hs hm hR hr hcol
  exact ⟨q, hq, hq', fun i k hik v hv hw =>
    B.disjoint i k hik ((hq i).subset hv) ((hq k).subset hw)⟩

/-! ## Exact landings and their support -/

/-- The face point is on the first edge of the actual crossing suffix.
The cap condition covers all possible visits to the outer strip, including
those before the final crossing. -/
structure Landing (T : PeriodicTriangulation) {j : ℕ} (starts : Set (Fin j → T.V))
    (r η M : ℝ) extends Bundle T starts r where
  angle : Fin j → ℝ
  point : Fin j → ℂ
  frame : ∀ i, Aligned (angle i)
  face : ∀ i, normal (angle i) (point i) = M
  boundary : ∀ i, box (point i) = M
  height : ∀ i, rad η M (1/8) / 2 < (point i).im
  marked : ∀ i k, rad η M (1/8) < ‖point i - mark M k‖
  spaced : ∀ i k, i ≠ k → rad η M (1/2) < ‖point i - point k‖
  suffix : ∀ i, ∃ w, w <:+ path i ∧ Across T (angle i) η M (point i) w ∧
    (∀ v ∈ w, ‖T.pos v - point i‖ < rad η M (3/4)) ∧
    ∃ hl : 2 ≤ w.length, point i ∈ closedSeg (T.pos w[0]) (T.pos w[1])
  bound : ∀ i, ∀ v ∈ path i, box (T.pos v) ≤ M + η*M + T.dMax
  cap : ∀ i, ∀ v ∈ path i, M - 4*T.dMax < box (T.pos v) →
    ‖T.pos v - point i‖ < 2*rad η M (3/4)

def free (T : PeriodicTriangulation) {j : ℕ} (starts : Set (Fin j → T.V))
    (word : Fin j → Bool) (r η M : ℝ) : Event T :=
  {ω | ∃ E : Landing T starts r η M, E.Paint word ω}

theorem Landing.crossing (E : Landing T starts r η M) (h : E.Paint word ω)
    (hη : 0 ≤ η*M) (i : Fin j) :
    HasColorCrossing T (word i)
      (rotatedRect (E.angle i) (center (E.angle i) η M (E.point i)) (η*M) (2*rad η M (3/4)))
      (rectLeftSide (E.angle i) (center (E.angle i) η M (E.point i)) (η*M) (2*rad η M (3/4)))
      (rectRightSide (E.angle i) (center (E.angle i) η M (E.point i)) (η*M) (2*rad η M (3/4))) ω := by
  obtain ⟨w,hw,ha,_⟩ := E.suffix i
  have hc : (E.path i).IsChain T.G.Adj := by rw [List.isChain_iff_getElem]; exact E.walk i
  exact ha.crossing (fun k hk => (hc.suffix hw).getElem k hk)
    (fun v hv => h i v (hw.subset hv)) hη

/-- A drawing is only required for uncolored inputs that actually span the
long annulus. All such inputs use the same catalogue, perturbation and trial. -/
def Screens (C : Test T N) (starts : Set (Fin j → T.V)) (r R : ℝ) : Prop :=
  ∀ B : Bundle T starts r, B.Reaches R → Nonempty (DrawingFor C B)

theorem separate (hs : r ≤ N) (hR : 4*N ≤ R) (sc : Scales s L η (2*N) l)
    (hrsw : HasUniformEuclideanRSW T p s L profile)
    (screens : Screens C starts r R) :
    source T starts word r R ∩ C.good m η ⊆ free T starts word r η (2*N) := by
  rintro ω ⟨⟨B,hreach,hcol⟩, hgood⟩
  obtain ⟨G⟩ := screens B hreach
  obtain ⟨q,hpre,hq⟩ := G.cut_all hs (sc.mesh hrsw).2 hR hreach hcol
  obtain ⟨k,hk,run,hrun,serve⟩ := trial_extensions C.fit sc hrsw C.shift hgood
  have hstart (i) : box (T.pos (B.start i)) ≤ N + 2*T.dMax := by
    linarith [B.close i, T.dMax_pos]
  obtain ⟨E⟩ := serve G.place G.geometry G.turns hstart hq
  have hd := T.dMax_pos
  have hε := C.shift.1
  have hM := sc.M_pos
  have hu := mul_pos sc.pos hM
  have support := E.support G.geometry sc hε
  have hD (i) (v : T.V) (hv : v ∈ E.ext.paths i) :
      0 < (T.pos v).im ∧ r - T.dMax ≤ box (T.pos v) := by
    rcases support i v hv with hv | ⟨hy,hl,_⟩
    · exact B.domain i v ((hpre i).subset hv)
    · exact ⟨hy, by linarith⟩
  have hb (i) (v : T.V) (hv : v ∈ E.ext.paths i) :
      box (T.pos v) ≤ 2*N + η*(2*N) + T.dMax := by
    rcases support i v hv with hv | ⟨_,_,hh⟩
    · have ht := G.geometry.region _ ((hq.arm i).inside v hv)
      unfold outer at ht
      linarith
    · exact hh
  have cap (i) (v : T.V) (hv : v ∈ E.ext.paths i) (hv' : 2*N - 4*T.dMax < box (T.pos v)) :
      ‖T.pos v - E.endpoint i‖ < 2*rad η (2*N) (3/4) := by
    obtain ⟨pre,hp,he⟩ := E.ext.cut i
    rw [he] at hv
    rcases List.mem_append.mp hv with hv | hv
    · have ht := G.geometry.region v ((E.routes.arm i).inside v (hp.subset hv))
      unfold outer at ht
      linarith
    · have h₁ := (E.ext.ball i v hv).1
      have h₂ := (E.actual i).ball
      let z := foot (E.angle i) (2*N) (T.pos (record T C.F run (E.index i)).site)
      have h₃ := norm_sub_le (T.pos v - z) (E.endpoint i - z)
      rw [sub_sub_sub_cancel_right] at h₃
      dsimp only [z] at h₃
      linarith
  have hint (i) (v : T.V) (hv : v ∈ E.ext.paths i) (hne : v ≠ B.start i) :
      r < box (T.pos v) := by
    rcases support i v hv with hv | ⟨_,hl,_⟩
    · exact B.interior i v ((hpre i).subset hv) hne
    · linarith
  let P : Bundle T starts r := ⟨B.start,B.permitted,B.close,E.ext.paths,E.starts,
    fun i => (E.extended i).walk, fun i => (E.extended i).simple, hD, hint, E.ext.disjoint⟩
  exact ⟨⟨P,E.angle,E.endpoint,fun i => (E.patch i).frame,fun i => (E.actual i).face,
    fun i => (E.actual i).boundary,fun i => (E.actual i).height,E.marked,E.spaced,
    fun i => (E.actual i).suffix,hb,cap⟩, fun i => (E.extended i).color⟩

/-- This finite support uses only nonisolated sites. -/
def sites (T : PeriodicTriangulation) (M : ℝ) : Finset T.V :=
  (T.ballVertsFinset 0 (5*M/2)).filter fun v => box (T.pos v) ≤ 5*M/4

theorem sites_bound {v : T.V} (hv : v ∈ sites T M) : box (T.pos v) ≤ 5*M/4 :=
  (Finset.mem_filter.mp hv).2

theorem Landing.adjacent (E : Landing T starts r η M) (i) (v : T.V) (hv : v ∈ E.path i) :
    ∃ u, T.G.Adj v u := by
  have hl : 2 ≤ (E.path i).length := by
    obtain ⟨w,hw,_,_,hn,_⟩ := E.suffix i
    exact hn.trans hw.length_le
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hv
  cases k with
  | zero => exact ⟨_, E.walk i 0 (by omega)⟩
  | succ k => exact ⟨_, (E.walk i k hk).symm⟩

theorem Landing.support (E : Landing T starts r η M) (sc : Scales s L η M l)
    (hrsw : HasUniformEuclideanRSW T p s L profile) (i) (v : T.V) (hv : v ∈ E.path i) :
    v ∈ sites T M := by
  obtain ⟨u, hu⟩ := E.adjacent i v hv
  have hη : η*M < M/8 := by
    have h := sc.rad_small (by norm_num : (1/16 : ℝ) ≤ 1)
    simpa only [rad, Real.rpow_one] using h
  have hb : box (T.pos v) ≤ 5*M/4 := by
    linarith [E.bound i v hv, (sc.mesh hrsw).2, T.dMax_pos]
  refine Finset.mem_filter.mpr ⟨T.mem_ballVertsFinset_of_adj _ _ hu ?_, hb⟩
  rw [sub_zero]
  obtain ⟨hx,hy⟩ := max_le_iff.mp hb
  linarith [Complex.norm_le_abs_re_add_abs_im (T.pos v)]

theorem Landing.paint_congr (E : Landing T starts r η M) (sc : Scales s L η M l)
    (hrsw : HasUniformEuclideanRSW T p s L profile)
    (he : ∀ v ∈ sites T M, ω v = σ v) :
    E.Paint word ω ↔ E.Paint word σ := by
  unfold Bundle.Paint
  exact forall_congr' fun i => forall_congr' fun v => forall_congr' fun hv => by
    rw [he _ (E.support sc hrsw i v hv)]

theorem free_dep (sc : Scales s L η M l) (hrsw : HasUniformEuclideanRSW T p s L profile) :
    DependsOnFinset (free T starts word r η M) (sites T M) := by
  intro ω σ he
  exact exists_congr fun E => E.paint_congr sc hrsw he

/-! ## Encoding the actual hit on one of the three faces -/

/-- Right, top, left, each with counterclockwise tangent. -/
def angle : Fin 3 → ℝ := ![0, Real.pi / 2, Real.pi]

def axis (θ : ℝ) : ℂ := Complex.exp (-(θ * Complex.I))

def facePoint (M : ℝ) (d : Fin 3) (x : ℝ) : ℂ := turn (angle d) M ((x-1)*M)

private theorem normal_turn (θ M x : ℝ) :
    normal θ (turn θ M x) = M ∧ tangent θ (turn θ M x) = x := by
  unfold normal tangent turn
  rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  simp

theorem point_axes (d : Fin 3) (M x : ℝ) :
    normal (angle d) (facePoint M d x) = M ∧
      tangent (angle d) (facePoint M d x) = (x-1)*M :=
  normal_turn _ _ _

private theorem norm_axis (θ : ℝ) : ‖axis θ‖ = 1 := by simp [axis, Complex.norm_exp]

private theorem side_of_aligned {θ : ℝ} {z : ℂ} (ha : Aligned θ) (h : normal θ z = M)
    (hp : 0 < M) (hz : 0 < z.im) : ∃ d, axis θ = axis (angle d) := by
  let e := axis θ
  have hb : max |e.re| |e.im| = 1 := by
    simpa [e, axis, box, normal, tangent] using (ha 1).symm
  have hsq : e.re^2 + e.im^2 = 1 := by
    have he : ‖e‖^2 = 1 := by rw [show ‖e‖ = 1 from norm_axis θ]; norm_num
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at he
  have hf : e.re*z.re - e.im*z.im = M := by
    change (e*z).re = M at h
    rwa [Complex.mul_re] at h
  rcases le_total |e.re| |e.im| with hi | hr
  · rw [max_eq_right hi] at hb
    have him : e.im ^ 2 = 1 := by rw [← sq_abs, hb]; norm_num
    have hre : e.re = 0 := by nlinarith
    have hneg : e.im = -1 := by
      rcases (sq_eq_one_iff.mp him) with he | he
      · rw [he,hre] at hf; linarith
      · exact he
    have he : e = -Complex.I := by apply Complex.ext <;> simp [hre,hneg]
    refine ⟨1, he.trans ?_⟩
    simp [angle, axis, Complex.ext_iff, Complex.exp_re, Complex.exp_im]
  · rw [max_eq_left hr] at hb
    have hre : e.re ^ 2 = 1 := by rw [← sq_abs, hb]; norm_num
    have him : e.im = 0 := by nlinarith
    rcases sq_eq_one_iff.mp hre with he | he
    · have h' : e = 1 := by apply Complex.ext <;> simp [he,him]
      exact ⟨0,h'.trans (by simp [angle,axis])⟩
    · have h' : e = -1 := by apply Complex.ext <;> simp [he,him]
      exact ⟨2,h'.trans (by simp [angle,axis])⟩

theorem encode_point {θ : ℝ} {z : ℂ} (ha : Aligned θ) (h : normal θ z = M)
    (hb : box z = M) (hp : 0 < M) (hz : 0 < z.im) :
    ∃ (d : Fin 3) (x : ℝ), (axis θ = axis (angle d) ∧ z = facePoint M d x) ∧
      x ∈ Set.Icc (0 : ℝ) 2 := by
  obtain ⟨d,hd⟩ := side_of_aligned ha h hp hz
  let x := tangent θ z / M + 1
  have ht : (x-1)*M = tangent θ z := by
    unfold x; rw [add_sub_cancel_right, div_mul_cancel₀ _ hp.ne']
  have hn : axis θ ≠ 0 := norm_ne_zero_iff.mp ((norm_axis θ).symm ▸ one_ne_zero)
  refine ⟨d, x, ⟨hd, ?_⟩, ?_⟩
  · apply mul_left_cancel₀ hn
    conv => rhs; rw [hd]
    apply Complex.ext
    · exact h.trans (point_axes d M x).1.symm
    · exact ht.symm.trans (point_axes d M x).2.symm
  · have hd' : |tangent θ z| ≤ M :=
      (le_max_right _ _).trans ((ha z).ge.trans hb.le)
    have hv := abs_le.mp hd'
    constructor
    · by_contra! hneg
      nlinarith [mul_neg_of_neg_of_pos hneg hp]
    · by_contra! hbig
      nlinarith [mul_lt_mul_of_pos_right hbig hp]

def width (η : ℝ) : ℝ := η ^ (3/4 : ℝ)

theorem width_pos (hp : 0 < η) : 0 < width η := Real.rpow_pos_of_pos hp _

def witness (T : PeriodicTriangulation) {j : ℕ} (starts : Set (Fin j → T.V))
    (word : Fin j → Bool) (r η M : ℝ) (ω : T.V → Bool)
    (d : Fin j → Fin 3) (x : Fin j → ℝ) : Prop :=
  ∃ E : Landing T starts r η M, E.Paint word ω ∧
    ∀ i, axis (E.angle i) = axis (angle (d i)) ∧ E.point i = facePoint M (d i) (x i)

theorem witnesses (sc : Scales s L η M l) (h : ω ∈ free T starts word r η M) :
    ∃ d x, witness T starts word r η M ω d x ∧ ∀ i, x i ∈ Set.Icc (0 : ℝ) 2 := by
  obtain ⟨E,hE⟩ := h
  choose d x hx hh using fun i => encode_point (E.frame i) (E.face i) (E.boundary i)
    sc.M_pos (by linarith [sc.rad_pos (1/8), E.height i])
  exact ⟨d,x,⟨E,hE,hx⟩,hh⟩

abbrev Index (j : ℕ) (η : ℝ) := Grid j 3 (width η)

def grid (T : PeriodicTriangulation) {j : ℕ} (starts : Set (Fin j → T.V))
    (word : Fin j → Bool) (r η M : ℝ) (u : Index j η) :=
  gridLanding (w := width η) (witness T starts word r η M) u

theorem free_eq_union (sc : Scales s L η M l) :
    free T starts word r η M = ⋃ u : Index j η, grid T starts word r η M u := by
  refine Set.Subset.antisymm (ArmSeparation.grid_cover (width_pos sc.pos)
    (witness T starts word r η M) fun _ h => witnesses sc h) ?_
  intro ω hω
  obtain ⟨u,_,⟨E,hE,_⟩,_⟩ := Set.mem_iUnion.mp hω
  exact ⟨E,hE⟩

theorem grid_dep (sc : Scales s L η M l) (hrsw : HasUniformEuclideanRSW T p s L profile)
    (u : Index j η) : DependsOnFinset (grid T starts word r η M u) (sites T M) := by
  intro ω σ he
  exact exists_congr fun x => and_congr
    (exists_congr fun E => and_congr (E.paint_congr sc hrsw he) Iff.rfl) Iff.rfl

/-- The fixed landing sequence also has a finite support, even when its
separation parameter was chosen independently of the sweep scales. -/
theorem grid_finite (u : Index j η) :
    DependsOnFinset (grid T starts word r η M u)
      (T.ballVertsFinset 0 (2*(M + η*M + T.dMax))) := by
  intro ω σ he
  have eq (E : Landing T starts r η M) : E.Paint word ω ↔ E.Paint word σ := by
    unfold Bundle.Paint
    refine forall_congr' fun i => forall_congr' fun v => forall_congr' fun hv => ?_
    obtain ⟨w,hw⟩ := E.adjacent i v hv
    have hm := max_le_iff.mp (E.bound i v hv)
    have hb : ‖T.pos v - 0‖ ≤ 2*(M + η*M + T.dMax) := by
      rw [sub_zero]
      linarith [Complex.norm_le_abs_re_add_abs_im (T.pos v)]
    rw [he v (T.mem_ballVertsFinset_of_adj _ _ hw hb)]
  exact exists_congr fun _ => and_congr
    (exists_congr fun E => and_congr (eq E) Iff.rfl) Iff.rfl

/-! ## Rounding, separation and crossing the enlarged boxes -/

def rounded (M : ℝ) (u : Index j η) (i : Fin j) : ℂ :=
  facePoint M (u i).1 (ArmSeparation.center (width η) (u i).2)

def OnGrid (E : Landing T starts r η M) (u : Index j η) : Prop :=
  ∃ x : Fin j → ℝ,
    (∀ i, axis (E.angle i) = axis (angle (u i).1) ∧ E.point i = facePoint M (u i).1 (x i)) ∧
    ∀ i, x i ∈ Set.Icc (0 : ℝ) 2 ∧
      |x i - ArmSeparation.center (width η) (u i).2| ≤ width η / 4

variable {E : Landing T starts r η M} {u : Index j η}

theorem grid_iff :
    ω ∈ grid T starts word r η M u ↔ ∃ E : Landing T starts r η M, E.Paint word ω ∧ OnGrid E u := by
  constructor
  · rintro ⟨x,⟨E,hE,hx⟩,hd⟩
    exact ⟨E,hE,x,hx,hd⟩
  · rintro ⟨E,hE,x,hx,hd⟩
    exact ⟨x,⟨E,hE,hx⟩,hd⟩

theorem OnGrid.near (h : OnGrid E u) (hp : 0 < M) (i : Fin j) :
    ‖E.point i - rounded M u i‖ ≤ rad η M (3/4) / 4 := by
  obtain ⟨x,hx,hd⟩ := h
  rw [(hx i).2]
  apply (coord_bounds (angle (u i).1) _).2.2.trans
  unfold rounded
  rw [normal_sub, tangent_sub, (point_axes _ _ _).1, (point_axes _ _ _).1,
    (point_axes _ _ _).2, (point_axes _ _ _).2, sub_self, abs_zero, zero_add,
    ← sub_mul, sub_sub_sub_cancel_right, abs_mul, abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_right (hd i).2 hp.le).trans_eq
    (by unfold rad width; ring)

theorem OnGrid.axes (h : OnGrid E u) (i : Fin j) (z : ℂ) :
    normal (E.angle i) z = normal (angle (u i).1) z ∧
    tangent (E.angle i) z = tangent (angle (u i).1) z := by
  obtain ⟨_,hx,_⟩ := h
  have he := (hx i).1
  unfold axis at he
  simp only [normal, tangent, he, and_self]

/-- The same list witnesses a crossing of the grid box of width 3w.
In particular no new colors are queried when passing to the grid. -/
theorem OnGrid.crossing (h : OnGrid E u) (hp : 0 < M) (hη : 0 ≤ η*M)
    (hcol : E.Paint word ω) (i : Fin j) :
    let θ := angle (u i).1
    let z := center θ η M (rounded M u i)
    HasColorCrossing T (word i) (rotatedRect θ z (η*M) (3*rad η M (3/4)))
      (rectLeftSide θ z (η*M) (3*rad η M (3/4)))
      (rectRightSide θ z (η*M) (3*rad η M (3/4))) ω := by
  intro θ z
  let y := center (E.angle i) η M (E.point i)
  have rel (p : ℂ) :
      normal θ (p-z) = normal (E.angle i) (p-y) ∧
      (|tangent (E.angle i) (p-y)| ≤ 2*rad η M (3/4) / 2 →
        |tangent θ (p-z)| ≤ 3*rad η M (3/4) / 2) := by
    have hδ := (coord_bounds θ (E.point i - rounded M u i)).2.1.trans (h.near hp i)
    rw [tangent_sub,abs_le] at hδ
    unfold y z
    rw [normal_sub,normal_sub,tangent_sub,tangent_sub,(center_coord _ _ _ _).1,
      (center_coord _ _ _ _).1,(center_coord _ _ _ _).2,(center_coord _ _ _ _).2,
      (h.axes i p).1, (h.axes i p).2, (h.axes i (E.point i)).2]
    refine ⟨rfl, ?_⟩
    intro hh
    rw [abs_le] at hh ⊢
    change -(rad η M (3/4) / 4) ≤ tangent (angle (u i).1) (E.point i) -
      tangent (angle (u i).1) (rounded M u i) ∧ _ at hδ
    dsimp only [θ] at *
    constructor <;> linarith
  obtain ⟨l,hlen,hw,hc,hi,⟨v,hv,hL⟩,w,hw',hR⟩ := E.crossing hcol hη i
  exact ⟨l,hlen,hw,hc,fun k hk hk' =>
    ⟨(congrArg abs (rel _).1).le.trans (hi k hk hk').1, (rel _).2 (hi k hk hk').2⟩,
    ⟨v,hv,(rel _).1.trans hL.1,(rel _).2 hL.2⟩,
    w,hw',(rel _).1.trans hR.1,(rel _).2 hR.2⟩

/-- Deterministic constraints on any usable grid sequence. -/
structure Admissible (M : ℝ) (u : Index j η) : Prop where
  spaced : ∀ i k, i ≠ k → rad η M (1/2) / 2 < ‖rounded M u i - rounded M u k‖
  marked : ∀ i k, rad η M (1/8) / 2 < ‖rounded M u i - mark M k‖
  height : ∀ i, rad η M (1/8) / 4 < (rounded M u i).im

theorem OnGrid.admissible (h : OnGrid E u) (sc : Scales s L η M l) : Admissible M u := by
  have hgap := rad_gap sc (by norm_num : (1/2 : ℝ) + 1/32 ≤ 3/4)
  have hm := rad_gap sc (by norm_num : (1/8 : ℝ) + 1/32 ≤ 3/4)
  have hp := sc.rad_pos (3/4)
  have ht := h.near sc.M_pos
  constructor
  · intro i k hik
    have h₁ := norm_add_le (E.point i - rounded M u i) (rounded M u i - rounded M u k)
    have h₂ := norm_add_le (E.point i - rounded M u k) (rounded M u k - E.point k)
    rw [sub_add_sub_cancel] at h₁
    rw [sub_add_sub_cancel, norm_sub_rev (rounded M u k) (E.point k)] at h₂
    linarith [E.spaced i k hik, ht i, ht k]
  · intro i k
    have he := norm_add_le (E.point i - rounded M u i) (rounded M u i - mark M k)
    rw [sub_add_sub_cancel] at he
    linarith [ht i, E.marked i k]
  · intro i
    have hi := abs_le.mp ((Complex.abs_im_le_norm _).trans (ht i))
    rw [Complex.sub_im] at hi
    linarith [E.height i]

theorem grid_empty (h : ¬Admissible M u) (sc : Scales s L η M l) :
    grid T starts word r η M u = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro ω hω
  obtain ⟨E,_,he⟩ := grid_iff.mp hω
  exact h (he.admissible sc)

theorem OnGrid.cap (h : OnGrid E u) (hp : 0 < M) (i : Fin j)
    (v : T.V) (hv : v ∈ E.path i) (ho : M - 4*T.dMax < box (T.pos v)) :
    ‖T.pos v - rounded M u i‖ < 9*rad η M (3/4)/4 := by
  have ht := norm_add_le (T.pos v - E.point i) (E.point i - rounded M u i)
  rw [sub_add_sub_cancel] at ht
  linarith [E.cap i v hv ho, h.near hp i]

/-! ## Local monotonicity for the first extension -/

/-- The set used for an extra crossing of color c may meet the existing
paths in this strip, provided it misses the caps of the other color. -/
def Clear (T : PeriodicTriangulation) (word : Fin j → Bool) (M : ℝ) (u : Index j η)
    (c : Bool) (P : Finset T.V) : Prop :=
  ∀ v ∈ P, M - 4*T.dMax < box (T.pos v) ∧
    ∀ i, word i ≠ c → 9*rad η M (3/4)/4 ≤ ‖T.pos v - rounded M u i‖

variable {c : Bool} {P : Finset T.V}

theorem Clear.preserve (h : Clear T word M u c P) (hp : 0 < M) (ξ : T.V → Bool)
    (he : ∀ v, ω v = c → σ v = c)
    (hω : ω ∈ sectionOn P ξ (grid T starts word r η M u)) :
    σ ∈ sectionOn P ξ (grid T starts word r η M u) := by
  obtain ⟨E,hE,hg⟩ := grid_iff.mp hω
  refine grid_iff.mpr ⟨E,?_,hg⟩
  intro i v hv
  have hk := hE i v hv
  change (if v ∈ P then ω v else ξ v) = word i at hk
  change (if v ∈ P then σ v else ξ v) = word i
  by_cases hv' : v ∈ P
  · have hcol : word i = c := by
      by_contra hn
      exact ((hg.cap hp i v hv (h v hv').1).not_ge ((h v hv').2 i hn))
    rw [ite_eq_left hv', hcol] at hk ⊢
    exact he v hk
  · rw [ite_eq_right hv'] at hk ⊢
    exact hk

theorem Clear.upper (h : Clear T word M u true P) (hp : 0 < M) (ξ : T.V → Bool) :
    IsUpperSet (sectionOn P ξ (grid T starts word r η M u)) := by
  intro ω σ he
  apply h.preserve hp ξ
  intro v hv
  exact Bool.eq_true_of_true_le (hv ▸ he v : true ≤ σ v)

theorem Clear.lower (h : Clear T word M u false P) (hp : 0 < M) (ξ : T.V → Bool) :
    IsLowerSet (sectionOn P ξ (grid T starts word r η M u)) := by
  intro ω σ he
  apply h.preserve hp ξ
  intro v hv
  have hh := he v
  rw [hv] at hh
  cases e : σ v with
  | false => rfl
  | true => rw [e] at hh; cases Bool.le_iff_imp.mp hh rfl

end

end PercolationRSW.SweepPass
