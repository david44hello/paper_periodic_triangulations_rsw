-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.TurningPrior

@[expose] public section

/-!
# Growing a bare landing at both ends

Pay for guards at the two old endpoints and for two radial crossings
in the same narrow sector per arm. Both crossings fit in the straight
lanes of the old chart. Local Harris therefore charges a fixed factor
per arm, independent of the span and of any sweep tolerance.
-/

namespace PercolationRSW.Annular.Turn

open MeasureTheory RadialArm PeriodicTriangulation
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {j : ℕ} {φ α ε r R a b t u s q δ : ℝ}
  {x : ℂ} {H : Set ℂ} {I : Fin j → AngleArc} {U : Ends j} {i : Fin j}
  {ω : T.V → Bool} {word : Fin j → Bool} {S L : Set T.V} {v : T.V}

namespace Grow

/-- The end vertices of the radial crossing have the same precision as
the old landing. Keep the exact finite support for the Harris step. -/
structure Radial (T : PeriodicTriangulation) (ω : T.V → Bool) (φ : ℝ) (H : Set ℂ)
    (x : ℂ) (U : Ends j) (ε t u : ℝ) (word : Fin j → Bool) (i : Fin j)
    (S : Set T.V) : Prop where
  cross : CrossingSet T ω H x (word i) t u S
  inside : ∀ v ∈ S, v ∈ sites T ((apertures φ H x U ε).area i) x t u
  near : Close T S (U.axis i) x ε t
  far : Close T S (U.axis i) x ε u

theorem radial_of_event (ht : 0 < t) (hu : t + T.dMax ≤ u) (he : 0 < ε) (hm : T.dMax ≤ ε*t)
    (h : ω ∈ event T ((apertures φ H x U ε).area i) (word i) x t u) :
    ∃ S, Radial T ω φ H x U ε t u word i S := by
  obtain ⟨l,n,hl,hs,hf⟩ := witness h
  have col := hl.choose_spec.2.2.1
  have mem (z) (hz : z ∈ l) : z ∈ collar T x t u :=
    ArmLanding.mem_annulus_of_arm (isArmInWithDefects_empty_iff.mpr hl) hu hz
  have hn : l[0] ∈ l := List.getElem_mem _
  have ho : l[l.length-1] ∈ l := List.getElem_mem _
  refine ⟨{v | v ∈ l},⟨Linked.list hl.choose_spec.2.1,fun v hv => (col v hv).1,
    fun v hv => (col v hv).2.1,⟨_,hn,hs⟩,⟨_,ho,hf⟩⟩,
    fun v hv => Finset.mem_filter.mpr ⟨mem v hv,(col v hv).2⟩,?_,?_⟩
  · refine ⟨_,hn,near_ray (i := i) ht he (col _ hn).2 ?_⟩
    rw [abs_le]
    constructor <;> linarith [(mem_collar (mem _ hn)).1, T.dMax_pos]
  · have htu : t ≤ u := by linarith [T.dMax_pos]
    refine ⟨_,ho,near_ray (i := i) (ht.trans_le htu) he (col _ ho).2 ?_⟩
    rw [abs_le]
    constructor <;> linarith [(mem_collar (mem _ ho)).2, T.dMax_pos,
      mul_le_mul_of_nonneg_left htu he.le]

theorem Radial.hit_inner (h : Radial T ω φ H x U ε t u word i S)
    (ht : 0 < t) (hu : 2*t ≤ u) (he : 0 < ε) (hs : ε ≤ 1/128)
    (hg : Guard T L (U.axis i) x ε t) : ∃ v ∈ S, v ∈ L := by
  apply h.near.hit h.cross.linked he ht hg
  obtain ⟨v,hv,hd⟩ := h.cross.far
  have htri := norm_add_le (T.pos v-rayFoot (U.axis i) x t) (rayFoot (U.axis i) x t-x)
  rw [sub_add_sub_cancel,norm_rayFoot _ _ ht.le] at htri
  exact ⟨v,hv,by linarith [mul_le_mul_of_nonneg_right hs ht.le]⟩

theorem Radial.hit_outer (h : Radial T ω φ H x U ε t u word i S)
    (ht : 0 < t) (hu : 2*t ≤ u) (he : 0 < ε) (hs : ε ≤ 1/128)
    (hg : Guard T L (U.axis i) x ε u) : ∃ v ∈ S, v ∈ L := by
  have hp : 0 < u := by linarith
  apply h.far.hit h.cross.linked he hp hg
  obtain ⟨v,hv,hd⟩ := h.cross.near
  have htri := norm_add_le (rayFoot (U.axis i) x u-T.pos v) (T.pos v-x)
  rw [sub_add_sub_cancel,norm_rayFoot _ _ hp.le,norm_sub_rev _ (T.pos v)] at htri
  exact ⟨v,hv,by linarith [mul_le_mul_of_nonneg_right hs hp.le]⟩

theorem crossing_cost (g : Chart φ H x α I U) (he : 0 < ε) (hw : 2*ε ≤ α)
    (ht : 0 < t) (hu : t ≤ u) (hu' : u ≤ 6*t)
    (h : Rates T ε δ q s) (hq : 0 < q) (hs : δ ≤ 1/128) (hst : s ≤ t) :
    Bound halfParam (word i) (event T ((apertures φ H x U ε).area i) (word i) x t u) q := by
  obtain ⟨J,g',_⟩ := g.shrink he hw
  apply radial_bound hu hq.le
  simpa only [Nat.zero_add,pow_one,critMeasure] using single_prior (i := i) (word := word) g' ht hst
    hs h 0 hu (by simpa only [Nat.zero_add,pow_one] using hu')

/-- The old bare parameters are a,b and the new ones are r,R.
Thus the inner landing radius changes from 6a to 6r. -/
structure Span (T : PeriodicTriangulation) (ε r R a b : ℝ) : Prop where
  pos : 0 < r
  left : 2*r ≤ a
  left' : a ≤ 6*r
  far : 256*a ≤ 6*b
  right : 2*b ≤ R
  right' : R ≤ 6*b
  mesh : T.dMax ≤ ε*r
  prec : 0 < ε
  small : ε ≤ 1/128

variable (p : Span T ε r R a b) (g : Chart φ H x α I U)

theorem Span.ends (p : Span T ε r R a b) (g : Chart φ H x α I U) (hw : ε ≤ α/128) :
    AtEnds φ H x α α ε I I I U U U a b :=
  ⟨⟨⟨g,g⟩,⟨g,g⟩,by linarith [p.pos,p.left],p.far⟩,g,p.prec,p.small,hw⟩

theorem Span.outer (p : Span T ε r R a b) : r ≤ b := by
  linarith [p.pos,p.left,p.far]

theorem Span.mesh_le (p : Span T ε r R a b) : T.dMax ≤ r/128 := by
  linarith [p.mesh,mul_le_mul_of_nonneg_right p.small p.pos.le]

private theorem widen (h : v ∈ T.annulusVertsFinset x t u) (hl : a ≤ t) (hu : u ≤ b) :
    v ∈ T.annulusVertsFinset x a b := by
  have sub := collar_subset (T := T) (x := x) (r := t+T.dMax) (R := u-T.dMax)
    (a := a+T.dMax) (b := b-T.dMax) (by linarith) (by linarith)
  simp only [collar,add_sub_cancel_right,sub_add_cancel] at sub
  exact sub h

theorem sites_lane (g : Chart φ H x α I U) (he : 0 < ε) (hw : 2*ε ≤ α)
    (h : v ∈ sites T ((apertures φ H x U ε).area i) x t u)
    (hl : 3*a/4 ≤ t-T.dMax) (hu : u+T.dMax ≤ 17*a/2) :
    v ∈ lane T φ H x I I a i := by
  obtain ⟨_,_,hsub⟩ := g.shrink he hw
  obtain ⟨hc,hv⟩ := Finset.mem_filter.mp h
  refine Finset.mem_filter.mpr ⟨widen hc hl hu,?_⟩
  simpa only [zone,Set.mem_ofPred_eq,RadialArm.ArcTubes.window,RadialArm.ArcTubes.blend_const]
    using (g.area i _).mp (hsub i hv)

include p g in
theorem left_sites (hw : ε ≤ α/128)
    (h : v ∈ sites T ((apertures φ H x U ε).area i) x (6*r) (6*a)) :
    v ∈ support T φ H x I I I a b i := by
  refine Finset.mem_union_left _ (sites_lane g p.prec (by linarith [p.prec]) h ?_ ?_)
  · linarith [p.mesh_le,p.pos,p.left']
  · linarith [p.mesh_le,p.pos,p.left]

include p g in
theorem right_sites (hw : ε ≤ α/128)
    (h : v ∈ sites T ((apertures φ H x U ε).area i) x b R) :
    v ∈ support T φ H x I I I a b i := by
  refine Finset.mem_union_right _ (sites_lane g p.prec (by linarith [p.prec]) h ?_ ?_)
  · linarith [p.mesh_le,p.pos,p.outer]
  · linarith [p.mesh_le,p.pos,p.outer,p.right']

private theorem site_info (g : Chart φ H x α I U) (he : 0 < ε) (hw : 2*ε ≤ α)
    (hr : 0 < r) (hR : 0 < R) (hl : 4*r ≤ t-T.dMax) (hu : u+T.dMax ≤ 5*R/4)
    (h : v ∈ sites T ((apertures φ H x U ε).area i) x t u) :
    v ∈ band T x (6*r) R ∧ T.pos v ∈ U.area i ∧
      4*r ≤ ‖T.pos v-x‖ ∧ ‖T.pos v-x‖ ≤ 5*R/4 := by
  obtain ⟨_,_,hsub⟩ := g.shrink he hw
  obtain ⟨hc,hv⟩ := Finset.mem_filter.mp h
  obtain ⟨h₁,h₂⟩ := mem_collar (T := T) (x := x) (r := t) (R := u) hc
  exact ⟨widen hc (by linarith only [hr,hl]) (by linarith only [hR,hu]),
    hsub i hv,hl.trans h₁,h₂.le.trans hu⟩

variable {M P Q : Fin j → Set T.V}

include p g in
/-- Join both narrow crossings to the guarded old witnesses. Only the
old sets may leave the sectors, and only in the old middle region. -/
theorem join (hw : ε ≤ α/128) (h : Central T ω H x word U ε a b M)
    (hp : ∀ i, Radial T ω φ H x U ε (6*r) (6*a) word i (P i))
    (hq : ∀ i, Radial T ω φ H x U ε b R word i (Q i)) :
    Bare T ω H x word U ε r R (total P M Q) := by
  have hr := p.pos
  have hl := p.left
  have hf := p.far
  have hu := p.right
  have hm := p.mesh_le
  have hb : 0 < b := hr.trans_le p.outer
  have hR : 0 < R := by linarith
  have hα : 2*ε ≤ α := by linarith [p.prec]
  have f := (p.ends g hw).toConnect
  have cross (i) : CrossingSet T ω H x (word i) (6*r) R (total P M Q i) := by
    have h₁ := (hp i).hit_outer (by positivity) (by linarith) p.prec p.small (h.1.inner i)
    obtain ⟨v,hv,hv'⟩ := (hq i).hit_inner hb hu p.prec p.small (h.1.outer i)
    exact ((hp i).cross.append (h.1.cross i) h₁).append (hq i).cross ⟨v,Or.inr hv',hv⟩
  have parts (i) (v) (hv : v ∈ total P M Q i) :
      v ∈ M i ∨ (v ∈ support T φ H x I I I a b i ∧ v ∈ band T x (6*r) R ∧
        T.pos v ∈ U.area i ∧ 4*r ≤ ‖T.pos v-x‖ ∧ ‖T.pos v-x‖ ≤ 5*R/4) := by
    rcases hv with (hv|hv)|hv
    · have h' := (hp i).inside v hv
      exact Or.inr ⟨left_sites p g hw h',
        site_info g p.prec hα hr hR (by linarith) (by linarith) h'⟩
    · exact Or.inl hv
    · have h' := (hq i).inside v hv
      exact Or.inr ⟨right_sites p g hw h',
        site_info g p.prec hα hr hR (by linarith) (by linarith) h'⟩
  refine ⟨cross,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i k hik
    refine Set.disjoint_left.mpr fun v hv hw' => ?_
    rcases parts i v hv with hi|hi <;> rcases parts k v hw' with hk|hk
    · exact Set.disjoint_left.mp (h.1.disjoint hik) hi hk
    · exact hik (only f h hi hk.1)
    · exact hik (only f h hk hi.1).symm
    · exact Finset.disjoint_left.mp (disjoint f hik) hi.1 hk.1
  · intro i v hv
    rcases parts i v hv with h'|h'
    · exact widen (h.1.support i v h') (by linarith) (by linarith)
    · exact h'.2.1
  · intro i v hv
    rcases parts i v hv with h'|h'
    · obtain ⟨h₁,h₂⟩ := h.2 i v h'
      constructor <;> linarith
    · exact h'.2.2.2
  · intro i v hv hd
    rcases parts i v hv with h'|h'
    · exact h.1.first i v h' (by linarith)
    · exact h'.2.2.1
  · intro i v hv hd
    rcases parts i v hv with h'|h'
    · exact h.1.last i v h' (by linarith)
    · exact h'.2.2.1
  · intro i
    obtain ⟨v,hv,hd⟩ := (hp i).near
    exact ⟨v,Or.inl (Or.inl hv),hd⟩
  · intro i
    obtain ⟨v,hv,hd⟩ := (hq i).far
    exact ⟨v,Or.inr hv,hd⟩

include p g in
/-- A local Harris certificate for the extension, with two crossings
and two guards per arm. -/
theorem corridors {d m : ℝ} (hw : ε ≤ α/128)
    (h : Rates T ε δ q s) (hq : 0 < q) (hs : δ ≤ 1/128) (hr : s ≤ r)
    (cost : GuardPrice T ε d m) (hd : 0 < d) (hm : m ≤ r) (word : Fin j → Bool) :
    ∃ e : ArmSeparation.Corridors T (bare T H x word U ε a b)
        (bare T H x word U ε r R),
      ((q*q)*(d*d))^j ≤ T.critMeasure.real e.black * T.critMeasure.real e.white := by
  have hp := p.pos
  have ha := p.left
  have hb := p.outer
  have hu := p.right
  have ht := p.mesh_le
  have hα : 2*ε ≤ α := by linarith [p.prec]
  have f := p.ends g hw
  let W := apertures φ H x U ε
  let E := fun i => event T (W.area i) (word i) x (6*r) (6*a)
  let F := fun i => event T (W.area i) (word i) x b R
  let Z := guards T U x word ε a b
  have bound (i) : Bound halfParam (word i) ((E i ∩ F i) ∩ Z i) ((q*q)*(d*d)) := by
    have hl : Bound halfParam (word i) (E i) q :=
      crossing_cost g p.prec hα (by positivity) (by linarith) (by linarith [p.left'])
        h hq hs (by linarith)
    have hr' : Bound halfParam (word i) (F i) q :=
      crossing_cost g p.prec hα (hp.trans_le hb) (by linarith) p.right' h hq hs (hr.trans hb)
    exact (hl.inter hr').inter ((cost (by linarith : m ≤ 6*a) x _ _).inter
      (cost (hm.trans hb) x _ _))
  refine combine (p := fun i => (E i ∩ F i) ∩ Z i) (by positivity) bound ?_
    (disjoint f.toConnect) ⟨_,bare_dep⟩ (bare_stable f.toConnect) ?_
  · intro i ω σ he
    refine and_congr (and_congr ?_ ?_) (guard_dep f i ω σ he)
    · exact RadialArm.depends (by linarith : 6*r ≤ 6*a) ω σ fun v hv =>
        he v (left_sites p g hw hv)
    · exact RadialArm.depends (by linarith : b ≤ R) ω σ fun v hv =>
        he v (right_sites p g hw hv)
  · rintro ω ⟨hbare,hE⟩
    obtain ⟨M,hM⟩ := add_guards f (word := word) (show
      ω ∈ bare T H x word U ε a b ∩ (⋂ i, Z i) from
        ⟨hbare,Set.mem_iInter.mpr fun i => (Set.mem_iInter.mp hE i).2⟩)
    have hl : T.dMax ≤ ε*(6*r) := by linarith [p.mesh,mul_pos p.prec hp]
    have hr' := p.mesh.trans (mul_le_mul_of_nonneg_left hb p.prec.le)
    choose P hP using fun i => radial_of_event (i := i) (word := word) (by positivity)
      (by linarith : 6*r + T.dMax ≤ 6*a) p.prec hl (Set.mem_iInter.mp hE i).1.1
    choose Q hQ using fun i => radial_of_event (i := i) (word := word) (hp.trans_le hb)
      (by linarith : b + T.dMax ≤ R) p.prec hr' (Set.mem_iInter.mp hE i).1.2
    exact ⟨_,join p g hw hM hP hQ⟩

end Grow

/-- For a fixed approach precision, a common scale and a per-arm price
work for every admissible chart width and word length. The two growth
factors can be chosen independently in [2,6]. The inputs a,b and r,R
here are full annulus radii. -/
theorem bare_grow_uniform (br : BollobasRiordanLR T) (he : 0 < ε)
    (hs : ε ≤ 1/128) :
    ∃ s K : ℝ, 1 ≤ s ∧ 1 ≤ K ∧
      ∀ {α : ℝ}, ε ≤ α/128 →
      ∀ {j : ℕ} {φ : ℝ} {H : Set ℂ} {x : ℂ} {I : Fin j → AngleArc} {U : Ends j},
        Chart φ H x α I U → ∀ (word : Fin j → Bool) (r R a b : ℝ),
          s ≤ r → 2*r ≤ a → a ≤ 6*r → 256*a ≤ b → 2*b ≤ R → R ≤ 6*b →
          T.critMeasure.real (bare T H x word U ε a (b/6)) ≤
            K^j * T.critMeasure.real (bare T H x word U ε r (R/6)) := by
  let δ := ε/128
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/128 := by unfold δ; linarith
  obtain ⟨q,s,hq,hs₀,hcost⟩ := rates br hd hd' (le_refl (ε/128))
  obtain ⟨d,m,hg,hguard⟩ := guard_price br he
  let c := (q*q)*(d*d)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨max s (max m (T.dMax/ε)),max 1 c⁻¹,hs₀.trans (le_max_left _ _),
    le_max_left _ _,?_⟩
  intro α hw j φ H x I U g word r R a b hr hl hl' hf hu hu'
  simp only [max_le_iff] at hr
  obtain ⟨hr,hm,ht⟩ := hr
  have hp : 0 < r := zero_lt_one.trans_le (hs₀.trans hr)
  have hmesh : T.dMax ≤ ε*r := by rw [mul_comm]; exact (div_le_iff₀ he).mp ht
  have p : Grow.Span T ε r (R/6) a (b/6) :=
    ⟨hp,hl,hl',by linarith,by linarith,by linarith,hmesh,he,hs⟩
  obtain ⟨e,h⟩ := Grow.corridors p g hw hcost hq hd' hr hguard hg hm word
  apply e.cost halfParam (by positivity)
  have hK : 1 ≤ (max 1 c⁻¹)^j * c^j := by
    rw [← mul_pow]
    apply one_le_pow₀
    exact (inv_mul_cancel₀ hc.ne').symm.le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hc.le)
  exact hK.trans (mul_le_mul_of_nonneg_left h (by positivity))

/-- The one-step price for simultaneous factor-four growth. -/
theorem bare_grow (br : BollobasRiordanLR T) (he : 0 < ε)
    (hs : ε ≤ 1/128) (hw : ε ≤ α/128) (j : ℕ) :
    ∃ s K : ℝ, 1 ≤ s ∧ 1 ≤ K ∧
      ∀ {φ : ℝ} {H : Set ℂ} {x : ℂ} {I : Fin j → AngleArc} {U : Ends j},
        Chart φ H x α I U → ∀ (word : Fin j → Bool) (r R : ℝ),
          s ≤ r → 256*(4*r) ≤ R/4 →
          T.critMeasure.real (bare T H x word U ε (4*r) ((R/4)/6)) ≤
            K * T.critMeasure.real (bare T H x word U ε r (R/6)) := by
  obtain ⟨s,K,h₁,h₂,h⟩ := bare_grow_uniform br he hs
  refine ⟨s,K^j,h₁,one_le_pow₀ h₂,?_⟩
  intro φ H x I U g word r R hr hR
  exact h hw g word r R (4*r) (R/4) hr (by linarith) (by linarith) hR
    (by linarith) (by linarith)

/-- Simultaneous growth by 4^i costs at most K^i. It suffices to check
the aspect ratio at the shortest annulus. -/
theorem bare_grow_iterate (br : BollobasRiordanLR T) (he : 0 < ε)
    (hs : ε ≤ 1/128) (hw : ε ≤ α/128) (j : ℕ) :
    ∃ s K : ℝ, 1 ≤ s ∧ 1 ≤ K ∧
      ∀ {φ : ℝ} {H : Set ℂ} {x : ℂ} {I : Fin j → AngleArc} {U : Ends j},
        Chart φ H x α I U → ∀ (word : Fin j → Bool) (i : ℕ) (r R : ℝ),
          s ≤ r → 256*(4^i*r) ≤ R/4^i →
          T.critMeasure.real (bare T H x word U ε (4^i*r) ((R/4^i)/6)) ≤
            K^i * T.critMeasure.real (bare T H x word U ε r (R/6)) := by
  obtain ⟨s,K,h₁,h₂,h⟩ := bare_grow br he hs hw j
  refine ⟨s,K,h₁,h₂,?_⟩
  intro φ H x I U g word i r R hr hR
  have hp : 0 < r := zero_lt_one.trans_le (h₁.trans hr)
  induction i with
  | zero => simp
  | succ i ih =>
    have hi : 4^(i+1)*r = 4*(4^i*r) := by rw [pow_succ',mul_assoc]
    have ho : R/4^(i+1) = R/4^i/4 := by rw [pow_succ,div_div]
    rw [hi,ho] at hR ⊢
    have hr' : s ≤ 4^i*r :=
      hr.trans (le_mul_of_one_le_left hp.le (one_le_pow₀ (by norm_num)))
    refine (h g word _ _ hr' hR).trans ?_
    rw [pow_succ' K,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih (by linarith)) (zero_le_one.trans h₂)

end

end PercolationRSW.Annular.Turn
