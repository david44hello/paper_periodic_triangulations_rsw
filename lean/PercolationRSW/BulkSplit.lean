-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.SlabSplitSquare

@[expose] public section

/-!
# The region between two disjoint crossings of the infinite strip

The sides facing one another form an open cover of the strip. To prove
their intersection connected, deform one joining path into another and
apply Poincaré–Miranda to two differences of distances.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Square.BulkSplit

open Set Metric SlabSplit

abbrev Strip := ℝ × unitInterval

private def clip : ℝ → unitInterval := projIcc 0 1 zero_le_one

private theorem clip_cont : Continuous clip := continuous_projIcc

private theorem deformation {x y : Strip} (p q : Path x y) :
    ∃ H : ℝ × ℝ → Strip, Continuous H ∧
      (∀ t, H (0,t) = x) ∧ (∀ t, H (1,t) = y) ∧
      (∀ s, H (s,0) = p (clip s)) ∧ (∀ s, H (s,1) = q (clip s)) := by
  let H : ℝ × ℝ → Strip := fun z =>
    ((1-z.2)*(p (clip z.1)).1 + z.2*(q (clip z.1)).1,
      clip ((1-z.2)*(p (clip z.1)).2.val + z.2*(q (clip z.1)).2.val))
  have c := clip_cont
  have c₀ : clip 0 = 0 := projIcc_left zero_le_one
  have c₁ : clip 1 = 1 := projIcc_right zero_le_one
  have cv (a : unitInterval) : clip a.val = a := projIcc_val _ a
  have eq (a t : ℝ) : (1-t)*a + t*a = a := by ring
  refine ⟨H,by unfold H; fun_prop,?_,?_,?_,?_⟩ <;> intro s <;>
    simp [H,c₀,c₁,eq,cv]

/-- Two path-connected open sets covering the strip have preconnected
intersection. Nonempty complements suffice for the distance functions. -/
theorem inter_preconnected {U V : Set Strip}
    (uo : IsOpen U) (vo : IsOpen V) (uc : IsPathConnected U) (vc : IsPathConnected V)
    (un : Uᶜ.Nonempty) (vn : Vᶜ.Nonempty) (cover : ∀ z, z ∈ U ∨ z ∈ V) :
    IsPreconnected (U ∩ V) := by
  rintro A B ha hb hsub ⟨x,hx,hxa⟩ ⟨y,hy,hyb⟩
  obtain ⟨p,hp⟩ := uc.joinedIn x hx.1 y hy.1
  obtain ⟨q,hq⟩ := vc.joinedIn x hx.2 y hy.2
  obtain ⟨H,hH,hl,hr,hd,hu⟩ := deformation p q
  let S := (U ∩ V) ∩ A
  let T := (U ∩ V) ∩ B
  have sx : x ∈ S := ⟨hx,hxa⟩
  have ty : y ∈ T := ⟨hy,hyb⟩
  let f := fun z => infDist (H z) S - infDist (H z) T
  -- Weight by the homotopy parameter. A zero at an endpoint already
  -- lies on the corresponding joining path, and hence in its open set.
  let g := fun z => infDist (H z) Uᶜ * (1-z.2) - infDist (H z) Vᶜ * z.2
  have c (W : Set Strip) : Continuous (fun z => infDist (H z) W) :=
    (continuous_infDist_pt W).comp hH
  have cf : Continuous f := (c S).sub (c T)
  have cg : Continuous g := ((c Uᶜ).mul (continuous_const.sub continuous_snd)).sub
    ((c Vᶜ).mul continuous_snd)
  obtain ⟨z,hz,hf,hg⟩ := poincare_miranda_2d f (-g) cf.continuousOn cg.neg.continuousOn
    (fun t _ => by
      unfold f
      rw [hl,infDist_zero_of_mem sx]
      exact sub_nonpos.mpr infDist_nonneg)
    (fun t _ => by
      unfold f
      rw [hr,infDist_zero_of_mem ty]
      exact sub_nonneg.mpr infDist_nonneg)
    (fun s _ => neg_nonpos.mpr (by simpa [g] using
      (infDist_nonneg : 0 ≤ infDist (H (s,0)) Uᶜ)))
    (fun s _ => neg_nonneg.mpr (by simpa [g] using
      (infDist_nonneg : 0 ≤ infDist (H (s,1)) Vᶜ)))
  have e := sub_eq_zero.mp (neg_eq_zero.mp hg)
  have hUV : H z ∈ U ∩ V := by
    constructor
    · by_contra h
      have hv := (cover _).resolve_left h
      have pos := (vo.isClosed_compl.notMem_iff_infDist_pos vn).mp (not_not.mpr hv)
      have lt : 0 < z.2 := lt_of_le_of_ne hz.2.1 (by
        intro h₀
        have he : H z = p (clip z.1) := by rw [← hd,h₀]
        exact h (by rw [he]; exact hp _))
      rw [infDist_zero_of_mem (show H z ∈ Uᶜ from h),zero_mul] at e
      exact (mul_pos pos lt).ne e
    · by_contra h
      have hu' := (cover _).resolve_right h
      have pos := (uo.isClosed_compl.notMem_iff_infDist_pos un).mp (not_not.mpr hu')
      have lt : z.2 < 1 := lt_of_le_of_ne hz.2.2 (by
        intro h₁
        have he : H z = q (clip z.1) := by rw [← hu,← h₁]
        exact h (by rw [he]; exact hq _))
      rw [infDist_zero_of_mem (show H z ∈ Vᶜ from h),zero_mul] at e
      exact (mul_pos pos (sub_pos.mpr lt)).ne' e
  have ef := sub_eq_zero.mp hf
  rcases hsub hUV with h|h
  · have ht : H z ∈ closure T := (mem_closure_iff_infDist_zero ⟨y,ty⟩).mpr
      (ef.symm.trans (infDist_zero_of_mem (show H z ∈ S from ⟨hUV,h⟩)))
    obtain ⟨w,hw,hwv,hwb⟩ := mem_closure_iff.mp ht A ha h
    exact ⟨w,hwv,hw,hwb⟩
  · have hs : H z ∈ closure S := (mem_closure_iff_infDist_zero ⟨x,sx⟩).mpr
      (ef.trans (infDist_zero_of_mem (show H z ∈ T from ⟨hUV,h⟩)))
    obtain ⟨w,hw,hwv,hwa⟩ := mem_closure_iff.mp hs B hb h
    exact ⟨w,hwv,hwa,hw⟩

/-- An embedded crossing with no other contact with either rim. -/
structure Arc (γ : unitInterval → Strip) : Prop where
  cont : Continuous γ
  inj : Function.Injective γ
  bottom : ∀ t, (γ t).2 = 0 ↔ t = 0
  top : ∀ t, (γ t).2 = 1 ↔ t = 1

/-- A split of the strip, indexed by the end of the strip on each side. -/
structure Cut (γ : unitInterval → Strip) where
  s : Bool → Set Strip
  opened : ∀ b, IsOpen (s b)
  connected : ∀ b, IsPathConnected (s b)
  disjoint : Disjoint (s true) (s false)
  off : ∀ p, p ∉ range γ ↔ p ∈ s true ∪ s false
  limits : ∀ b, range γ ⊆ closure (s b)
  west : ∃ l, ∀ p : Strip, p.1 ≤ l → p ∈ s false
  east : ∃ r, ∀ p : Strip, r ≤ p.1 → p ∈ s true

variable {γ δ : unitInterval → Strip}

private def compress (l r : ℝ) (p : Strip) : Q :=
  (clip ((p.1-l)/(r-l)), p.2)

private def expand (l r : ℝ) (p : Q) : Strip :=
  (l+(r-l)*p.1.val, p.2)

private theorem west {l r : ℝ} (hlr : l < r)
  (cut : Crosscut (compress l r ∘ γ)) (p : Strip) (h : p.1 ≤ l) :
    compress l r p ∈ side (compress l r ∘ γ) false := by
  have e : clip ((p.1-l)/(r-l)) = 0 := projIcc_eq_zero.mpr
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hlr.le))
  unfold compress
  rw [e]
  exact cut.edge false p.2

private theorem east {l r : ℝ} (hlr : l < r)
  (cut : Crosscut (compress l r ∘ γ)) (p : Strip) (h : r ≤ p.1) :
    compress l r p ∈ side (compress l r ∘ γ) true := by
  have e : clip ((p.1-l)/(r-l)) = 1 := projIcc_eq_one.mpr
    ((one_le_div (sub_pos.mpr hlr)).mpr (sub_le_sub_right h l))
  unfold compress
  rw [e]
  exact cut.edge true p.2

private theorem extend_side {l r : ℝ} (hlr : l < r)
    (cut : Crosscut (compress l r ∘ γ)) (b : Bool) :
    IsPathConnected (compress l r ⁻¹' side (compress l r ∘ γ) b) := by
  let S := side (compress l r ∘ γ)
  let tail : Bool → Set ℝ := fun i => if i then Ici r else Iic l
  have eq (p : Q) : compress l r (expand l r p) = p := by
    simp only [compress,expand,add_sub_cancel_left,
      mul_div_cancel_left₀ _ (sub_pos.mpr hlr).ne',clip,projIcc_val]
  have back (p : Strip) (h : l ≤ p.1 ∧ p.1 ≤ r) : expand l r (compress l r p) = p := by
    have hp : (p.1-l)/(r-l) ∈ unitInterval :=
      ⟨div_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr hlr.le),
        (div_le_one (sub_pos.mpr hlr)).mpr (sub_le_sub_right h.2 l)⟩
    simp only [expand,compress,clip,projIcc_of_mem _ hp,
      mul_div_cancel₀ _ (sub_pos.mpr hlr).ne',add_sub_cancel]
  have decomp : compress l r ⁻¹' S b = expand l r '' S b ∪ tail b ×ˢ univ := by
    ext p
    constructor
    · intro hp
      change compress l r p ∈ S b at hp
      rcases lt_or_ge p.1 l with h|h
      · cases b
        · exact Or.inr ⟨h.le,mem_univ _⟩
        · exact (Set.disjoint_left.mp cut.disjoint hp (west hlr cut p h.le)).elim
      rcases le_or_gt p.1 r with h'|h'
      · exact Or.inl ⟨_,hp,back p ⟨h,h'⟩⟩
      cases b
      · exact (Set.disjoint_left.mp cut.disjoint (east hlr cut p h'.le) hp).elim
      · exact Or.inr ⟨h'.le,mem_univ _⟩
    · rintro (⟨q,hq,rfl⟩|ht)
      · exact show compress l r (expand l r q) ∈ S b by rw [eq]; exact hq
      cases b
      · exact west hlr cut p ht.1
      · exact east hlr cut p ht.1
  rw [decomp]
  have ht : IsPathConnected (tail b) := by
    cases b
    · exact (convex_Iic l).isPathConnected nonempty_Iic
    · exact (convex_Ici r).isPathConnected nonempty_Ici
  have hi : IsPathConnected (univ : Set unitInterval) := by
    let _ : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0,le_rfl,zero_le_one⟩)
    exact isPathConnected_univ
  refine ((cut.split.2.1 b).image (f := expand l r)
    (by unfold expand; fun_prop)).union (ht.prod hi) ?_
  refine ⟨expand l r (bank b),⟨_,cut.starts b,rfl⟩,?_,mem_univ _⟩
  cases b <;> simp [tail,expand,bank]

/-- Place a compact crossing in a finite rectangle, apply the square
theorem, and restore the two infinite tails by horizontal clipping. -/
theorem Arc.cut (h : Arc γ) : Nonempty (Cut γ) := by
  have hc := isCompact_range (continuous_fst.comp h.cont)
  obtain ⟨a,ha⟩ := hc.bddBelow
  obtain ⟨b,hb⟩ := hc.bddAbove
  let l := a - 1
  let r := b + 1
  have bound (t) : l < (γ t).1 ∧ (γ t).1 < r :=
    ⟨lt_of_lt_of_le (sub_lt_self _ zero_lt_one) (ha (mem_range_self t)),
      lt_of_le_of_lt (hb (mem_range_self t)) (lt_add_one _)⟩
  have hlr := (bound 0).1.trans (bound 0).2
  have c : Continuous (compress l r) := by
    have cc := clip_cont
    unfold compress
    fun_prop
  have e : Continuous (expand l r) := by unfold expand; fun_prop
  have eq (q : Q) : compress l r (expand l r q) = q := by
    simp only [compress,expand,add_sub_cancel_left,
      mul_div_cancel_left₀ _ (sub_pos.mpr hlr).ne',clip,projIcc_val]
  have interior (t) : 0 < (compress l r (γ t)).1.val ∧ (compress l r (γ t)).1.val < 1 := by
    have ht : (γ t).1 - l > 0 := sub_pos.mpr (bound t).1
    have hp := div_pos ht (sub_pos.mpr hlr)
    have hq := (div_lt_one (sub_pos.mpr hlr)).mpr (sub_lt_sub_right (bound t).2 l)
    simp only [compress,clip,projIcc_of_mem _ (show ((γ t).1-l)/(r-l) ∈ unitInterval
      from ⟨hp.le,hq.le⟩)]
    exact ⟨hp,hq⟩
  have back (p : Strip) (hp : 0 < (compress l r p).1.val ∧ (compress l r p).1.val < 1) :
      expand l r (compress l r p) = p := by
    have h₀ : clip ((p.1-l)/(r-l)) ≠ 0 := fun h => hp.1.ne' (congrArg Subtype.val h)
    have h₁ : clip ((p.1-l)/(r-l)) ≠ 1 := fun h => hp.2.ne (congrArg Subtype.val h)
    have hm : (p.1-l)/(r-l) ∈ unitInterval :=
      ⟨(lt_of_not_ge (mt projIcc_eq_zero.mpr h₀)).le,
       (lt_of_not_ge (mt projIcc_eq_one.mpr h₁)).le⟩
    simp only [expand,compress,clip,projIcc_of_mem _ hm,
      mul_div_cancel₀ _ (sub_pos.mpr hlr).ne',add_sub_cancel]
  have cut : Crosscut (compress l r ∘ γ) := by
    refine ⟨c.comp h.cont,?_,interior,h.bottom,h.top⟩
    intro s t hst
    exact h.inj ((back _ (interior s)).symm.trans
      ((congrArg (expand l r) hst).trans (back _ (interior t))))
  let S := side (compress l r ∘ γ)
  refine ⟨⟨fun i => compress l r ⁻¹' S i,fun i => (cut.opened _).preimage c,
    extend_side hlr cut,cut.disjoint.preimage _,?_,?_,⟨l,?_⟩,⟨r,?_⟩⟩⟩
  · intro p
    change p ∉ range γ ↔ compress l r p ∈ S true ∪ S false
    rw [show S true ∪ S false = _ from cut.cover.symm]
    constructor
    · rintro hn ⟨t,ht⟩
      change compress l r (γ t) = compress l r p at ht
      have hp := interior t
      rw [ht] at hp
      exact hn ⟨t,(back _ (interior t)).symm.trans
        ((congrArg (expand l r) ht).trans (back p hp))⟩
    · rintro hn ⟨t,rfl⟩
      exact hn (mem_range_self t)
  · rintro i _ ⟨t,rfl⟩
    have ht : compress l r (γ t) ∈ closure (S i) := by
      apply frontier_subset_closure
      rw [show frontier (S i) = _ from cut.frontier_side i]
      exact mem_range_self t
    refine closure_mono (s := expand l r '' S i) ?_
      (image_closure_subset_closure_image e ⟨_,ht,back _ (interior t)⟩)
    rintro _ ⟨q,hq,rfl⟩
    exact show compress l r (expand l r q) ∈ S i by rw [eq]; exact hq
  · exact west hlr cut
  · exact east hlr cut

namespace Cut

variable (A : Cut γ) (B : Cut δ)

theorem miss {p : Strip} {i : Bool} (h : p ∈ A.s i) : p ∉ range γ :=
  (A.off p).mpr (by cases i; exact Or.inr h; exact Or.inl h)

theorem bottom_left (a : Arc γ) {x : ℝ} (hx : x < (γ 0).1) :
    (x,0) ∈ A.s false := by
  let f : ℝ → Strip := fun t => (t,0)
  let S := f '' Iio (γ 0).1
  have hs : IsPreconnected S := isPreconnected_Iio.image f (by unfold f; fun_prop)
  obtain ⟨l,hl⟩ := A.west
  have sub : S ⊆ A.s true ∪ A.s false := by
    rintro _ ⟨z,hz,rfl⟩
    apply (A.off _).mp
    rintro ⟨t,e⟩
    have h := (a.bottom t).mp (congrArg Prod.snd e)
    subst t
    exact (show z < (γ 0).1 from hz).ne' (congrArg Prod.fst e)
  have hit : (S ∩ A.s false).Nonempty :=
    ⟨f (min l x),⟨_,lt_of_le_of_lt (min_le_right _ _) hx,rfl⟩,hl _ (min_le_left _ _)⟩
  exact hs.subset_right_of_subset_union (A.opened _) (A.opened _) A.disjoint sub hit
    ⟨x,hx,rfl⟩

theorem bottom_right (a : Arc γ) {x : ℝ} (hx : (γ 0).1 < x) :
    (x,0) ∈ A.s true := by
  let f : ℝ → Strip := fun t => (t,0)
  let S := f '' Ioi (γ 0).1
  have hs : IsPreconnected S := isPreconnected_Ioi.image f (by unfold f; fun_prop)
  obtain ⟨r,hr⟩ := A.east
  have sub : S ⊆ A.s true ∪ A.s false := by
    rintro _ ⟨z,hz,rfl⟩
    apply (A.off _).mp
    rintro ⟨t,e⟩
    have h := (a.bottom t).mp (congrArg Prod.snd e)
    subst t
    exact (show (γ 0).1 < z from hz).ne (congrArg Prod.fst e)
  have hit : (S ∩ A.s true).Nonempty :=
    ⟨f (max r x),⟨_,lt_of_lt_of_le hx (le_max_right _ _),rfl⟩,hr _ (le_max_left _ _)⟩
  exact hs.subset_left_of_subset_union (A.opened _) (A.opened _) A.disjoint sub hit
    ⟨x,hx,rfl⟩

/-- Order at the feet places each entire arc on the corresponding side
of the other. The two facing sides cover the strip. -/
structure Ordered (A : Cut γ) (B : Cut δ) : Prop where
  left : range γ ⊆ B.s false
  right : range δ ⊆ A.s true
  cover : ∀ z, z ∈ A.s true ∨ z ∈ B.s false

theorem ordered (a : Arc γ) (b : Arc δ) (hd : Disjoint (range γ) (range δ))
    (h : (γ 0).1 < (δ 0).1) : Ordered A B := by
  have l : range γ ⊆ B.s false := by
    apply (isPreconnected_range a.cont).subset_right_of_subset_union
      (B.opened _) (B.opened _) B.disjoint
    · exact fun z hz => (B.off z).mp (Set.disjoint_left.mp hd hz)
    · refine ⟨γ 0,mem_range_self _,?_⟩
      exact show ((γ 0).1,(γ 0).2) ∈ B.s false by
        rw [(a.bottom 0).mpr rfl]
        exact B.bottom_left b h
  have r : range δ ⊆ A.s true := by
    apply (isPreconnected_range b.cont).subset_left_of_subset_union
      (A.opened _) (A.opened _) A.disjoint
    · exact fun z hz => (A.off z).mp (Set.disjoint_left.mp hd.symm hz)
    · refine ⟨δ 0,mem_range_self _,?_⟩
      exact show ((δ 0).1,(δ 0).2) ∈ A.s true by
        rw [(b.bottom 0).mpr rfl]
        exact A.bottom_right a h
  have sub : A.s false ⊆ B.s false := by
    apply (A.connected false).isConnected.isPreconnected.subset_right_of_subset_union
      (B.opened _) (B.opened _) B.disjoint
    · exact fun z hz => (B.off z).mp fun he => Set.disjoint_left.mp A.disjoint (r he) hz
    · obtain ⟨x,hx⟩ := A.west
      obtain ⟨y,hy⟩ := B.west
      exact ⟨(min x y,0),hx _ (min_le_left _ _),hy _ (min_le_right _ _)⟩
  refine ⟨l,r,fun z => ?_⟩
  by_cases hz : z ∈ range γ
  · exact Or.inr (l hz)
  exact ((A.off z).mp hz).imp_right (@sub z)

def middle (A : Cut γ) (B : Cut δ) : Set Strip := A.s true ∩ B.s false

theorem opened_middle : IsOpen (middle A B) := (A.opened _).inter (B.opened _)

theorem bottom_middle (a : Arc γ) (b : Arc δ) {x : ℝ} (hx : x ∈ Ioo (γ 0).1 (δ 0).1) :
    (x,0) ∈ middle A B := ⟨A.bottom_right a hx.1,B.bottom_left b hx.2⟩

theorem compact_middle : IsCompact (closure (middle A B)) := by
  obtain ⟨l,hl⟩ := A.west
  obtain ⟨r,hr⟩ := B.east
  have hc : IsCompact (Icc l r ×ˢ (univ : Set unitInterval)) :=
    isCompact_Icc.prod isCompact_univ
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  intro p hp
  exact ⟨⟨le_of_not_gt fun h => Set.disjoint_left.mp A.disjoint hp.1 (hl p h.le),
    le_of_not_gt fun h => Set.disjoint_left.mp B.disjoint (hr p h.le) hp.2⟩,mem_univ _⟩

namespace Ordered

variable {A B} (o : Ordered A B)

include o

theorem nested {p} (h : p ∈ B.s true) : p ∈ A.s true :=
  (o.cover p).resolve_right (Set.disjoint_left.mp B.disjoint h)

theorem connected_middle : IsPreconnected (middle A B) :=
  inter_preconnected (A.opened _) (B.opened _) (A.connected _) (B.connected _)
    ⟨γ 0,fun h => A.miss h (mem_range_self _)⟩
    ⟨δ 0,fun h => B.miss h (mem_range_self _)⟩ o.cover

theorem limits_middle : range γ ∪ range δ ⊆ closure (middle A B) := by
  rintro p (hp|hp)
  · exact (B.opened false).closure_inter ⟨A.limits _ hp,o.left hp⟩
  · exact (A.opened true).inter_closure ⟨o.right hp,B.limits _ hp⟩

theorem closure_middle : closure (middle A B) = middle A B ∪ (range γ ∪ range δ) := by
  refine Subset.antisymm ?_ (union_subset subset_closure o.limits_middle)
  intro z hz
  by_cases he : z ∈ range γ ∪ range δ
  · exact Or.inr he
  left
  constructor
  · apply ((A.off z).mp (fun h => he (Or.inl h))).resolve_right
    intro h
    obtain ⟨p,hp,hq⟩ := mem_closure_iff.mp hz _ (A.opened _) h
    exact Set.disjoint_left.mp A.disjoint hq.1 hp
  · apply ((B.off z).mp (fun h => he (Or.inr h))).resolve_left
    intro h
    obtain ⟨p,hp,hq⟩ := mem_closure_iff.mp hz _ (B.opened _) h
    exact Set.disjoint_left.mp B.disjoint hp hq.2

end Ordered
end Cut

end PercolationRSW.ArmSweep.Square.BulkSplit
