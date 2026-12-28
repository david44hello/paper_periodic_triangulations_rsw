-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.BulkSplit
public import PercolationRSW.SquareGeometry

@[expose] public section

/-!
# Descending the two regions to a periodic quotient of the strip

Use the half-open region between a lift and its one-turn translate. It
contains exactly one representative per fiber. The closures of the two
smaller regions are compact, so their projected closures are closed in
the ambient plane.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Square.BulkSplit

open Set Metric

variable {γ δ : unitInterval → Strip} {τ : ℝ} {f : Strip → ℂ}

def shift (t : ℝ) : Strip ≃ₜ Strip where
  toFun p := (p.1 + t,p.2)
  invFun p := (p.1 - t,p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem Arc.shifted (a : Arc γ) (t : ℝ) : Arc (shift t ∘ γ) :=
  ⟨(shift t).continuous.comp a.cont,(shift t).injective.comp a.inj,a.bottom,a.top⟩

def Cut.shifted (A : Cut γ) (t : ℝ) : Cut (shift t ∘ γ) where
  s i := (shift t).symm ⁻¹' A.s i
  opened i := (A.opened i).preimage (shift t).symm.continuous
  connected i := by
    rw [← Homeomorph.image_eq_preimage_symm]
    exact (A.connected i).image (shift t).continuous
  disjoint := A.disjoint.preimage _
  off p := by
    change p ∉ range (shift t ∘ γ) ↔ (shift t).symm p ∈ A.s true ∪ A.s false
    rw [← A.off,range_comp,Homeomorph.image_eq_preimage_symm]
    rfl
  limits i := by
    rw [range_comp,← Homeomorph.image_eq_preimage_symm]
    exact (image_mono (A.limits i)).trans (image_closure_subset_closure_image (shift t).continuous)
  west := by
    obtain ⟨l,hl⟩ := A.west
    exact ⟨l+t,fun p hp => hl _ (sub_le_iff_le_add.mpr hp)⟩
  east := by
    obtain ⟨r,hr⟩ := A.east
    exact ⟨r+t,fun p hp => hr _ (le_sub_iff_add_le.mpr hp)⟩

/-- Fibers consist exactly of the horizontal translates by whole periods. -/
structure Projection (f : Strip → ℂ) (τ : ℝ) : Prop where
  pos : 0 < τ
  cont : Continuous f
  periodic : ∀ p, f (shift τ p) = f p
  fiber : ∀ x y, f x = f y → ∃ n : ℕ,
    shift (n * τ) x = y ∨ shift (n * τ) y = x

namespace Projection

variable (P : Projection f τ) (A : Cut γ)

def cell (A : Cut γ) (τ : ℝ) : Set Strip := A.s true \ (A.shifted τ).s true

private theorem step (n : ℕ) (x : Strip) :
    shift ((↑(n+1 : ℕ)) * τ) x = shift τ (shift (n * τ) x) := by
  apply Prod.ext
  · change x.1 + ↑(n+1 : ℕ) * τ = x.1 + n * τ + τ
    push_cast
    ring
  · rfl

private theorem prev (x : Strip) : shift τ x ∈ (A.shifted τ).s true ↔ x ∈ A.s true := by
  change (shift τ).symm (shift τ x) ∈ A.s true ↔ _
  rw [Homeomorph.symm_apply_apply]

include P

theorem turns (n : ℕ) (x : Strip) : f (shift (n * τ) x) = f x := by
  induction n with
  | zero => simp [shift]
  | succ n ih => rw [step,P.periodic,ih]

theorem image_cell : f '' cell A τ = range f := by
  refine Subset.antisymm (image_subset_range _ _) ?_
  rintro _ ⟨p,rfl⟩
  obtain ⟨l,hl⟩ := A.west
  obtain ⟨r,hr⟩ := A.east
  obtain ⟨m,hm⟩ := exists_nat_gt ((p.1 - l)/τ)
  let x := (shift (m * τ)).symm p
  have hx : x ∉ A.s true := by
    have e := (div_lt_iff₀ P.pos).mp hm
    exact fun h => Set.disjoint_left.mp A.disjoint h (hl x (by
      change p.1 - m * τ ≤ l
      linarith))
  have fx : f x = f p := (P.turns m x).symm.trans (by unfold x; rw [Homeomorph.apply_symm_apply])
  by_contra miss
  have none (n : ℕ) : shift (n * τ) x ∉ A.s true := by
    induction n with
    | zero => simpa [shift] using hx
    | succ n ih =>
      intro h
      apply miss
      refine ⟨_,⟨h,?_⟩,(P.turns (n+1) x).trans fx⟩
      rw [step,prev]
      exact ih
  obtain ⟨n,hn⟩ := exists_nat_gt ((r-x.1)/τ)
  exact none n (hr _ (by
    change r ≤ x.1 + n * τ
    linarith [(div_lt_iff₀ P.pos).mp hn]))

theorem cell_inj (o : A.Ordered (A.shifted τ)) : InjOn f (cell A τ) := by
  have one {x y} (hx : x ∈ cell A τ) (hy : y ∈ cell A τ) (n : ℕ)
      (e : shift (n * τ) x = y) : x = y := by
    have all (k : ℕ) : shift (k * τ) x ∈ A.s true := by
      induction k with
      | zero => simpa [shift] using hx.1
      | succ k ih =>
        rw [step]
        exact o.nested ((prev A _).mpr ih)
    cases n with
    | zero => simpa [shift] using e
    | succ n =>
      apply False.elim
      apply hy.2
      rw [← e,step,prev]
      exact all n
  intro x hx y hy e
  obtain ⟨n,h|h⟩ := P.fiber x y e
  · exact one hx hy n h
  · exact (one hy hx n h).symm

theorem ordered_shift (a : Arc γ) (hi : Function.Injective (f ∘ γ)) :
    A.Ordered (A.shifted τ) := by
  refine A.ordered _ a (a.shifted τ) (Set.disjoint_left.mpr ?_)
    (lt_add_of_pos_right _ P.pos)
  rintro _ ⟨s,rfl⟩ ⟨t,he⟩
  change shift τ (γ t) = γ s at he
  have eq : t = s := hi ((P.periodic _).symm.trans (congrArg f he))
  subst t
  exact (lt_add_of_pos_right (γ s).1 P.pos).ne' (congrArg Prod.fst he)

end Projection

/-- Two relatively open regions with the same missing boundary can be
realized by disjoint ambient open sets, using strict distance comparison. -/
private theorem ambient {D S U V : Set ℂ}
    (un : U.Nonempty) (vn : V.Nonempty)
    (uc : IsClosed (U ∪ S)) (vc : IsClosed (V ∪ S))
    (ud : Disjoint U (V ∪ S)) (vd : Disjoint V (U ∪ S))
    (cover : ∀ z ∈ D, z ∈ U ∨ z ∈ V ∨ z ∈ S)
    (us : U ⊆ D) (vs : V ⊆ D) :
    ∃ W : Bool → Set ℂ, (∀ i, IsOpen (W i)) ∧ Disjoint (W true) (W false) ∧
      D ∩ W true = U ∧ D ∩ W false = V ∧
      ∀ z ∈ D, z ∉ S ↔ z ∈ W true ∪ W false := by
  let W : Bool → Set ℂ := fun i => if i then
    {z | infDist z (U ∪ S) < infDist z (V ∪ S)} else
    {z | infDist z (V ∪ S) < infDist z (U ∪ S)}
  have u : U ⊆ W true := by
    intro z hz
    change infDist z (U ∪ S) < infDist z (V ∪ S)
    rw [infDist_zero_of_mem (show z ∈ U ∪ S from Or.inl hz)]
    exact (vc.notMem_iff_infDist_pos (vn.mono subset_union_left)).mp (Set.disjoint_left.mp ud hz)
  have v : V ⊆ W false := by
    intro z hz
    change infDist z (V ∪ S) < infDist z (U ∪ S)
    rw [infDist_zero_of_mem (show z ∈ V ∪ S from Or.inl hz)]
    exact (uc.notMem_iff_infDist_pos (un.mono subset_union_left)).mp (Set.disjoint_left.mp vd hz)
  have d : Disjoint (W true) (W false) := by
    apply Set.disjoint_left.mpr
    intro z h k
    exact lt_asymm (show infDist z (U ∪ S) < infDist z (V ∪ S) from h) k
  have miss {z} (hz : z ∈ S) : z ∉ W true ∪ W false := by
    have e : infDist z (U ∪ S) = infDist z (V ∪ S) :=
      (infDist_zero_of_mem (show z ∈ U ∪ S from Or.inr hz)).trans
        (infDist_zero_of_mem (show z ∈ V ∪ S from Or.inr hz)).symm
    exact fun h => h.elim (fun a => e.not_lt a) (fun a => e.symm.not_lt a)
  refine ⟨W,fun i => ?_,d,?_,?_,?_⟩
  · cases i <;> exact isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)
  · refine Subset.antisymm ?_ (subset_inter us u)
    rintro z ⟨hz,hw⟩
    exact (cover z hz).resolve_right fun h => h.elim
      (fun hv => Set.disjoint_left.mp d hw (v hv)) (fun hs => miss hs (Or.inl hw))
  · refine Subset.antisymm ?_ (subset_inter vs v)
    rintro z ⟨hz,hw⟩
    exact ((cover z hz).resolve_left fun hu => Set.disjoint_left.mp d (u hu) hw).resolve_right
      fun hs => miss hs (Or.inr hw)
  · intro z hz
    constructor
    · intro h
      exact (cover z hz).imp (fun hu => u hu) (fun hv => v (hv.resolve_right h))
    · exact fun hw hs => miss hs hw

namespace Projection

open Cut

/-- Project the two regions between consecutive lifted arcs. The labels
apply simultaneously to every point of the corresponding open inner gap. -/
theorem split (P : Projection f τ) (a : Arc γ) (b : Arc δ) (hi : Function.Injective (f ∘ γ))
    (hd : Disjoint (range (f ∘ γ)) (range (f ∘ δ)))
    (h : (γ 0).1 < (δ 0).1) (k : (δ 0).1 < (γ 0).1 + τ)
    {bank : Bool → ℂ}
    (ht : ∃ x ∈ Ioo (γ 0).1 (δ 0).1, f (x,0) = bank true)
    (hf : ∃ y ∈ Ioo (δ 0).1 ((γ 0).1 + τ), f (y,0) = bank false) :
    ∃ W, Split (range f) (range (f ∘ γ) ∪ range (f ∘ δ)) bank W ∧
      (∀ x ∈ Ioo (γ 0).1 (δ 0).1, f (x,0) ∈ W true) ∧
      (∀ y ∈ Ioo (δ 0).1 ((γ 0).1 + τ), f (y,0) ∈ W false) := by
  obtain ⟨A⟩ := a.cut
  obtain ⟨B⟩ := b.cut
  let C := A.shifted τ
  have ac : A.Ordered C := P.ordered_shift A a hi
  have ab : A.Ordered B := by
    apply A.ordered B a b _ h
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,e⟩
    exact Set.disjoint_left.mp hd (mem_range_self s) ⟨t,congrArg f e⟩
  have bc : B.Ordered C := by
    apply B.ordered C b (a.shifted τ) _ k
    apply Set.disjoint_left.mpr
    rintro _ ⟨t,rfl⟩ ⟨s,e⟩
    exact Set.disjoint_left.mp hd.symm (mem_range_self t)
      ⟨s,(P.periodic _).symm.trans (congrArg f e)⟩
  let U := f '' middle A B
  let V := f '' middle B C
  let S := range (f ∘ γ) ∪ range (f ∘ δ)
  have shift_eq : f '' range (shift τ ∘ γ) = range (f ∘ γ) := by
    rw [← range_comp,show f ∘ (shift τ ∘ γ) = f ∘ γ from funext fun t => P.periodic _]
  have walls : f '' (range γ ∪ range δ) = S := by
    rw [image_union,← range_comp,← range_comp]
  have walls' : f '' (range δ ∪ range (shift τ ∘ γ)) = S := by
    rw [image_union,shift_eq,← range_comp,union_comm]
  have eqU : f '' closure (middle A B) = U ∪ S := by
    rw [ab.closure_middle,image_union,walls]
  have eqV : f '' closure (middle B C) = V ∪ S := by
    rw [bc.closure_middle,image_union,walls']
  have cu : IsClosed (U ∪ S) := eqU ▸ ((compact_middle A B).image P.cont).isClosed
  have cv : IsClosed (V ∪ S) := eqV ▸ ((compact_middle B C).image P.cont).isClosed
  have subU : middle A B ⊆ cell A τ := fun _ hz =>
    ⟨hz.1,fun e => Set.disjoint_left.mp B.disjoint (bc.nested e) hz.2⟩
  have subV : middle B C ⊆ cell A τ := fun _ hz =>
    ⟨ab.nested hz.1,fun e => Set.disjoint_left.mp C.disjoint e hz.2⟩
  have subB : range δ ⊆ cell A τ := fun _ hz =>
    ⟨ab.right hz,fun e => Set.disjoint_left.mp C.disjoint e (bc.left hz)⟩
  have subC : range (shift τ ∘ γ) ⊆ cell A τ := fun _ hz =>
    ⟨ac.right hz,fun e => C.miss e hz⟩
  have inj := P.cell_inj A ac
  have uv : Disjoint U V := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    have he := inj (subV hy) (subU hx) e
    subst y
    exact Set.disjoint_left.mp B.disjoint hy.1 hx.2
  have avoid {x} (hx : x ∈ cell A τ) (hn : x ∉ range δ) (hc : x ∉ range (shift τ ∘ γ)) :
      f x ∉ S := by
    rw [← walls']
    rintro ⟨y,hy,e⟩
    have he := inj ((union_subset subB subC) hy) hx e
    subst y
    exact hy.elim hn hc
  have us : Disjoint U S := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact avoid (subU hx) (B.miss hx.2)
      (fun h => Set.disjoint_left.mp B.disjoint (bc.right h) hx.2)
  have vs : Disjoint V S := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact avoid (subV hx) (B.miss hx.1) (C.miss hx.2)
  have cover : ∀ z ∈ range f, z ∈ U ∨ z ∈ V ∨ z ∈ S := by
    rw [← P.image_cell A]
    rintro _ ⟨x,hx,rfl⟩
    by_cases e : x ∈ range δ ∪ range (shift τ ∘ γ)
    · exact Or.inr (Or.inr (walls' ▸ mem_image_of_mem f e))
    rcases (B.off x).mp (fun h => e (Or.inl h)) with h|h
    · have l := ((C.off x).mp (fun h => e (Or.inr h))).resolve_left hx.2
      exact Or.inr (Or.inl ⟨x,⟨h,l⟩,rfl⟩)
    · exact Or.inl ⟨x,⟨hx.1,h⟩,rfl⟩
  have left (x) (hx : x ∈ Ioo (γ 0).1 (δ 0).1) : f (x,0) ∈ U :=
    ⟨_,A.bottom_middle B a b hx,rfl⟩
  have right (y) (hy : y ∈ Ioo (δ 0).1 ((γ 0).1 + τ)) : f (y,0) ∈ V :=
    ⟨_,B.bottom_middle C b (a.shifted τ) hy,rfl⟩
  obtain ⟨x,hx,ex⟩ := ht
  obtain ⟨y,hy,ey⟩ := hf
  have ux : bank true ∈ U := ex ▸ left x hx
  have vy : bank false ∈ V := ey ▸ right y hy
  obtain ⟨W,wo,wd,wt,wf,wc⟩ := ambient ⟨_,ux⟩ ⟨_,vy⟩ cu cv
    (disjoint_union_right.mpr ⟨uv,us⟩) (disjoint_union_right.mpr ⟨uv.symm,vs⟩)
    cover (image_subset_range _ _) (image_subset_range _ _)
  refine ⟨W,⟨wo,?_,wd,?_,wc,?_⟩,?_,?_⟩
  · intro i
    cases i
    · rw [wf]
      exact bc.connected_middle.image f P.cont.continuousOn
    · rw [wt]
      exact ab.connected_middle.image f P.cont.continuousOn
  · intro i
    cases i
    · rwa [wf]
    · rwa [wt]
  · intro z hz i
    cases i
    · rw [wf]
      exact image_closure_subset_closure_image P.cont
        ((image_mono bc.limits_middle) (show z ∈ f '' _ by rwa [walls']))
    · rw [wt]
      exact image_closure_subset_closure_image P.cont
        ((image_mono ab.limits_middle) (show z ∈ f '' _ by rwa [walls]))
  · exact fun t ht => (show f (t,0) ∈ range f ∩ W true by rw [wt]; exact left t ht).2
  · exact fun t ht => (show f (t,0) ∈ range f ∩ W false by rw [wf]; exact right t ht).2

end Projection

end PercolationRSW.ArmSweep.Square.BulkSplit
