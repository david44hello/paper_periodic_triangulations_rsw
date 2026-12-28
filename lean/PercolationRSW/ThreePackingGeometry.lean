-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.HalfPlanePacking
public import PercolationRSW.CriticalArms
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Three-arm cells in the rotated half-plane

Work in the frame based at the translated source. The two length units are
a = r/32 and b = L/640 where L is the auxiliary RSW cutoff. At either end,
put three ports on the semicircle
of radius 80 units, at (64,48), (0,80) and (-64,48). Four RSW crossings
surround each port. This permits arbitrary incident directions of the arms.
-/

namespace PercolationRSW.HalfPlanePacking.ThreePackingGeometry

open MeasureTheory
open PeriodicTriangulation (halfParam)
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {E D : Window T} {A : Set T.V}
  {p q z w x : ℂ} {a b r R u X Y s : ℝ} {f g : ℝ → ℂ}
  {ω : T.V → Bool} {c : Bool}

private theorem j0 : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩
private theorem j1 : (1 : ℝ) ∈ J := ⟨zero_le_one, le_rfl⟩

/-- Connectivity inside a single prescribed set of sites. -/
def Link (E : Window T) (A : Set T.V) (p q : ℂ) : Prop :=
  ∃ f, Trace E A f ∧ f 0 = p ∧ f 1 = q

theorem Link.symm (h : Link E A p q) : Link E A q p := by
  obtain ⟨f, hf, rfl, rfl⟩ := h
  obtain ⟨g, hg, h₀, h₁, _⟩ := hf.between j1 j0
  exact ⟨g, hg, h₀, h₁⟩

theorem Link.trans (h : Link E A p q) (k : Link E A q w) : Link E A p w := by
  obtain ⟨f, hf, h₀, h₁⟩ := h
  obtain ⟨g, hg, k₀, k₁⟩ := k
  obtain ⟨l, hl, e, e', _⟩ := hf.splice hg j1 j0 (h₁.trans k₀.symm)
  exact ⟨l, hl, e.trans h₀, e'.trans k₁⟩

private theorem hit (hf : Trace E A f) (hg : Trace E A g)
    (h : ∃ i ∈ J, ∃ j ∈ J, f i = g j) : Link E A (f 0) (g 0) := by
  obtain ⟨i, hi, j, hj, e⟩ := h
  obtain ⟨k, hk, h₀, h₁, _⟩ := hf.between j0 hi
  obtain ⟨l, hl, k₀, k₁, _⟩ := hg.between hj j0
  exact Link.trans (q := f i) ⟨k, hk, h₀, h₁⟩ ⟨l, hl, k₀.trans e.symm, k₁⟩

private def H (E : Window T) (A : Set T.V) (l h d t : ℝ) (f : ℝ → ℂ) : Prop :=
  Trace E A f ∧ (f 0).re = l ∧ (f 1).re = h ∧ ∀ i ∈ J, d ≤ (f i).im ∧ (f i).im ≤ t

private def V (E : Window T) (A : Set T.V) (l h d t : ℝ) (f : ℝ → ℂ) : Prop :=
  Trace E A f ∧ (f 0).im = d ∧ (f 1).im = t ∧ ∀ i ∈ J, l ≤ (f i).re ∧ (f i).re ≤ h

private theorem H.meet {l h d t l' h' d' t' : ℝ}
    (hf : H E A l h d t f) (hg : V E A l' h' d' t' g)
    (a₁ : l ≤ l') (a₂ : h' ≤ h) (a₃ : d' ≤ d) (a₄ : t ≤ t') :
    Link E A (f 0) (g 0) :=
  hit hf.1 hg.1 (continuous_crossings_intersect hf.1.1 hg.1.1 hf.2.2.2
    (hf.2.1.le.trans a₁) (a₂.trans hf.2.2.1.ge) hg.2.2.2 (hg.2.1.le.trans a₃)
    (a₄.trans hg.2.2.1.ge))

/-- Distance in the coordinates of the local square. -/
def gap (z p : ℂ) : ℝ := max |p.re - z.re| |p.im - z.im|

private theorem first_exit (hf : Trace E A f) (hi : gap z (f 0) < u) (ho : u ≤ gap z (f 1)) :
    ∃ g, Trace E A g ∧ g 0 = f 0 ∧ gap z (g 1) = u ∧ ∀ t ∈ J, gap z (g t) ≤ u := by
  let m := fun t => gap z (f t)
  have hm : ContinuousOn m J := by
    have hc := hf.1
    unfold m gap
    fun_prop
  have hne : (J ∩ m ⁻¹' Set.Ici u).Nonempty := ⟨1, j1, ho⟩
  have hcp : IsCompact (J ∩ m ⁻¹' Set.Ici u) := by
    obtain ⟨K, hK, he⟩ := continuousOn_iff_isClosed.mp hm _ (isClosed_Ici (a := u))
    rw [Set.inter_comm, he]
    exact isCompact_Icc.of_isClosed_subset (hK.inter isClosed_Icc) Set.inter_subset_right
  obtain ⟨t, ⟨ht, hu⟩, hmin⟩ := hcp.exists_isLeast hne
  change u ≤ m t at hu
  have bound (s : ℝ) (hs : s ∈ Set.Icc 0 t) : m s ≤ u := by
    by_contra! h
    have hj : Set.Icc 0 s ⊆ J := Set.Icc_subset_Icc le_rfl (hs.2.trans ht.2)
    obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc hs.1 (hm.mono hj) ⟨hi.le, h.le⟩
    have he : v = s :=
      le_antisymm hv.2 (hs.2.trans (hmin ⟨hj hv, show u ≤ m v from hv'.ge⟩))
    exact h.ne (hv'.symm.trans (congrArg m he))
  let k := fun s : ℝ => s * t
  have hk (s : ℝ) (hs : s ∈ J) : k s ∈ Set.Icc 0 t :=
    ⟨mul_nonneg hs.1 ht.1, mul_le_of_le_one_left ht.1 hs.2⟩
  have hj : Set.MapsTo k J J :=
    fun s hs => Set.Icc_subset_Icc le_rfl ht.2 (hk s hs)
  refine ⟨f ∘ k, ⟨hf.1.comp (by unfold k; fun_prop) hj, fun _ hs => hf.2 _ (hj hs)⟩,
    by simp [k], ?_, fun s hs => bound _ (hk s hs)⟩
  simpa only [Function.comp_apply, k, one_mul] using le_antisymm (bound t ⟨ht.1, le_rfl⟩) hu

/-- A common attachment point for every path escaping the small square. -/
def Frame (E : Window T) (A : Set T.V) (z : ℂ) (u : ℝ) : Prop :=
  ∃ p, ∀ f, Trace E A f → gap z (f 0) ≤ u → 4*u ≤ gap z (f 1) → Link E A (f 0) p

theorem Frame.connect (h : Frame E A z u) (hf : Link E A p q) (hg : Link E A w x)
    (hp : gap z p ≤ u) (hq : 4*u ≤ gap z q)
    (hw : gap z w ≤ u) (hx : 4*u ≤ gap z x) : Link E A p w := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨f, hf, rfl, rfl⟩ := hf
  obtain ⟨g, hg, rfl, rfl⟩ := hg
  exact (hm f hf hp hq).trans (hm g hg hw hx).symm

private theorem make_frame {l d t h : ℝ → ℂ} (hu : 0 < u)
    (hd : H E A (z.re-4*u) (z.re+4*u) (z.im-4*u) (z.im-2*u) d)
    (ht : H E A (z.re-4*u) (z.re+4*u) (z.im+2*u) (z.im+4*u) t)
    (hl : V E A (z.re-4*u) (z.re-2*u) (z.im-4*u) (z.im+4*u) l)
    (hh : V E A (z.re+2*u) (z.re+4*u) (z.im-4*u) (z.im+4*u) h) :
    Frame E A z u := by
  have dl := hd.meet hl le_rfl (by linarith) le_rfl (by linarith)
  have dh := hd.meet hh (by linarith) le_rfl le_rfl (by linarith)
  have tl := ht.meet hl le_rfl (by linarith) (by linarith) le_rfl
  refine ⟨l 0, ?_⟩
  intro f hf hi ho
  obtain ⟨g, hg, e, he, hs⟩ := first_exit hf (show gap z (f 0) < 4*u by linarith) ho
  rw [← e]
  have sx (i : ℝ) (hi : i ∈ J) : z.re-4*u ≤ (g i).re ∧ (g i).re ≤ z.re+4*u := by
    have b := abs_le.mp (max_le_iff.mp (hs i hi)).1
    constructor <;> linarith
  have sy (i : ℝ) (hi : i ∈ J) : z.im-4*u ≤ (g i).im ∧ (g i).im ≤ z.im+4*u := by
    have b := abs_le.mp (max_le_iff.mp (hs i hi)).2
    constructor <;> linarith
  rw [← e] at hi
  have bx := abs_le.mp (max_le_iff.mp hi).1
  have by' := abs_le.mp (max_le_iff.mp hi).2
  obtain ⟨k, hk, k₀, k₁, ks⟩ := hg.between j1 j0
  have kx (i : ℝ) (hi : i ∈ J) : z.re-4*u ≤ (k i).re ∧ (k i).re ≤ z.re+4*u := by
    obtain ⟨j, hj, eq⟩ := ks i hi
    rw [eq]; exact sx j hj
  have ky (i : ℝ) (hi : i ∈ J) : z.im-4*u ≤ (k i).im ∧ (k i).im ≤ z.im+4*u := by
    obtain ⟨j, hj, eq⟩ := ks i hi
    rw [eq]; exact sy j hj
  have rev : Link E A (g 0) (k 0) := ⟨g, hg, rfl, k₀.symm⟩
  rcases le_max_iff.mp he.ge with hx | hy
  · rcases le_abs.mp hx with hx | hx
    · exact (hit hg hh.1 (continuous_crossings_intersect hg.1 hh.1.1 sy
        (by linarith) (by linarith) hh.2.2.2 hh.2.1.le hh.2.2.1.ge)).trans
        (dh.symm.trans dl)
    · exact rev.trans (hit hk hl.1 (continuous_crossings_intersect hk.1 hl.1.1 ky
        (by rw [k₀]; linarith) (by rw [k₁]; linarith) hl.2.2.2 hl.2.1.le hl.2.2.1.ge))
  · rcases le_abs.mp hy with hy | hy
    · exact (hit ht.1 hg (continuous_crossings_intersect ht.1.1 hg.1 ht.2.2.2
        ht.2.1.le ht.2.2.1.ge sx (by linarith) (by linarith))).symm.trans tl
    · exact rev.trans ((hit hd.1 hk (continuous_crossings_intersect hd.1.1 hk.1 hd.2.2.2
        hd.2.1.le hd.2.2.1.ge kx (by rw [k₀]; linarith) (by rw [k₁]; linarith))).symm.trans dl)

/-! ## Rectangles in the local coordinate system -/

structure Tile where
  vertical : Bool
  X : ℝ
  Y : ℝ
  ratio : ℝ
  unit : ℝ

def hor (X Y ρ u : ℝ) : Tile := ⟨false, X, Y, ρ, u⟩
def ver (X Y ρ u : ℝ) : Tile := ⟨true, X, Y, ρ, u⟩

def back (E : Window T) (X Y : ℝ) : ℂ :=
  E.origin + Complex.exp (E.angle * Complex.I) * (⟨X,Y⟩ : ℂ)

def Tile.box (E : Window T) (k : Tile) : Box :=
  ⟨back E k.X k.Y, if k.vertical then E.angle + Real.pi / 2 else E.angle, k.ratio, 2*k.unit⟩

private def Tile.pad (k : Tile) (d : ℝ) (w : ℂ) : Prop :=
  |w.re - k.X| ≤ (if k.vertical then k.unit else k.ratio*k.unit) + d ∧
  |w.im - k.Y| ≤ (if k.vertical then k.ratio*k.unit else k.unit) + d

private theorem rotate (E : Window T) (X Y : ℝ) (z : ℂ) :
    Complex.exp (-(E.angle * Complex.I)) * (z - back E X Y) = E.view z - ⟨X,Y⟩ := by
  rw [back, ← sub_sub, mul_sub, undo_rotation]
  rfl

private theorem quarter (E : Window T) (X Y : ℝ) (z : ℂ) :
    Complex.exp (-(((E.angle + Real.pi / 2 : ℝ) : ℂ) * Complex.I)) * (z - back E X Y) =
      -Complex.I * (E.view z - ⟨X,Y⟩) := by
  have he : -(((E.angle + Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      -((Real.pi / 2 : ℂ) * Complex.I) + -(E.angle * Complex.I) := by push_cast; ring
  have hpi : Complex.exp (-((Real.pi / 2 : ℂ) * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp
  rw [he, Complex.exp_add, hpi, mul_assoc, rotate]

private theorem Tile.locate (k : Tile) {z : ℂ}
    (h : z ∈ rotatedRect (k.box E).angle (k.box E).center
      ((k.box E).ratio * (k.box E).side) (k.box E).side) : k.pad 0 (E.view z) := by
  rcases k with ⟨_ | _, X, Y, ρ, u⟩ <;>
    simp only [rotatedRect, Set.mem_ofPred_eq, Tile.box, Bool.false_eq_true, ↓reduceIte,
      rotate, quarter, neg_mul, Complex.neg_re, Complex.neg_im, Complex.I_mul_re,
      Complex.I_mul_im, Complex.sub_re, Complex.sub_im, neg_neg, abs_neg, Tile.pad,
      add_zero] at h ⊢ <;> constructor <;> linarith [h.1, h.2]

private theorem endpoint_dist {v v' : T.V} (h : T.G.Adj v v')
    (hz : z ∈ closedSeg (T.pos v) (T.pos v')) :
    ‖T.pos v - z‖ ≤ T.dMax ∧ ‖T.pos v' - z‖ ≤ T.dMax := by
  obtain ⟨t, ht, ht', rfl⟩ := hz
  have h₁ : T.pos v - (((1-t : ℝ) : ℂ) * T.pos v + (t : ℂ) * T.pos v') =
      (t : ℂ) * (T.pos v - T.pos v') := by push_cast; ring
  have h₂ : T.pos v' - (((1-t : ℝ) : ℂ) * T.pos v + (t : ℂ) * T.pos v') =
      ((1-t : ℝ) : ℂ) * (T.pos v' - T.pos v) := by push_cast; ring
  rw [h₁, h₂, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ht, Real.norm_of_nonneg (sub_nonneg.mpr ht')]
  exact ⟨(mul_le_of_le_one_left (norm_nonneg _) ht').trans (T.edge_dist_le_dMax h),
    (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans (T.edge_dist_le_dMax h.symm)⟩

private theorem Tile.inside (k : Tile) (S : Finset T.V) (hw : 0 ≤ (k.box E).ratio * (k.box E).side)
    (h : ∀ v v', T.G.Adj v v' → k.pad T.dMax (E.atSite v) → v ∈ S) :
    (k.box E).Inside T S := by
  have near (v v' : T.V) (hadj : T.G.Adj v v') (z : ℂ) (hd : ‖T.pos v - z‖ ≤ T.dMax)
      (hz : z ∈ rotatedRect (k.box E).angle (k.box E).center
        ((k.box E).ratio * (k.box E).side) (k.box E).side) : v ∈ S := by
    apply h v v' hadj
    have hd' : ‖E.atSite v - E.view z‖ ≤ T.dMax := by
      rwa [Window.atSite, E.view_dist]
    have hx := abs_le.mp ((Complex.abs_re_le_norm _).trans hd')
    have hy := abs_le.mp ((Complex.abs_im_le_norm _).trans hd')
    have hx' := abs_le.mp (k.locate hz).1
    have hy' := abs_le.mp (k.locate hz).2
    simp only [Complex.sub_re, Complex.sub_im] at hx hy
    unfold Tile.pad
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  have h' := div_nonneg hw (show (0 : ℝ) ≤ 2 by norm_num)
  exact ⟨fun v v' ha hz => near v v' ha _ (by rw [sub_self, norm_zero]; exact T.dMax_nonneg) hz,
    fun v v' ha z hseg hz => near v v' ha z (endpoint_dist ha hseg).1
      ⟨by rw [hz.1, abs_neg, abs_of_nonneg h'], hz.2⟩,
    fun v v' ha z hseg hz => near v' v ha.symm z (endpoint_dist ha hseg).2
      ⟨by rw [hz.1, abs_of_nonneg h'], hz.2⟩⟩

private def Drawn (E : Window T) (A : Set T.V) (k : Tile) : Prop :=
  if k.vertical then
    ∃ f, V E A (k.X-k.unit) (k.X+k.unit) (k.Y-k.ratio*k.unit) (k.Y+k.ratio*k.unit) f
  else
    ∃ f, H E A (k.X-k.ratio*k.unit) (k.X+k.ratio*k.unit) (k.Y-k.unit) (k.Y+k.unit) f

private theorem drawn_hor {ρ : ℝ} (h : Drawn E A (hor X Y ρ u)) :
    ∃ f, H E A (X-ρ*u) (X+ρ*u) (Y-u) (Y+u) f := h

private theorem drawn_ver {ρ : ℝ} (h : Drawn E A (ver X Y ρ u)) :
    ∃ f, V E A (X-u) (X+u) (Y-ρ*u) (Y+ρ*u) f := h

private theorem Tile.draw (k : Tile) {S : Finset T.V} (hi : (k.box E).Inside T S)
    (hw : 0 ≤ (k.box E).ratio * (k.box E).side)
    (ha : ∀ v ∈ S, ω v = c → v ∈ A) (hc : ω ∈ (k.box E).crossing T c) :
    Drawn E A k := by
  obtain ⟨γ, hγ, h₀, h₁, hl⟩ := (k.box E).trace (D := E) hi hc hw ha
  rcases k with ⟨_ | _, X, Y, ρ, u⟩ <;>
    simp only [Drawn, Tile.box, Bool.false_eq_true, ↓reduceIte, rectLeftSide, rectRightSide,
      rotatedRect, Set.mem_ofPred_eq, quarter, rotate, neg_mul, Complex.neg_re, Complex.neg_im,
      Complex.I_mul_re, Complex.I_mul_im, Complex.sub_re, Complex.sub_im, neg_neg, abs_neg] at h₀ h₁ hl ⊢
  · refine ⟨_, hγ, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply]; linarith [h₀.1]
    · simp only [Function.comp_apply]; linarith [h₁.1]
    intro t ht
    simp only [Function.comp_apply]
    constructor <;> linarith [abs_le.mp (hl t ht).2]
  · refine ⟨_, hγ, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply]; linarith [h₀.1]
    · simp only [Function.comp_apply]; linarith [h₁.1]
    intro t ht
    simp only [Function.comp_apply]
    constructor <;> linarith [abs_le.mp (hl t ht).2]

def ringTiles (z : ℂ) (u : ℝ) : List Tile :=
  [hor z.re (z.im-3*u) 4 u, hor z.re (z.im+3*u) 4 u,
    ver (z.re-3*u) z.im 4 u, ver (z.re+3*u) z.im 4 u]

private theorem drawn_frame (hu : 0 < u) (hd : ∀ k ∈ ringTiles z u, Drawn E A k) :
    Frame E A z u := by
  obtain ⟨d, hd'⟩ := drawn_hor (hd (hor z.re (z.im-3*u) 4 u) (by simp [ringTiles]))
  obtain ⟨t, ht⟩ := drawn_hor (hd (hor z.re (z.im+3*u) 4 u) (by simp [ringTiles]))
  obtain ⟨l, hl⟩ := drawn_ver (hd (ver (z.re-3*u) z.im 4 u) (by simp [ringTiles]))
  obtain ⟨h, hh⟩ := drawn_ver (hd (ver (z.re+3*u) z.im 4 u) (by simp [ringTiles]))
  convert make_frame (E := E) (A := A) (z := z) (l := l) (h := h) (d := d) (t := t) hu
    (by convert hd' using 1 <;> ring) (by convert ht using 1 <;> ring)
    (by convert hl using 1 <;> ring) (by convert hh using 1 <;> ring)

/-! ## Actual wiring at both ends of the annulus -/

def east (u : ℝ) : ℂ := ⟨64*u,48*u⟩
def west (u : ℝ) : ℂ := ⟨-64*u,48*u⟩
def north (u : ℝ) : ℂ := ⟨0,80*u⟩

def blackTiles (a b : ℝ) : List Tile :=
  [ver (-64*a) (-16*a) 64 a, ver (64*a) (-16*a) 64 a, hor 0 (-72*a) 72 a,
    hor (-352*b) (48*b) 288 b, hor (352*b) (48*b) 288 b] ++
  ringTiles (west a) a ++ ringTiles (east a) a ++ ringTiles (west b) b ++ ringTiles (east b) b

def whiteTiles (a b : ℝ) : List Tile :=
  [ver 0 (16*a) 64 a, ver 0 (360*b) 280 b] ++
  ringTiles (north a) a ++ ringTiles (north b) b

/-- A monochromatic connection between small port neighborhoods.
It is free to wind and to meet other paths of the same color. -/
def Lands (E : Window T) (A : Set T.V) (a b : ℝ) (port : ℝ → ℂ) : Prop :=
  ∃ p q, Link E A p q ∧ gap (port a) p ≤ a ∧ gap (port b) q ≤ b

private theorem Lands.attach {port : ℝ → ℂ} {m n : ℂ}
    (h : Lands E A a b port) (ha : 0 < a) (hb : 2*a ≤ b)
    (hsep : 20*b ≤ (port b).im - (port a).im)
    (hfa : Frame E A (port a) a) (hfb : Frame E A (port b) b)
    (hi : Link E A p m) (ho : Link E A q n)
    (hp : gap (port a) p ≤ a) (hm : 4*a ≤ gap (port a) m)
    (hq : gap (port b) q ≤ b) (hn : 4*b ≤ gap (port b) n) : Link E A m n := by
  obtain ⟨x, y, hxy, hx, hy⟩ := h
  have h₁ : 4*a ≤ gap (port a) y :=
    le_trans (le_trans (by linarith [abs_le.mp (max_le_iff.mp hy).2] :
      4*a ≤ y.im - (port a).im) (le_abs_self _)) (le_max_right _ _)
  have h₂ : 4*b ≤ gap (port b) x :=
    le_trans (le_trans (by linarith [abs_le.mp (max_le_iff.mp hx).2] :
      4*b ≤ -(x.im - (port b).im)) (neg_le_abs _)) (le_max_right _ _)
  exact hi.symm.trans ((hfa.connect hi hxy hp hm hx h₁).trans
    (hxy.trans ((hfb.connect hxy.symm ho hy h₂ hq hn).trans ho)))

private theorem gap_re (h : u ≤ |p.re - z.re|) : u ≤ gap z p := h.trans (le_max_left _ _)
private theorem gap_im (h : u ≤ |p.im - z.im|) : u ≤ gap z p := h.trans (le_max_right _ _)

/-- Join both side arms to the lower bridge, and extend to the two vertical exits. -/
private theorem black_link (ha : 0 < a) (hb : 2*a ≤ b)
    (hl : Lands E A a b west) (hr : Lands E A a b east)
    (h : ∀ k ∈ blackTiles a b, Drawn E A k) :
    ∃ p q, Link E A p q ∧ p.re = -640*b ∧ q.re = 640*b := by
  have hb' : 0 < b := by linarith
  obtain ⟨l, ll⟩ := drawn_ver (h (ver (-64*a) (-16*a) 64 a) (by simp [blackTiles]))
  obtain ⟨k, kk⟩ := drawn_ver (h (ver (64*a) (-16*a) 64 a) (by simp [blackTiles]))
  obtain ⟨m, mm⟩ := drawn_hor (h (hor 0 (-72*a) 72 a) (by simp [blackTiles]))
  obtain ⟨f, ff⟩ := drawn_hor (h (hor (-352*b) (48*b) 288 b) (by simp [blackTiles]))
  obtain ⟨g, gg⟩ := drawn_hor (h (hor (352*b) (48*b) 288 b) (by simp [blackTiles]))
  have fl : Frame E A (west a) a := drawn_frame ha fun _ hk =>
    h _ (by simp only [blackTiles, List.mem_append]; tauto)
  have fr : Frame E A (east a) a := drawn_frame ha fun _ hk =>
    h _ (by simp only [blackTiles, List.mem_append]; tauto)
  have Fl : Frame E A (west b) b := drawn_frame hb' fun _ hk =>
    h _ (by simp only [blackTiles, List.mem_append]; tauto)
  have Fr : Frame E A (east b) b := drawn_frame hb' fun _ hk =>
    h _ (by simp only [blackTiles, List.mem_append]; tauto)
  have left : Link E A (l 0) (f 0) := by
    refine hl.attach ha hb (by simp only [west]; linarith) fl Fl
      (Link.symm ⟨l, ll.1, rfl, rfl⟩) (Link.symm ⟨f, ff.1, rfl, rfl⟩) ?_ ?_ ?_ ?_
    · simp only [gap, west, max_le_iff, abs_le]
      exact ⟨by constructor <;> linarith [ll.2.2.2 1 j1], by constructor <;> linarith [ll.2.2.1]⟩
    · apply gap_im; apply le_trans _ (neg_le_abs _)
      simp only [west]; linarith [ll.2.1]
    · simp only [gap, west, max_le_iff, abs_le]
      exact ⟨by constructor <;> linarith [ff.2.2.1], by constructor <;> linarith [ff.2.2.2 1 j1]⟩
    · apply gap_re; apply le_trans _ (neg_le_abs _)
      simp only [west]; linarith [ff.2.1]
  have right : Link E A (k 0) (g 1) := by
    refine hr.attach ha hb (by simp only [east]; linarith) fr Fr
      (Link.symm ⟨k, kk.1, rfl, rfl⟩) ⟨g, gg.1, rfl, rfl⟩ ?_ ?_ ?_ ?_
    · simp only [gap, east, max_le_iff, abs_le]
      exact ⟨by constructor <;> linarith [kk.2.2.2 1 j1], by constructor <;> linarith [kk.2.2.1]⟩
    · apply gap_im; apply le_trans _ (neg_le_abs _)
      simp only [east]; linarith [kk.2.1]
    · simp only [gap, east, max_le_iff, abs_le]
      exact ⟨by constructor <;> linarith [gg.2.1], by constructor <;> linarith [gg.2.2.2 0 j0]⟩
    · apply gap_re; apply le_trans _ (le_abs_self _)
      simp only [east]; linarith [gg.2.2.1]
  have ml := mm.meet ll (by linarith) (by linarith) (by linarith) (by linarith)
  have mk := mm.meet kk (by linarith) (by linarith) (by linarith) (by linarith)
  exact ⟨_, _, (ml.trans left).symm.trans (mk.trans right), by linarith [ff.2.1],
    by linarith [gg.2.2.1]⟩

/-- Extend the middle arm both below the cell center and to the top. -/
private theorem white_link (ha : 0 < a) (hb : 2*a ≤ b)
    (hm : Lands E A a b north) (h : ∀ k ∈ whiteTiles a b, Drawn E A k) :
    ∃ p q, Link E A p q ∧ p.im = -48*a ∧ q.im = 640*b := by
  have hb' : 0 < b := by linarith
  obtain ⟨f, ff⟩ := drawn_ver (h (ver 0 (16*a) 64 a) (by simp [whiteTiles]))
  obtain ⟨g, gg⟩ := drawn_ver (h (ver 0 (360*b) 280 b) (by simp [whiteTiles]))
  have fi : Frame E A (north a) a := drawn_frame ha fun _ hk =>
    h _ (by simp only [whiteTiles, List.mem_append]; tauto)
  have fo : Frame E A (north b) b := drawn_frame hb' fun _ hk =>
    h _ (by simp only [whiteTiles, List.mem_append]; tauto)
  refine ⟨f 0, g 1, ?_, by linarith [ff.2.1], by linarith [gg.2.2.1]⟩
  refine hm.attach ha hb (by simp only [north]; linarith) fi fo
    (Link.symm ⟨f, ff.1, rfl, rfl⟩) ⟨g, gg.1, rfl, rfl⟩ ?_ ?_ ?_ ?_
  · simp only [gap, north, max_le_iff, abs_le]
    exact ⟨by constructor <;> linarith [ff.2.2.2 1 j1], by constructor <;> linarith [ff.2.2.1]⟩
  · apply gap_im; apply le_trans _ (neg_le_abs _)
    simp only [north]; linarith [ff.2.1]
  · simp only [gap, north, max_le_iff, abs_le]
    exact ⟨by constructor <;> linarith [gg.2.2.2 0 j0], by constructor <;> linarith [gg.2.1]⟩
  · apply gap_im; apply le_trans _ (le_abs_self _)
    simp only [north]; linarith [gg.2.2.1]

/-! ## Color supports, including both outer endpoints of each crossing -/

def black (a b : ℝ) (w : ℂ) : Prop :=
  (59*a ≤ |w.re| ∧ |w.re| ≤ 69*a ∧ -82*a ≤ w.im ∧ w.im ≤ 53*a) ∨
  (|w.re| ≤ 74*a ∧ -74*a ≤ w.im ∧ w.im ≤ -70*a) ∨
  (59*b ≤ |w.re| ∧ |w.re| ≤ 642*b ∧ 43*b ≤ w.im ∧ w.im ≤ 53*b)

def white (a b : ℝ) (w : ℂ) : Prop :=
  (|w.re| ≤ 5*a ∧ -50*a ≤ w.im ∧ w.im ≤ 85*a) ∨
  (|w.re| ≤ 5*b ∧ 75*b ≤ w.im ∧ w.im ≤ 642*b)

private def work (a b : ℝ) (c : Bool) := if c then black a b else white a b
def tiles (a b : ℝ) (c : Bool) := if c then blackTiles a b else whiteTiles a b

private theorem apart (ha : 0 < a) (hb : 2*a ≤ b)
    (h : black a b w) (k : white a b w) : False := by
  rcases h with ⟨_,_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ <;>
    rcases k with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> linarith

private def Good (s R d : ℝ) (U : ℂ → Prop) (k : Tile) : Prop :=
  0 < k.ratio ∧ s ≤ 2*k.unit ∧ 2*k.unit ≤ R ∧
    s ≤ k.ratio*(2*k.unit) ∧ k.ratio*(2*k.unit) ≤ R ∧
    ∀ w, k.pad d w → U w

private theorem good_ring {k : Tile} {U : ℂ → Prop} {d : ℝ}
    (hu : 0 < u) (hd : d ≤ u) (hs : s ≤ u) (hr : 8*u ≤ R)
    (hz : ∀ w, gap z w ≤ 5*u → U w) (hk : k ∈ ringTiles z u) : Good s R d U k := by
  simp only [ringTiles, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [Good, hor, ver, Tile.pad, Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨by norm_num, by linarith, by linarith, by linarith, by linarith, ?_⟩ <;>
    rintro w ⟨hx, hy⟩ <;> apply hz <;>
    simp only [gap, max_le_iff, abs_le] at hx hy ⊢ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem near_either {u : ℝ} (h : gap (west u) w ≤ 5*u ∨ gap (east u) w ≤ 5*u) :
    59*u ≤ |w.re| ∧ |w.re| ≤ 69*u ∧ 43*u ≤ w.im ∧ w.im ≤ 53*u := by
  simp only [west, east, gap, max_le_iff, abs_le] at h
  have hp := abs_nonneg w.re
  rcases h with ⟨⟨_,_⟩,⟨_,_⟩⟩ | ⟨⟨_,_⟩,⟨_,_⟩⟩
  · exact ⟨le_trans (by linarith) (neg_le_abs _), abs_le.mpr ⟨by linarith, by linarith⟩,
      by linarith, by linarith⟩
  · exact ⟨le_trans (by linarith) (le_abs_self _), abs_le.mpr ⟨by linarith, by linarith⟩,
      by linarith, by linarith⟩

private theorem good_black {d : ℝ} (ha : 0 < a) (hb : 2*a ≤ b) (hd : d ≤ a)
    (hs : s ≤ a) (hr : 640*b = R) :
    ∀ k ∈ blackTiles a b, Good s R d (black a b) k := by
  subst R
  have fi (w : ℂ) (h : gap (west a) w ≤ 5*a ∨ gap (east a) w ≤ 5*a) : black a b w := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := near_either h
    exact Or.inl ⟨h₁,h₂,by linarith,h₄⟩
  have fo (w : ℂ) (h : gap (west b) w ≤ 5*b ∨ gap (east b) w ≤ 5*b) : black a b w := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := near_either h
    exact Or.inr (Or.inr ⟨h₁,by linarith,h₃,h₄⟩)
  intro k hk
  simp only [blackTiles, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with (((hk | hk) | hk) | hk) | hk
  · rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Good, hor, ver, Tile.pad, Bool.false_eq_true, ↓reduceIte] <;>
      refine ⟨by norm_num, by linarith, by linarith, by linarith, by linarith, ?_⟩ <;>
      rintro w ⟨hx,hy⟩ <;> rw [abs_le] at hx hy
    · exact Or.inl ⟨le_trans (by linarith) (neg_le_abs _), abs_le.mpr ⟨by linarith, by linarith⟩,
        by linarith, by linarith⟩
    · exact Or.inl ⟨le_trans (by linarith) (le_abs_self _), abs_le.mpr ⟨by linarith, by linarith⟩,
        by linarith, by linarith⟩
    · exact Or.inr (Or.inl ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
    · exact Or.inr (Or.inr ⟨le_trans (by linarith) (neg_le_abs _),
        abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
    · exact Or.inr (Or.inr ⟨le_trans (by linarith) (le_abs_self _),
        abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
  · exact good_ring ha hd hs (by linarith) (fun w h => fi w (.inl h)) hk
  · exact good_ring ha hd hs (by linarith) (fun w h => fi w (.inr h)) hk
  · exact good_ring (by linarith : 0 < b) (by linarith) (by linarith) (by linarith)
      (fun w h => fo w (.inl h)) hk
  · exact good_ring (by linarith : 0 < b) (by linarith) (by linarith) (by linarith)
      (fun w h => fo w (.inr h)) hk

private theorem good_white {d : ℝ} (ha : 0 < a) (hb : 2*a ≤ b) (hd : d ≤ a)
    (hs : s ≤ a) (hr : 640*b = R) :
    ∀ k ∈ whiteTiles a b, Good s R d (white a b) k := by
  subst R
  intro k hk
  simp only [whiteTiles, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with (hk | hk) | hk
  · rcases hk with rfl | rfl <;> simp only [Good, ver, Tile.pad, ↓reduceIte] <;>
      refine ⟨by norm_num, by linarith, by linarith, by linarith, by linarith, ?_⟩ <;>
      rintro w ⟨hx,hy⟩ <;> rw [sub_zero] at hx <;> rw [abs_le] at hy
    · exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
  · refine good_ring ha hd hs (by linarith) ?_ hk
    intro w hw
    simp only [gap, north, max_le_iff, sub_zero] at hw
    exact Or.inl ⟨hw.1, by linarith [abs_le.mp hw.2], by linarith [abs_le.mp hw.2]⟩
  · refine good_ring (by linarith : 0 < b) (by linarith) (by linarith) (by linarith) ?_ hk
    intro w hw
    simp only [gap, north, max_le_iff, sub_zero] at hw
    exact Or.inr ⟨hw.1, by linarith [abs_le.mp hw.2], by linarith [abs_le.mp hw.2]⟩

/-- Three inner verticals and one bridge, three outer extensions, six four-sided frames. -/
def price (f : ℝ → ℝ) : ℝ := f 64 ^ 3 * f 72 * f 288 ^ 2 * f 280 * f 4 ^ 24

theorem price_pos {F : ℝ → ℝ} (h : ∀ ρ, 0 < ρ → 0 < F ρ) : 0 < price F := by
  have h₁ := h 64 (by norm_num)
  have h₂ := h 72 (by norm_num)
  have h₃ := h 288 (by norm_num)
  have h₄ := h 280 (by norm_num)
  have h₅ := h 4 (by norm_num)
  unfold price
  positivity

private theorem total_price (E : Window T) (a b : ℝ) (F : ℝ → ℝ) :
    price F = cost F ((blackTiles a b).map (Tile.box E)) *
      cost F ((whiteTiles a b).map (Tile.box E)) := by
  simp only [blackTiles, whiteTiles, ringTiles, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, Tile.box, hor, ver, cost, price]
  ring

/-! ## Only small neighborhoods of the opposite ports need clearance -/

/-- Union of closed squares of radius 16 in the max norm, about the ports of color c. -/
def pockets (c : Bool) (u : ℝ) (w : ℂ) : Prop :=
  if c then gap (east u) w ≤ 16*u ∨ gap (west u) w ≤ 16*u
  else gap (north u) w ≤ 16*u

def band (a b : ℝ) (w : ℂ) : Prop :=
  0 < w.im ∧ 79*a ≤ ‖w‖ ∧ ‖w‖ ≤ 81*b

def available (a b : ℝ) (c : Bool) (w : ℂ) : Prop :=
  band a b w ∧ ¬pockets (!c) a w ∧ ¬pockets (!c) b w

private theorem in_side (h : 48*u ≤ |w.re|) (k : |w.re| ≤ 80*u)
    (h' : 32*u ≤ w.im) (k' : w.im ≤ 64*u) : pockets true u w := by
  change gap (east u) w ≤ 16*u ∨ gap (west u) w ≤ 16*u
  rcases le_abs.mp h with h | h
  · left
    simp only [east, gap, max_le_iff, abs_le]
    exact ⟨⟨by linarith, by linarith [(abs_le.mp k).2]⟩, by constructor <;> linarith⟩
  · right
    simp only [west, gap, max_le_iff, abs_le]
    exact ⟨⟨by linarith [(abs_le.mp k).1], by linarith⟩, by constructor <;> linarith⟩

private theorem in_middle (h : |w.re| ≤ 16*u) (h' : 64*u ≤ w.im)
    (k' : w.im ≤ 96*u) : pockets false u w := by
  change gap (north u) w ≤ 16*u
  simp only [north, gap, max_le_iff, sub_zero]
  exact ⟨h, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem overlap (ha : 0 < a) (hb : 2*a ≤ b)
    (h : band a b w) (k : work a b c w) : pockets c a w ∨ pockets c b w := by
  obtain ⟨hy, hlo, hhi⟩ := h
  have hsq : ‖w‖ ^ 2 = |w.re| ^ 2 + w.im ^ 2 := by
    rw [sq_abs, Complex.sq_norm, Complex.normSq_apply]; ring
  have hb' : 0 < b := by linarith
  cases c
  · change white a b w at k
    rcases k with ⟨hx,_,ht⟩ | ⟨hx,hd,_⟩
    · have hm := Complex.norm_le_abs_re_add_abs_im w
      rw [abs_of_pos hy] at hm
      exact .inl (in_middle (by linarith) (by linarith) (by linarith))
    · have hm := Complex.abs_im_le_norm w
      rw [abs_of_pos hy] at hm
      exact .inr (in_middle (by linarith) (by linarith) (by linarith))
  · change black a b w at k
    rcases k with ⟨h₁,h₂,_,h₄⟩ | ⟨_,_,ht⟩ | ⟨h₁,_,h₃,h₄⟩
    · left
      apply in_side (by linarith) (by linarith) _ (by linarith)
      by_contra! h'
      have hr := pow_le_pow_left₀ (by positivity) hlo 2
      have hx := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
      have hy' := pow_le_pow_left₀ hy.le h'.le 2
      nlinarith only [hr, hx, hy', hsq, sq_pos_of_pos ha]
    · linarith
    · right
      apply in_side (by linarith) _ (by linarith) (by linarith)
      by_contra! h'
      have hr := pow_le_pow_left₀ (norm_nonneg _) hhi 2
      have hx := pow_le_pow_left₀ (by positivity) h'.le 2
      have hy' := pow_le_pow_left₀ (by positivity) h₃ 2
      nlinarith only [hr, hx, hy', hsq, sq_pos_of_pos hb']

private theorem available.away (ha : 0 < a) (hb : 2*a ≤ b) (h : available a b c w) :
    ¬work a b (!c) w := by
  intro k
  exact (overlap ha hb h.1 k).elim h.2.1 h.2.2

def port : Fin 3 → ℝ → ℂ := ![east, north, west]

def coord (φ : ℝ) (z p : ℂ) : ℂ := Complex.exp (-(φ * Complex.I)) * (p - z)

/-- A geometric condition on the arm sites alone. Other colors are unrestricted
away from the two collars, and unused sites have no prescribed colors. -/
def Clear (T : PeriodicTriangulation) (φ : ℝ) (z : ℂ) (a b : ℝ) (c : Bool) (l : List T.V) : Prop :=
  ∀ v ∈ l, ¬pockets (!c) a (coord φ z (T.pos v)) ∧ ¬pockets (!c) b (coord φ z (T.pos v))

/-- Exterior arms at the two landing radii. There is no continuation condition,
no fence event, and no constraint on which way the paths approach their tips. -/
def prepared (T : PeriodicTriangulation) (φ : ℝ) (z : ℂ) (a b : ℝ) : Set (T.V → Bool) :=
  {ω | ∀ i : Fin 3, ∃ l : List T.V,
    IsArmIn T {p | p - z ∈ rotHalfPlane φ} (word3BWB i) z (80*a) (80*b) ω l ∧
    (∀ v ∈ l.head?, gap (port i a) (coord φ z (T.pos v)) ≤ a) ∧
    (∀ v ∈ l.getLast?, gap (port i b) (coord φ z (T.pos v)) ≤ b) ∧
    Clear T φ z a b (word3BWB i) l}

private theorem norm_coord (φ : ℝ) (z p : ℂ) : ‖coord φ z p‖ = ‖p - z‖ := by
  rw [coord, norm_mul, show -(φ * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I by simp,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem arm_band {l : List T.V} {φ : ℝ} {v : T.V}
    (ha : 0 < a) (hb : 2*a ≤ b) (hd : T.dMax ≤ a)
    (h : IsArmIn T {p | p - z ∈ rotHalfPlane φ} c z (80*a) (80*b) ω l)
    (hv : v ∈ l) : band a b (coord φ z (T.pos v)) := by
  have hm := ArmLanding.mem_annulus_of_arm (isArmInWithDefects_empty_iff.mpr h)
    (by linarith) hv
  obtain ⟨_, lo, hi⟩ := Finset.mem_filter.mp hm
  refine ⟨(h.choose_spec.2.2.1 v hv).2, ?_⟩
  rw [norm_coord]
  constructor <;> linarith

/-! ## The common window and its translated view -/

/-- Changing the origin leaves the support and the selection scale fixed. -/
def window (T : PeriodicTriangulation) (φ : ℝ) (z : ℂ) (b : ℝ) : Window T :=
  ⟨z, φ, T.ballVertsFinset 0 (2000*b), 320*b⟩

variable {φ : ℝ}

def Placed (q x : ℂ) (a b : ℝ) : Prop :=
  |q.re| ≤ 160*b ∧ |q.im| ≤ 160*b ∧ |q.re-x.re| ≤ a ∧
    38*a ≤ q.im-x.im ∧ q.im-x.im ≤ 42*a

private theorem placed (ha : 0 < a) (hd : T.dLambda ≤ a)
    (hx : |x.re| + 5 * (32*a) ≤ 640*b / 4) (hy : |x.im| + 5 * (32*a) ≤ 640*b / 4)
    (hn : Near (window T φ 0 b) x.re (x.im + 6*(32*a)/5) z) :
    Placed (coord φ 0 z) x a b := by
  have hn' : |(coord φ 0 z).re-x.re| ≤ T.dLambda ∧
      x.im + 6*(32*a)/5 + T.dLambda ≤ (coord φ 0 z).im ∧
      (coord φ 0 z).im ≤ x.im + 6*(32*a)/5 + 3*T.dLambda := hn
  have hΛ : 0 ≤ T.dLambda := by unfold PeriodicTriangulation.dLambda; positivity
  obtain ⟨e,h,k⟩ := hn'
  have h₁ := abs_le.mp e
  have h₂ := abs_le.mp (show |x.re| ≤ 160*b - 160*a by linarith)
  have h₃ := abs_le.mp (show |x.im| ≤ 160*b - 160*a by linarith)
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    e.trans hd, by linarith, by linarith⟩

private theorem in_window {v v' : T.V} (hb : 0 < b)
    (hq : Placed (coord φ 0 z) x a b) (h : T.G.Adj v v')
    (hw : ‖coord φ z (T.pos v)‖ ≤ 700*b) : v ∈ (window T φ z b).sites := by
  have hq' := Complex.norm_le_abs_re_add_abs_im (coord φ 0 z)
  rw [norm_coord] at hw hq'
  apply T.mem_ballVertsFinset_of_adj _ _ h
  have ht := norm_add_le (T.pos v - z) (z - 0)
  rw [sub_add_sub_cancel] at ht
  linarith [hq.1, hq.2.1]

private theorem work_bound (ha : 0 < a) (hb : 2*a ≤ b) (h : work a b c w) :
    ‖w‖ ≤ 700*b := by
  apply (Complex.norm_le_abs_re_add_abs_im w).trans
  rw [← le_sub_iff_add_le', abs_le]
  cases c
  · change white a b w at h
    rcases h with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> constructor <;> linarith
  · change black a b w at h
    rcases h with ⟨_,_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩ <;> constructor <;> linarith

private def allowed (E : Window T) (a b : ℝ) (ω : T.V → Bool) (c : Bool) : Set T.V :=
  {v | v ∈ ink E ω c ∧ (work a b c (E.atSite v) ∨ band a b (E.atSite v))}

private theorem black_restriction (ha : 0 < a) (hb : 2*a ≤ b) (hq : Placed q x a b)
    (h : black a b w ∨ band a b w) :
    |(q + w).im| ≤ 320*b ∧
      (q + w ∈ openDisk x (9*(32*a)/2) ∨ x.im + 32*a ≤ (q + w).im) := by
  obtain ⟨_, hy, hx, hlo, hhi⟩ := hq
  have he := abs_le.mp hy
  have hm : -82*a ≤ w.im ∧ w.im ≤ 81*b := by
    rcases h with (⟨_,_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩) | ⟨hw,_,hw'⟩
    · constructor <;> linarith
    · constructor <;> linarith
    · constructor <;> linarith
    · exact ⟨by linarith, (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hw')⟩
  constructor
  · rw [Complex.add_im, abs_le]; constructor <;> linarith
  rw [Complex.add_im]
  by_cases h' : x.im + 32*a ≤ q.im + w.im
  · exact .inr h'
  have hx' : |w.re| ≤ 74*a := by
    rcases h with (⟨_,_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_,_⟩) | ⟨_,_,_⟩ <;> linarith
  left
  change ‖q + w - x‖ < 9*(32*a)/2
  apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
  rw [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
  have hl : |q.re + w.re - x.re| ≤ 75*a :=
    abs_le.mpr ⟨by linarith [abs_le.mp hx, abs_le.mp hx'], by linarith [abs_le.mp hx, abs_le.mp hx']⟩
  have hv : |q.im + w.im - x.im| ≤ 44*a := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

private theorem white_restriction (ha : 0 < a) (hb : 2*a ≤ b) (hq : Placed q x a b)
    (h : white a b w ∨ band a b w) : |(q + w).re| ≤ 320*b := by
  have hm : |w.re| ≤ 81*b := by
    rcases h with (⟨_,_,_⟩ | ⟨_,_,_⟩) | ⟨_,_,hw⟩
    · linarith
    · linarith
    · exact (Complex.abs_re_le_norm _).trans hw
  rw [Complex.add_re]
  exact (abs_add_le _ _).trans (by linarith [hq.1])

private theorem shift_site (T : PeriodicTriangulation) (φ : ℝ) (z : ℂ) (b : ℝ) (v : T.V) :
    (window T φ 0 b).atSite v = coord φ 0 z + (window T φ z b).atSite v := by
  simp only [Window.atSite, Window.view, window, coord]
  ring

private theorem shift_trace {B : Set T.V} (hf : Trace (window T φ z b) A f) (h : A ⊆ B) :
    Trace (window T φ 0 b) B (fun t => coord φ 0 z + f t) := by
  refine ⟨continuousOn_const.add hf.1, ?_⟩
  intro t ht
  obtain ⟨i, hi, j, hj, hadj, s, hs, hs', he⟩ := hf.2 t ht
  refine ⟨_, h hi, _, h hj, hadj, s, hs, hs', ?_⟩
  simp only [he, shift_site T φ z b i, shift_site T φ z b j]
  push_cast
  ring

private theorem strip {g : ℂ → ℝ} {M : ℝ} (hf : Trace D A f)
    (hg : ∀ (u v : ℂ) (s : ℝ), g (((1-s : ℝ) : ℂ)*u + (s : ℂ)*v) = (1-s)*g u + s*g v)
    (h : ∀ v ∈ A, |g (D.atSite v)| ≤ M) (t : ℝ) (ht : t ∈ J) :
    -M ≤ g (f t) ∧ g (f t) ≤ M := by
  obtain ⟨i, hi, j, hj, _, s, hs, hs', he⟩ := hf.2 t ht
  rw [he, hg]
  obtain ⟨i₁,i₂⟩ := abs_le.mp (h i hi)
  obtain ⟨j₁,j₂⟩ := abs_le.mp (h j hj)
  exact ⟨by linarith [mul_le_mul_of_nonneg_left i₁ (sub_nonneg.mpr hs'),
    mul_le_mul_of_nonneg_left j₁ hs],
    by linarith [mul_le_mul_of_nonneg_left i₂ (sub_nonneg.mpr hs'), mul_le_mul_of_nonneg_left j₂ hs]⟩

private theorem paths (ha : 0 < a) (hb : 2*a ≤ b) (hq : Placed (coord φ 0 z) x a b)
    (hblack : ∃ p q, Link (window T φ z b) (allowed (window T φ z b) a b ω true) p q ∧
      p.re = -640*b ∧ q.re = 640*b)
    (hwhite : ∃ p q, Link (window T φ z b) (allowed (window T φ z b) a b ω false) p q ∧
      p.im = -48*a ∧ q.im = 640*b) :
    ω ∈ threePaths (window T φ 0 b) true x (32*a) := by
  have h₁ := abs_le.mp hq.1
  have h₂ := abs_le.mp hq.2.1
  obtain ⟨_, _, ⟨f, hf, rfl, rfl⟩, fl, fr⟩ := hblack
  obtain ⟨_, _, ⟨g, hg, rfl, rfl⟩, gd, gt⟩ := hwhite
  constructor
  · let B := {v | v ∈ allowed (window T φ z b) a b ω true}
    have htr := shift_trace hf (Set.Subset.refl B)
    refine ⟨_, ⟨htr.1, fun t ht => track_mono _ ?_ (htr.2 t ht)⟩, ?_, ?_, ?_⟩
    · intro v hv
      refine ⟨hv.1, ?_⟩
      rw [shift_site T φ z b v]
      exact (black_restriction ha hb hq hv.2).2
    · change (coord φ 0 z).re + (f 0).re ≤ -(320*b)
      linarith
    · change 320*b ≤ (coord φ 0 z).re + (f 1).re
      linarith
    · apply strip (g := Complex.im) htr (by intro u v s; simp)
      intro v hv
      rw [shift_site T φ z b v]
      exact (black_restriction ha hb hq hv.2).1
  · have htr := shift_trace hg (Set.Subset.refl _)
    refine ⟨coord φ 0 z + g 0, ⟨?_, _, ⟨htr.1, fun t ht => track_mono _
      (A := allowed (window T φ z b) a b ω false)
      (fun _ hv => hv.1) (htr.2 t ht)⟩, rfl, ?_, ?_⟩, ?_⟩
    · change -(320*b) ≤ (coord φ 0 z).im + (g 0).im
      linarith
    · change 320*b ≤ (coord φ 0 z).im + (g 1).im
      linarith
    · apply strip (g := Complex.re) htr (by intro u v s; simp)
      intro v hv
      rw [shift_site T φ z b v]
      exact white_restriction ha hb hq hv.2
    · rw [Complex.add_im]
      linarith [hq.2.2.2.2]

/-! ## Layout, witness selection and the local Harris--FKG step -/

def zone (a b : ℝ) (w : ℂ) : Option Bool :=
  if black a b w then some true else if white a b w then some false else none

/-- The two black arms can use one common witness set. -/
def layout (E : Window T) (a b : ℝ) : Layout T where
  active := E.sites
  zone v := zone a b (E.atSite v)
  witnesses c := {S |
    (∀ v ∈ S, v ∈ E.sites ∧ available a b c (E.atSite v)) ∧
    ∀ i : Fin 3, word3BWB i = c → Lands E (↑S) a b (port i)}
  boxes c := (tiles a b c).map (Tile.box E)

private theorem zone_of_work (ha : 0 < a) (hb : 2*a ≤ b) (h : work a b c w) :
    zone a b w = some c := by
  cases c
  · change white a b w at h
    simp [zone, h, show ¬black a b w from fun k => apart ha hb k h]
  · change black a b w at h
    simp [zone, h]

private theorem work_of_zone (h : zone a b w = some c) : work a b c w := by
  unfold zone at h
  split at h
  · cases h; assumption
  split at h
  · cases h; assumption
  · contradiction

private theorem support (E : Window T) (ha : 0 < a) (hb : 2*a ≤ b) :
    ∀ c, ∀ S ∈ (layout E a b).witnesses c,
      S ⊆ (layout E a b).sites none ∪ (layout E a b).sites (some c) := by
  intro c S hS v hv
  obtain ⟨hs, hw⟩ := hS.1 v hv
  apply Finset.mem_union.mpr
  cases h : zone a b (E.atSite v) with
  | none => exact Or.inl (Finset.mem_filter.mpr ⟨hs,h⟩)
  | some d =>
    have he : d = c := by
      by_contra hn
      have h' : d = (!c) := by cases c <;> cases d <;> first | rfl | contradiction
      rw [h'] at h
      exact hw.away ha hb (work_of_zone h)
    subst d
    exact Or.inr (Finset.mem_filter.mpr ⟨hs,h⟩)

private theorem rects (ha : 0 < a) (hb : 2*a ≤ b) (hd : T.dMax ≤ a) (hs₀ : 0 ≤ s) (hs : s ≤ a)
    (hq : Placed (coord φ 0 z) x a b) :
    let L := layout (window T φ z b) a b
    ∀ c, ∀ k ∈ L.boxes c, k.Fits s (640*b) ∧ k.Inside T (L.sites (some c)) := by
  intro L c k hk
  obtain ⟨tile, ht, rfl⟩ := List.mem_map.mp hk
  have hg : Good s (640*b) T.dMax (work a b c) tile := by
    cases c
    · exact good_white ha hb hd hs rfl tile ht
    · exact good_black ha hb hd hs rfl tile ht
  obtain ⟨hr,hl,hu,hl',hu',hw⟩ := hg
  refine ⟨⟨hr,hl,hu,hl',hu'⟩, tile.inside _ ?_ ?_⟩
  · exact hs₀.trans hl'
  · intro v v' hadj hp
    exact Finset.mem_filter.mpr ⟨in_window (by linarith) hq hadj (work_bound ha hb (hw _ hp)),
      zone_of_work ha hb (hw _ hp)⟩

private theorem adjacent {l : List T.V} (hl : 2 ≤ l.length) (hw : IsVertexWalk T.G l)
    {v : T.V} (hv : v ∈ l) : ∃ v', T.G.Adj v v' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  cases i with
  | zero => exact ⟨_, hw 0 (by omega)⟩
  | succ i => exact ⟨_, (hw i hi).symm⟩

theorem prepared_subset (ha : 0 < a) (hb : 2*a ≤ b) (hd : T.dMax ≤ a)
    (hq : Placed (coord φ 0 z) x a b) :
    let L := layout (window T φ z b) a b
    prepared T φ z a b ⊆ L.outer true ∩ L.outer false := by
  intro L ω hω
  let E := window T φ z b
  suffices h : ∀ c, ω ∈ L.outer c from ⟨h true, h false⟩
  intro c
  let S := E.sites.filter fun v => available a b c (E.atSite v) ∧ ω v = c
  refine ⟨S, ⟨fun v hv => ⟨(Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2.1⟩,
    ?_⟩, fun _ hv => (Finset.mem_filter.mp hv).2.2⟩
  intro i hi
  subst c
  obtain ⟨l, hl, h₀, h₁, hclear⟩ := hω i
  have hband := fun v hv => arm_band ha hb hd hl (v := v) hv
  obtain ⟨hn, _, hw, hc, _⟩ := hl
  have hmem (v : T.V) (hv : v ∈ l) : v ∈ S := by
    obtain ⟨v', hv'⟩ := adjacent hn hw hv
    have he := hband v hv
    exact Finset.mem_filter.mpr ⟨in_window (by linarith) hq hv' (he.2.2.trans (by linarith)),
      ⟨he,hclear v hv⟩, (hc v hv).1⟩
  obtain ⟨f, hf, ef, ef'⟩ := trace_of_walk E (A := ↑S) hn hw hmem
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine ⟨_, _, ⟨f, hf, ef, ef'⟩, ?_, ?_⟩
  · have h := h₀ _ (List.head?_eq_some_head hne)
    rw [List.head_eq_getElem] at h
    exact h
  · have h := h₁ _ (List.getLast?_eq_some_getLast hne)
    rw [List.getLast_eq_getElem] at h
    exact h

private theorem get_land (h : ω ∈ (layout E a b).outer c) (i : Fin 3)
    (hi : word3BWB i = c) : Lands E (allowed E a b ω c) a b (port i) := by
  obtain ⟨S, hS, hc⟩ := h
  obtain ⟨p,q,⟨f,hf,ef,ef'⟩,hp,hq⟩ := hS.2 i hi
  have hm : ↑S ⊆ allowed E a b ω c := fun v hv =>
    ⟨⟨(hS.1 v hv).1, hc v hv⟩, .inr (hS.1 v hv).2.1⟩
  exact ⟨p, q, ⟨f, ⟨hf.1, fun t ht => track_mono E hm (hf.2 t ht)⟩, ef, ef'⟩, hp, hq⟩

private theorem get_drawn (hs : 0 ≤ s) (h : ∀ k ∈ (layout E a b).boxes c,
    k.Fits s R ∧ k.Inside T ((layout E a b).sites (some c)))
    (hc : ω ∈ corridor T c ((layout E a b).boxes c)) :
    ∀ k ∈ tiles a b c, Drawn E (allowed E a b ω c) k := by
  have mem {l : List Box} (hh : ω ∈ corridor T c l) : ∀ k ∈ l, ω ∈ k.crossing T c := by
    induction l with
    | nil => simp
    | cons b l ih =>
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hh.1
      · exact ih hh.2 k hk
  intro k hk
  have hm : k.box E ∈ (layout E a b).boxes c := List.mem_map_of_mem hk
  obtain ⟨hfit, hi⟩ := h _ hm
  refine k.draw hi (hs.trans hfit.2.2.2.1) ?_ (mem hc _ hm)
  intro v hv hv'
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hv
  exact ⟨⟨h₁,hv'⟩, .inl (work_of_zone h₂)⟩

/-- The geometric implication for a cell. The exterior input and the entire list
of added crossings are separate events. -/
theorem join (ha : 0 < a) (hb : 2*a ≤ b) (hd : T.dMax ≤ a)
    (hq : Placed (coord φ 0 z) x a b) :
    let L := layout (window T φ z b) a b
    L.outer true ∩ L.outer false ∩ (corridor T true (L.boxes true) ∩
      corridor T false (L.boxes false)) ⊆ threePaths (window T φ 0 b) true x (32*a) := by
  intro L ω h
  obtain ⟨⟨hl,hm⟩,hl',hm'⟩ := h
  have hr := rects ha hb hd le_rfl ha.le hq
  exact paths ha hb hq (black_link ha hb (get_land hl 2 rfl) (get_land hl 0 rfl)
    (get_drawn le_rfl (hr true) hl')) (white_link ha hb (get_land hm 1 rfl)
      (get_drawn le_rfl (hr false) hm'))

/-! ## Transport from a boundary point and uniform packing -/

variable {η : ℝ} {F : ℝ → ℝ}

theorem shift_prepared (k : ℤ × ℤ) :
    shiftConfig T k ⁻¹' prepared T φ z a b ⊆ prepared T φ (z + latticeVector T k) a b := by
  intro ω h i
  obtain ⟨l, hl, hi, ho, hc⟩ := h i
  have he (v : T.V) :
      coord φ (z + latticeVector T k) (T.pos (T.shiftV k v)) = coord φ z (T.pos v) := by
    rw [coord, shift_relative]; rfl
  have hn : l ≠ [] := List.ne_nil_of_length_pos (by have := hl.choose; omega)
  refine ⟨l.map (T.shiftV k), shift_local_arm k hl, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.head?_map, List.head?_eq_some_head hn, Option.map_some,
      Option.mem_some_iff] at hv
    subst v
    rw [he]; exact hi _ (List.head?_eq_some_head hn)
  · intro v hv
    simp only [List.getLast?_map, List.getLast?_eq_some_getLast hn, Option.map_some,
      Option.mem_some_iff] at hv
    subst v
    rw [he]; exact ho _ (List.getLast?_eq_some_getLast hn)
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    rw [he]; exact hc u hu

/-- Comparison at the original boundary only. The target consists solely of
unextended arm witnesses in the annulus of radii 80a and 80b. -/
def Exterior (T : PeriodicTriangulation) (η a b φ : ℝ) : Prop :=
  ∀ t : ℝ, let z := boundaryPoint φ t
    η * T.critMeasure.real (halfPlaneArmEvent T φ word3BWB z (3*(32*a)) (640*b)) ≤
      T.critMeasure.real (prepared T φ z a b)

private theorem translated (ha : 0 < a) (hb : 2*a ≤ b) (hd : T.dMax ≤ a)
    (hw : 3*(32*a) + T.dMax ≤ R)
    (h : ∀ t : ℝ, let z := boundaryPoint φ t
      η * T.critMeasure.real (halfPlaneArmEvent T φ word3BWB z (3*(32*a)) R) ≤
        T.critMeasure.real (prepared T φ z a b)) (t : ℝ) (k : ℤ × ℤ) :
    let z := boundaryPoint φ t + latticeVector T k
    η * T.critMeasure.real (localArms T φ word3BWB z (3*(32*a)) R) ≤
      T.critMeasure.real (prepared T φ z a b) := by
  have : IsProbabilityMeasure T.critMeasure := by
    unfold PeriodicTriangulation.critMeasure PeriodicTriangulation.percMeasure
    infer_instance
  have hp : DependsOnFinset (prepared T φ (boundaryPoint φ t) a b)
      (T.annulusVertsFinset (boundaryPoint φ t) (80*a - T.dMax) (80*b + T.dMax)) := by
    intro ω ω' he
    simp only [prepared, Set.mem_ofPred_eq, ArmLanding.arm_congr (by linarith : 80*a + T.dMax ≤ 80*b) he]
  dsimp only
  rw [← preimage_localArms, localArms_boundary, PeriodicTriangulation.critMeasure,
    percMeasure_shift_eq T halfParam k (ArmLanding.depends_halfPlane hw)]
  refine (h t).trans ?_
  rw [PeriodicTriangulation.critMeasure, ← percMeasure_shift_eq T halfParam k hp]
  have : IsProbabilityMeasure (T.percMeasure halfParam) := by
    unfold PeriodicTriangulation.percMeasure; infer_instance
  exact measureReal_mono (shift_prepared k)

theorem works (ha : 0 < a) (hb : 2*a ≤ b) (hd : T.dMax ≤ a) (hs₀ : 0 ≤ s) (hs : s ≤ a)
    (hq : Placed (coord φ 0 z) x a b) (F : ℝ → ℝ) {source : Set (T.V → Bool)}
    (h : η * T.critMeasure.real source ≤ T.critMeasure.real (prepared T φ z a b)) :
    (layout (window T φ z b) a b).Works halfParam s (640*b) F η (price F)
      source (threePaths (window T φ 0 b) true x (32*a)) := by
  have : IsProbabilityMeasure T.critMeasure := by
    unfold PeriodicTriangulation.critMeasure PeriodicTriangulation.percMeasure
    infer_instance
  exact ⟨support _ ha hb, rects ha hb hd hs₀ hs hq, (total_price _ a b F).le,
    h.trans (measureReal_mono (prepared_subset ha hb hd hq)), join ha hb hd hq⟩

/-- The selection window is allowed to extend beyond the source radius R.
The grid of centers continues to be determined by R. -/
theorem threeData_at (ha : 0 < a) (hb : 2*a ≤ b) (hd : T.dMax ≤ a) (hΛ : T.dLambda ≤ a)
    (hs₀ : 0 ≤ s) (hs : s ≤ a) (F : ℝ → ℝ) (hw : 3*(32*a) + T.dMax ≤ R) (hL : R ≤ 640*b)
    (h : ∀ t : ℝ, let z := boundaryPoint φ t
      η * T.critMeasure.real (halfPlaneArmEvent T φ word3BWB z (3*(32*a)) R) ≤
        T.critMeasure.real (prepared T φ z a b)) :
    ThreeData (window T φ 0 b) halfParam s (640*b) F η (price F) (32*a) R true := by
  intro x hx hy t k z hn
  have hp := placed ha hΛ (b := b) (x := x) (φ := φ) (by linarith) (by linarith) hn
  exact ⟨layout (window T φ z b) a b, works ha hb hd hs₀ hs hp
    F (translated ha hb hd hw h t k)⟩

theorem threeData (ha : 0 < a) (hb : 2*a ≤ b) (hd : T.dMax ≤ a) (hΛ : T.dLambda ≤ a)
    (hs₀ : 0 ≤ s) (hs : s ≤ a) (F : ℝ → ℝ) (h : Exterior T η a b φ) :
    ThreeData (window T φ 0 b) halfParam s (640*b) F η (price F) (32*a) (640*b) true :=
  threeData_at ha hb hd hΛ hs₀ hs F (by linarith) le_rfl h

def LandingEstimate (T : PeriodicTriangulation) : Prop :=
  ∃ η a₀ : ℝ, 0 < η ∧ ∀ a b : ℝ, a₀ ≤ a → 2*a ≤ b → ∀ φ, Exterior T η a b φ

/-- Exactly the three-arm conjunct of the critical cells, with the RSW cutoff R. -/
theorem cells (h : LandingEstimate T) (s : ℝ) (F : ℝ → ℝ)
    (hrsw : ∀ L, HasUniformEuclideanRSW T halfParam s L F) :
    ∃ η δ r₀ : ℝ, 0 < η ∧ 0 < δ ∧
      ∀ r R : ℝ, r₀ ≤ r → 40*r ≤ R → ∀ φ : ℝ,
        ∃ (D : Window T) (L : ℝ), D.angle = φ ∧ ThreeData D halfParam s L F η δ r R true := by
  obtain ⟨η,a₀,hη,he⟩ := h
  obtain ⟨hs,hF,_⟩ := hrsw 1
  have hΛ : 0 ≤ T.dLambda := by unfold PeriodicTriangulation.dLambda; positivity
  have hd := T.dMax_pos
  refine ⟨η, price F, 32 * max s a₀, hη, price_pos (fun ρ hρ => (hF ρ hρ).1), ?_⟩
  intro r R hr hR φ
  have ha : max s a₀ ≤ r/32 := by linarith
  obtain ⟨ha₁,ha₂⟩ := max_le_iff.mp ha
  have hb : 2*(r/32) ≤ R/640 := by linarith
  have hg := threeData (by linarith) hb (by linarith) (by linarith) (by linarith)
    ha₁ F (he _ _ ha₂ hb φ)
  rw [show 32*(r/32) = r by ring, show 640*(R/640) = R by ring] at hg
  exact ⟨_, _, rfl, hg⟩

/-- The three-arm part of the cell condition alone suffices. -/
theorem upper_of_cells (hBR : BollobasRiordanLR T)
    (h : ∀ (s : ℝ) (F : ℝ → ℝ), (∀ L, HasUniformEuclideanRSW T halfParam s L F) →
      ∃ η δ r₀ : ℝ, 0 < η ∧ 0 < δ ∧
        ∀ r R : ℝ, r₀ ≤ r → 40*r ≤ R → ∀ φ : ℝ,
          ∃ (D : Window T) (L : ℝ), D.angle = φ ∧ ThreeData D halfParam s L F η δ r R true) :
    ∃ C r₀ : ℝ, 0 < C ∧ 1 ≤ r₀ ∧ ∀ r R : ℝ, r₀ ≤ r → r ≤ R → ∀ φ : ℝ,
      alphaHalfPlane T halfParam φ word3BWB r R ≤ C * (r/R)^2 := by
  obtain ⟨s,F,_,_,hrsw⟩ := critical_uniform_rsw_of_br T hBR
  obtain ⟨η,δ,m,hη,hδ,hcell⟩ := h s F hrsw
  refine ⟨max 1600 (1600 / (η*δ)), max 1 (max (4*T.dMax) m), by positivity,
    le_max_left _ _, ?_⟩
  intro r R hr hR φ
  obtain ⟨h1,h₂⟩ := max_le_iff.mp hr
  obtain ⟨hd,hm⟩ := max_le_iff.mp h₂
  have hp : 0 < r := by linarith
  rcases le_total R (40*r) with hc | hc
  · exact (ArmCorridors.halfPlane_upper T halfParam hp hR hc φ word3BWB).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  obtain ⟨D,L,rfl,hD⟩ := hcell r R hm hc φ
  exact (hD.upper (hrsw L) hη hδ hp hd hc).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- Uniform in the rotation, base point and both radii. -/
theorem upper (hBR : BollobasRiordanLR T) (h : LandingEstimate T) :
    ∃ C r₀ : ℝ, 0 < C ∧ 1 ≤ r₀ ∧ ∀ r R : ℝ, r₀ ≤ r → r ≤ R → ∀ φ : ℝ,
      alphaHalfPlane T halfParam φ word3BWB r R ≤ C * (r/R)^2 :=
  upper_of_cells hBR (cells h)

/-! ## Reduce the exterior input to clearance for fixed separated arcs

The prescribed arcs are the same on both circles. Their centers are given by
the 3-4-5 triangle and the vertical direction. The angular half-width is 1/200.
-/

def direction (i : Fin 3) : ℝ := (port i 1).arg

private theorem unit_port (i : Fin 3) : ‖port i 1‖ = 80 := by
  have h : ‖port i 1‖ ^ 2 = 80 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    fin_cases i <;> norm_num [port, east, north, west]
  nlinarith [norm_nonneg (port i 1)]

private theorem port_im (i : Fin 3) : 48 ≤ (port i 1).im := by
  fin_cases i <;> norm_num [port, east, north, west]

private theorem cos_dir (i : Fin 3) : 80 * Real.cos (direction i) = (port i 1).re := by
  simpa only [direction, unit_port] using Complex.norm_mul_cos_arg (port i 1)

private theorem sin_dir (i : Fin 3) : 80 * Real.sin (direction i) = (port i 1).im := by
  simpa only [direction, unit_port] using Complex.norm_mul_sin_arg (port i 1)

private theorem direction_range (i : Fin 3) :
    1/2 ≤ direction i ∧ direction i ≤ Real.pi - 1/2 := by
  have hd : 0 ≤ direction i := Complex.arg_nonneg_iff.mpr (by linarith [port_im i])
  have hu : direction i ≤ Real.pi := (port i 1).arg_le_pi
  have hl := Real.abs_sin_sub_sin_le (direction i) 0
  rw [Real.sin_zero, sub_zero, sub_zero, abs_of_nonneg hd] at hl
  have hr := Real.abs_sin_sub_sin_le (direction i) Real.pi
  rw [Real.sin_pi, sub_zero, abs_sub_comm (direction i), abs_of_nonneg (sub_nonneg.mpr hu)] at hr
  have hs : 1/2 ≤ |Real.sin (direction i)| := by
    linarith [sin_dir i, port_im i, le_abs_self (Real.sin (direction i))]
  constructor <;> linarith

def arcs (i : Fin 3) : AngleArc where
  lo := direction i - 1/200
  hi := direction i + 1/200
  lo_nonneg := by linarith [(direction_range i).1]
  hi_le := by linarith [(direction_range i).2, Real.pi_pos]
  lo_lt_hi := by linarith

theorem arcs_separated : IsSeparatedHalfPlaneArcs (1/200) arcs := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro i
    obtain ⟨h₁,h₂⟩ := direction_range i
    simp only [arcs]
    exact ⟨by linarith, by linarith, by linarith⟩
  intro i j hij
  have he : (port j 1).re + 64 = (port i 1).re := by
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [port, east, north, west]
  have hc : Real.cos (direction j) + 4/5 = Real.cos (direction i) := by
    linarith [cos_dir i, cos_dir j]
  have h : direction i ≤ direction j := by
    by_contra! h
    have hd := Real.cos_le_cos_of_nonneg_of_le_pi
      (by linarith [(direction_range j).1] : 0 ≤ direction j)
      (by linarith [(direction_range i).2] : direction i ≤ Real.pi) h.le
    linarith
  have hh := Real.abs_cos_sub_cos_le (direction j) (direction i)
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hh
  simp only [arcs]
  linarith [abs_le.mp hh]

private theorem proj_error {d t ε : ℝ} {F : ℝ → ℝ}
    (hu : 0 ≤ u) (he : |d - 80*u| ≤ u/2) (hf : |F t| ≤ 1)
    (ht : |F t - F ε| ≤ 1/200) : |d * F t - u * (80 * F ε)| ≤ u := by
  have h₁ : |(d - 80*u) * F t| ≤ u/2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hf).trans he
  have h₂ : |80*u * (F t - F ε)| ≤ 80*u*(1/200) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 80*u)]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  rw [show d * F t - u * (80 * F ε) = (d - 80*u) * F t + 80*u * (F t - F ε) by ring]
  exact (abs_add_le _ _).trans (by linarith)

theorem near_of_arc {i : Fin 3} (hu : 0 ≤ u) (hw : 0 ≤ w.im)
    (he : |‖w‖ - 80*u| ≤ u/2)
    (hd : (arcs i).lo ≤ posAngle w ∧ posAngle w ≤ (arcs i).hi) :
    gap (port i u) w ≤ u := by
  have ht : |w.arg - direction i| ≤ 1/200 := by
    simp only [arcs, posAngle, ite_eq_left (Complex.arg_nonneg_iff.mpr hw)] at hd
    exact abs_le.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hx := proj_error hu he (Real.abs_cos_le_one w.arg)
    ((Real.abs_cos_sub_cos_le w.arg (direction i)).trans ht)
  have hy := proj_error hu he (Real.abs_sin_le_one w.arg)
    ((Real.abs_sin_sub_sin_le w.arg (direction i)).trans ht)
  have hre : (port i u).re = u * (port i 1).re := by
    fin_cases i <;> simp [port, east, west, north] <;> ring
  have him : (port i u).im = u * (port i 1).im := by
    fin_cases i <;> simp [port, east, west, north] <;> ring
  rw [Complex.norm_mul_cos_arg, cos_dir, ← hre] at hx
  rw [Complex.norm_mul_sin_arg, sin_dir, ← him] at hy
  exact max_le hx hy

private theorem radial_dist {v v' : T.V} (h : v' = v ∨ T.G.Adj v' v) (z : ℂ) :
    |‖T.pos v' - z‖ - ‖T.pos v - z‖| ≤ T.dMax := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  rcases h with rfl | h
  · rw [sub_self, norm_zero]; exact T.dMax_nonneg
  · exact T.edge_dist_le_dMax h

private theorem arm_tips {l : List T.V} {U : Set ℂ}
    (h : IsArmIn T U c z r R ω l) (hw : r + T.dMax ≤ R) :
    (∀ v ∈ l.head?, |‖T.pos v - z‖ - r| ≤ T.dMax) ∧
    (∀ v ∈ l.getLast?, |‖T.pos v - z‖ - R| ≤ T.dMax) := by
  have hm := fun v hv => (Finset.mem_filter.mp
    (ArmLanding.mem_annulus_of_arm (isArmInWithDefects_empty_iff.mpr h) hw (v := v) hv)).2
  obtain ⟨hl, _, _, _, _, ⟨u, hu, hu'⟩, w, hw, hw'⟩ := h
  have hn : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  constructor
  · intro v hv
    simp only [List.head?_eq_some_head hn, List.head_eq_getElem, Option.mem_some_iff] at hv
    subst v
    have hr := abs_le.mp (radial_dist hu z)
    have h' := hm (l[0]'(by omega)) (List.getElem_mem _)
    rw [abs_le]; constructor <;> linarith
  · intro v hv
    simp only [List.getLast?_eq_some_getLast hn, List.getLast_eq_getElem, Option.mem_some_iff] at hv
    subst v
    have hr := abs_le.mp (radial_dist hw z)
    have h' := hm (l[l.length - 1]'(by omega)) (List.getElem_mem _)
    rw [abs_le]; constructor <;> linarith

/-- The separated event with one extra avoidance condition on the same witnesses. -/
def cleared (T : PeriodicTriangulation) (φ t a b : ℝ) : Set (T.V → Bool) :=
  let z := boundaryPoint φ t
  {ω | ∃ l : Fin 3 → List T.V,
    (∀ i, IsArmIn T (rotHalfPlane φ) (word3BWB i) z (80*a) (80*b) ω (l i)) ∧
    (∀ i k, i ≠ k → ∀ v ∈ l i, v ∉ l k) ∧
    (∀ i, ∀ v ∈ (l i).head?, posAngle (coord φ z (T.pos v)) ∈ Set.Icc (arcs i).lo (arcs i).hi) ∧
    (∀ i, ∀ v ∈ (l i).getLast?, posAngle (coord φ z (T.pos v)) ∈ Set.Icc (arcs i).lo (arcs i).hi) ∧
    ∀ i, Clear T φ z a b (word3BWB i) (l i)}

theorem cleared_subset_separated (T : PeriodicTriangulation) (φ t a b : ℝ) :
    cleared T φ t a b ⊆ halfPlaneArmEventSeparated T φ word3BWB arcs arcs
      (boundaryPoint φ t) (80*a) (80*b) := by
  rintro ω ⟨l, hl, hd, hi, ho, _⟩
  exact ⟨l, hl, hd, hi, ho⟩

theorem cleared_subset_prepared {t : ℝ} (ha : 0 < a) (hb : 2*a ≤ b) (hd : 2*T.dMax ≤ a) :
    cleared T φ t a b ⊆ prepared T φ (boundaryPoint φ t) a b := by
  rintro ω ⟨l, hl, _, hi, ho, hc⟩ i
  have h : {p | p - boundaryPoint φ t ∈ rotHalfPlane φ} = rotHalfPlane φ := by
    ext p
    simp only [rotHalfPlane, Set.mem_ofPred_eq, boundaryPoint, mul_sub, undo_rotation,
      Complex.sub_im, Complex.ofReal_im, sub_zero]
  have h' : IsArmIn T {p | p - boundaryPoint φ t ∈ rotHalfPlane φ}
      (word3BWB i) (boundaryPoint φ t) (80*a) (80*b) ω (l i) := by
    rw [h]; exact hl i
  have hm (v : T.V) (hv : v ∈ l i) : 0 ≤ (coord φ (boundaryPoint φ t) (T.pos v)).im :=
    (show 0 < (coord φ (boundaryPoint φ t) (T.pos v)).im from (h'.choose_spec.2.2.1 v hv).2).le
  obtain ⟨h₀,h₁⟩ := arm_tips h' (by linarith)
  refine ⟨l i, h', ?_, ?_, hc i⟩
  · intro v hv
    apply near_of_arc ha.le (hm _ (List.mem_of_mem_head? hv)) _ (hi i v hv)
    rw [norm_coord]
    exact (h₀ v hv).trans (by linarith)
  · intro v hv
    apply near_of_arc (by linarith : 0 ≤ b) (hm _ (List.mem_of_mem_getLast? hv)) _ (ho i v hv)
    rw [norm_coord]
    exact (h₁ v hv).trans (by linarith)

/-- The remaining local probability question. For these fixed arcs, can one
require avoidance of the opposite port neighborhoods at bounded cost?
Both sides use exactly the same annulus, boundary point, colors and angles. -/
def Clearance (T : PeriodicTriangulation) : Prop :=
  ∃ q a₀ : ℝ, 0 < q ∧ ∀ a b : ℝ, a₀ ≤ a → 2*a ≤ b → ∀ φ t : ℝ,
    q * T.critMeasure.real (halfPlaneArmEventSeparated T φ word3BWB arcs arcs
      (boundaryPoint φ t) (80*a) (80*b)) ≤ T.critMeasure.real (cleared T φ t a b)

/-- Extension moves the source radius down to 48a. The upper product
inequality cuts at 80b without needing an outer-order-preserving truncation.
Only then do we enlarge the inner radius and prescribe the three arcs. -/
theorem landing_of_clearance (hsep : CriticalArmSepQMStatement T) (hcl : Clearance T) :
    LandingEstimate T := by
  obtain ⟨q,m,hq,hclear⟩ := hcl
  obtain ⟨c,C,n,_,hc,hcC,_,_,_,_,_,_,hhalf⟩ :=
    hsep (j := 3) (by decide) word3BWB (1/200) (1/200)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hC := hc.trans_le hcC
  have : IsProbabilityMeasure T.critMeasure := by
    unfold PeriodicTriangulation.critMeasure PeriodicTriangulation.percMeasure
    infer_instance
  refine ⟨q*c*c/C, max (max m n) (2*T.dMax), by positivity, ?_⟩
  intro a b ha hb φ t
  obtain ⟨hmn, hd⟩ := max_le_iff.mp ha
  obtain ⟨hm,hn⟩ := max_le_iff.mp hmn
  have ha' : 0 < a := by linarith [T.dMax_pos]
  obtain ⟨hS,hE,hQ,_⟩ := hhalf φ t
  let z := boundaryPoint φ t
  let P (r R : ℝ) := T.critMeasure.real (halfPlaneArmEvent T φ word3BWB z r R)
  have he : c * P (3*(32*a)) (640*b) ≤ P (48*a) (1280*b) := by
    have e := (hE (3*(32*a)) (640*b) (by linarith) (by linarith)).1
    rw [show 3*(32*a)/2 = 48*a by ring, show 2*(640*b) = 1280*b by ring] at e
    exact e
  have hq' : P (48*a) (1280*b) ≤ C * P (48*a) (80*b) * P (80*b) (1280*b) :=
    (hQ (48*a) (80*b) (1280*b) (by linarith) (by linarith) (by linarith)).2
  have hr : P (80*b) (1280*b) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hi : P (48*a) (80*b) ≤ P (80*a) (80*b) :=
    measureReal_mono (halfPlaneArmEvent_mono_inner (by linarith))
  have hcmp : c * P (3*(32*a)) (640*b) ≤ C * P (80*a) (80*b) :=
    (he.trans hq').trans ((mul_le_of_le_one_right (mul_nonneg hC.le measureReal_nonneg) hr).trans
      (mul_le_mul_of_nonneg_left hi hC.le))
  have hfin : q * (c * P (80*a) (80*b)) ≤ T.critMeasure.real (prepared T φ z a b) := by
    have hs := hS (80*a) (80*b) arcs arcs (by linarith) (by linarith)
      arcs_separated arcs_separated
    exact (mul_le_mul_of_nonneg_left hs hq.le).trans ((hclear a b hm hb φ t).trans
      (measureReal_mono (cleared_subset_prepared ha' hb hd)))
  change q*c*c/C * P (3*(32*a)) (640*b) ≤ T.critMeasure.real (prepared T φ z a b)
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  calc
    _ = q*c * (c * P (3*(32*a)) (640*b)) := by ring
    _ ≤ q*c * (C * P (80*a) (80*b)) := mul_le_mul_of_nonneg_left hcmp (by positivity)
    _ = q * (c * P (80*a) (80*b)) * C := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfin hC.le

theorem cells_of_clearance (hsep : CriticalArmSepQMStatement T) (hcl : Clearance T)
    (s : ℝ) (F : ℝ → ℝ) (hrsw : ∀ L, HasUniformEuclideanRSW T halfParam s L F) :
    ∃ η δ r₀ : ℝ, 0 < η ∧ 0 < δ ∧
      ∀ r R : ℝ, r₀ ≤ r → 40*r ≤ R → ∀ φ : ℝ,
        ∃ (D : Window T) (L : ℝ), D.angle = φ ∧ ThreeData D halfParam s L F η δ r R true :=
  cells (landing_of_clearance hsep hcl) s F hrsw

theorem upper_of_clearance (hBR : BollobasRiordanLR T)
    (hsep : CriticalArmSepQMStatement T) (hcl : Clearance T) :
    ∃ C r₀ : ℝ, 0 < C ∧ 1 ≤ r₀ ∧ ∀ r R : ℝ, r₀ ≤ r → r ≤ R → ∀ φ : ℝ,
      alphaHalfPlane T halfParam φ word3BWB r R ≤ C * (r/R)^2 :=
  upper hBR (landing_of_clearance hsep hcl)

end

end PercolationRSW.HalfPlanePacking.ThreePackingGeometry
