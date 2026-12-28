-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.ArmBridge

@[expose] public section

/-!
# From guarded landings to all the gluing estimates

Apply the same landing construction to the retained portions on the two
sides of an arbitrary cut. Independence comes from their deterministic
supports. Uniform RSW pays for the bridge even when one or both portions
are discarded. No gluing inequality or probability for the whole annulus
is assumed.
-/

namespace PercolationRSW.Annular

open MeasureTheory PeriodicTriangulation RadialArm

noncomputable section

variable {T : PeriodicTriangulation} {p : unitInterval} {θ : Parameters}
  {E F E' F' : Event T} {r R m a b s q δ η : ℝ} {x : ℂ} {H : Set ℂ}
  {j : ℕ} {word : Fin j → Bool} {I J : Fin j → AngleArc} {U : Ends j}
  {A : Family T} {angle : ℂ → ℝ}

theorem Long.map (h : Long p θ r R E F) (he : E' ⊆ E) (hf : F ⊆ F') :
    Long p θ r R E' F' := by
  have : IsProbabilityMeasure (T.percMeasure p) := by
    unfold PeriodicTriangulation.percMeasure
    infer_instance
  intro k d hw
  obtain ⟨l⟩ := h _ _ hw
  exact ⟨{ l with
    paid := (measureReal_mono he).trans l.paid
    finish := { l.finish with glue := l.finish.glue.trans hf } }⟩

namespace Bridge

def left (r m : ℝ) := if 256*r ≤ m/2 then m/2 else r

def right (R m : ℝ) := if 256*(4*m) ≤ R then 4*m else R

theorem spacing (hr : 0 < r) (hR : 256*r ≤ R) (hm : r/2 ≤ m) (hm' : m ≤ 2*R)
    (hp : 0 < δ) (hδ : T.dMax ≤ δ*r) (hmesh : 100*T.dMax ≤ r) :
    Spacing T δ r R (left r m) (right R m) ∧ right R m ≤ 1048576 * left r m := by
  have ha : r ≤ left r m := by unfold left; split <;> linarith
  have hm₁ : m ≤ 512 * left r m := by unfold left; split <;> linarith
  have hm₂ : right R m ≤ 1024 * m := by unfold right; split <;> linarith
  refine ⟨⟨hr, ha, ?_, ?_, ?_, hδ.trans (mul_le_mul_of_nonneg_left ha hp.le),
    hmesh.trans ha⟩, by linarith⟩
  · unfold left right
    split_ifs <;> linarith
  · unfold right
    split <;> linarith
  · unfold left right
    split_ifs <;> intros <;> first | contradiction | linarith

theorem long_piece (hr : 0 < r) (hu : 256*r ≤ R)
    (h : Long halfParam θ r R E (guarded T H x word U U δ r R)) :
    Landing halfParam θ r R E (piece T H x word U δ r R) := by
  rw [piece, ite_eq_right (show r ≠ R by linarith)]
  exact ⟨fun hh => False.elim (hh.not_ge hu), h⟩

theorem left_piece (hr : 0 < r) (hc : θ.mass ≤ 1)
    (h : 256*r ≤ m/2 → Long halfParam θ r (m/2) E (guarded T H x word U U δ r (m/2))) :
    Landing halfParam θ r (m/2) E (piece T H x word U δ r (left r m)) := by
  unfold left
  split
  · rename_i hu
    exact long_piece hr hu (h hu)
  · rename_i hu
    rw [piece, ite_eq_left rfl]
    exact Landing.short_certain (not_le.mp hu) hc

theorem right_piece (hm : 0 < m) (hc : θ.mass ≤ 1)
    (h : 256*(4*m) ≤ R → Long halfParam θ (4*m) R E (guarded T H x word U U δ (4*m) R)) :
    Landing halfParam θ (4*m) R E (piece T H x word U δ (right R m) R) := by
  unfold right
  split
  · rename_i hu
    exact long_piece (by positivity) hu (h hu)
  · rename_i hu
    rw [piece, ite_eq_left rfl]
    exact Landing.short_certain (not_le.mp hu) hc

/-- The only hypothesis on large annuli is the one-piece landing construction,
specialized here to one fixed family of sectors at the two ends. -/
theorem cuts (f : Frame H x U δ) (hi : U.inArcs angle I)
    (he : ∀ r R, landed T H angle x r R word I I ⊆ A r R)
    (hs : 100*T.dMax ≤ s) (hδ : T.dMax ≤ δ*s)
    (hq : 0 < q) (hc : θ.mass ≤ 1) (hq' : θ.mass ≤ q^j)
    (hbridge : ∀ {a b : ℝ}, s ≤ a → a ≤ b → b ≤ 1048576*a → ∀ (y : ℝ) (c : Bool),
      q ≤ T.critMeasure.real (event T (tube y x (3*a/4) (δ*a)) c x (3*a/4) (5*b/4)))
    (hl : ∀ r R, s ≤ r → 256*r ≤ R → Long halfParam θ r R (block x A r R)
      (guarded T H x word U U δ r R)) : LongCuts θ s x A := by
  intro r R m hr hR hm hm'
  have hr₀ : 0 < r := by linarith [T.dMax_pos]
  obtain ⟨hg, hu⟩ := spacing hr₀ hR hm hm' f.pos
    (hδ.trans (mul_le_mul_of_nonneg_left hr f.pos.le)) (hs.trans hr)
  obtain ⟨e, he'⟩ := corridors f hg hi (he r R) hq (hbridge (hr.trans hg.left) hg.gap hu)
  refine ⟨⟨_, _, _, _, hg.disjoint, piece_dep, piece_dep,
    left_piece hr₀ hc (hl r _ hr), right_piece (by linarith) hc (hl _ R (by linarith)),
    e, hq'.trans he'⟩⟩

end Bridge

def bulkEnds (x : ℂ) (I : Fin j → AngleArc) : Ends j :=
  ⟨fun i => sector x (I i), fun i => mid (I i)⟩

def halfEnds (φ : ℝ) (x : ℂ) (I : Fin j → AngleArc) : Ends j :=
  ⟨fun i => halfSector φ x (I i), fun i => φ + mid (I i)⟩

theorem bulk_angular (x : ℂ) (I : Fin j → AngleArc) :
    (bulkEnds x I).inArcs (fun z => posAngle (z - x)) I :=
  fun _ _ h => ⟨h.1.le, h.2.le⟩

theorem half_angular (φ : ℝ) (x : ℂ) (I : Fin j → AngleArc) :
    (halfEnds φ x I).inArcs (fun z => posAngle (coord φ (z - x))) I :=
  fun _ _ h => ⟨h.2.1.le, h.2.2.le⟩

theorem bulk_frame (x : ℂ) (hI : IsSeparatedArcs η I) (hd : 0 < δ)
    (hs : δ ≤ 1/128) (hw : δ ≤ η/128) : Bridge.Frame Set.univ x (bulkEnds x I) δ := by
  refine ⟨hd, hs, sectors_disjoint x hI, fun _ => Set.subset_univ _, ?_⟩
  intro i a ha
  exact tube_subset_sector (by positivity) (by linarith [mul_pos hd ha, mul_le_mul_of_nonneg_right hw ha.le])
    (hI.2.1 i) hI.1

theorem half_frame {φ : ℝ} (hx : 0 ≤ (coord φ x).im) (hI : IsSeparatedHalfPlaneArcs η I)
    (hd : 0 < δ) (hs : δ ≤ 1/128) (hw : δ ≤ η/128) :
    Bridge.Frame (rotHalfPlane φ) x (halfEnds φ x I) δ := by
  refine ⟨hd, hs, halfSectors_disjoint φ x hI, fun _ => Set.inter_subset_left, ?_⟩
  intro i a ha
  obtain ⟨_, hi, hwidth⟩ := hI.2.1 i
  exact tube_subset_halfSector (by positivity) (by linarith [mul_pos hd ha, mul_le_mul_of_nonneg_right hw ha.le])
    hwidth hI.1 (by linarith [hI.1]) hx

/-- A single separation construction in each domain. Only one long annulus
is involved. The source is the event admitting an ordered continuation on
the two sides of the retained collar. -/
def GuardedData (T : PeriodicTriangulation) : Prop :=
  ∀ {j : ℕ}, 2 ≤ j → ∀ (word : Fin j → Bool) (η η' : ℝ),
    0 < η → η < 1 / (4 * (j : ℝ)) → 0 < η' → η' < 1 / (4 * (j : ℝ)) →
    ∃ (s δ : ℝ) (θ : Parameters), max 1 (10*(T.dMax + T.dLambda)) ≤ s ∧
      0 < δ ∧ δ ≤ 1/128 ∧ δ ≤ η/128 ∧
      (∀ (x : ℂ) (r R : ℝ) (I J : Fin j → AngleArc), s ≤ r → 256*r ≤ R →
        IsSeparatedArcs η I → IsSeparatedArcs η' J →
        Long halfParam θ r R (block x (armEvent T word x) r R)
          (guarded T Set.univ x word (bulkEnds x I) (bulkEnds x J) δ r R)) ∧
      ∀ (φ t r R : ℝ) (I J : Fin j → AngleArc), s ≤ r → 256*r ≤ R →
        IsSeparatedHalfPlaneArcs η I → IsSeparatedHalfPlaneArcs η' J →
        let x : ℂ := Complex.exp (φ * Complex.I) * (t : ℂ)
        Long halfParam θ r R (block x (halfPlaneArmEvent T φ word x) r R)
          (guarded T (rotHalfPlane φ) x word (halfEnds φ x I) (halfEnds φ x J) δ r R)

/-- The bridge construction supplies all the `LongCuts` from guarded
landings, including cuts near either endpoint. -/
theorem GuardedData.long (h : GuardedData T) (hBR : BollobasRiordanLR T) : LongArmData T := by
  intro j hj w η η' hp hη hp' hη'
  have : NeZero j := ⟨by omega⟩
  obtain ⟨s, δ, θ, hs, hd, hd', hw, hb, hh⟩ := h hj w η η' hp hη hp' hη'
  obtain ⟨I, h₁, h₂, h₃, h₄⟩ := common_arcs (j := j) (by omega) hp hp' hη hη'
  obtain ⟨q, t, hq, ht, hcross⟩ := bridge_tubes hBR hd
  let S := max s (max t (T.dMax / δ))
  have hs' : s ≤ S := le_max_left _ _
  have ht' : t ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hm : T.dMax ≤ δ*S := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hS : 0 < S := zero_lt_one.trans_le ((le_max_left _ _).trans (hs.trans hs'))
  have hqj : 0 < q^j := pow_pos hq _
  have hc : (θ.cap hqj).mass ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hq' : (θ.cap hqj).mass ≤ q^j := (min_le_right _ _).trans (min_le_right _ _)
  have tubes (x : ℂ) {a b : ℝ} (ha : S ≤ a) (hab : a ≤ b) (hu : b ≤ 1048576*a)
      (φ : ℝ) (c : Bool) := hcross (ht'.trans ha) hab hu φ x c
  refine ⟨S, θ.cap hqj, hs.trans hs', ?_, ?_⟩
  · intro x
    constructor
    · exact Bridge.cuts (bulk_frame x h₁ hd hd' hw) (bulk_angular x I)
        (fun _ _ => separated_subset_bulk h₂) (ht.trans ht') hm hq hc hq' (tubes x)
        (fun r R hr hR => (hb x r R I I (hs'.trans hr) hR h₁ h₂).cap hqj)
    · intro r R L K hr hR hl hk k d hw'
      have he := hb x r R L K (hs'.trans hr) hw'.large hl hk
      have htgt := guarded_landed (T := T) (H := Set.univ) (word := w) (δ := δ) (x := x)
        (hS.trans_le hr) (by linarith : r ≤ R) (bulk_angular x L) (bulk_angular x K)
      exact ((he.map (subset_block le_rfl le_rfl) htgt).cap hqj) k d hw'
  · intro φ u
    let x := Complex.exp (φ * Complex.I) * (u : ℂ)
    constructor
    · exact Bridge.cuts (half_frame (on_boundary φ u).ge h₃ hd hd' hw) (half_angular φ x I)
        (fun _ _ => separated_subset_half h₄) (ht.trans ht') hm hq hc hq' (tubes x)
        (fun r R hr hR => (hh φ u r R I I (hs'.trans hr) hR h₃ h₄).cap hqj)
    · intro r R L K hr hR hl hk k d hw'
      have he := hh φ u r R L K (hs'.trans hr) hw'.large hl hk
      have htgt := guarded_landed (T := T) (H := rotHalfPlane φ) (word := w) (δ := δ) (x := x)
        (hS.trans_le hr) (by linarith : r ≤ R) (half_angular φ x L) (half_angular φ x K)
      exact ((he.map (subset_block le_rfl le_rfl) htgt).cap hqj) k d hw'

theorem GuardedData.critical (h : GuardedData T) (hBR : BollobasRiordanLR T) :
    CriticalArmSepQMStatement T :=
  LongArmData.critical (h.long hBR) hBR

theorem Long.lower (h : Long p θ r R E F) (hr : 1 ≤ r) (hR : 256*r ≤ R) :
    θ.rate * (T.percMeasure p).real E ≤ (T.percMeasure p).real F :=
  Landing.lower (θ := θ) ⟨fun hlt => (hlt.not_ge hR).elim, h⟩ hr

/-- Keep both endpoint inequalities of the separated event and record
the entire approach to both terminals, in the same witnesses. -/
def collared (T : PeriodicTriangulation) (φ : ℝ) (w : Fin j → Bool) (I J : Fin j → AngleArc)
    (x : ℂ) (r R : ℝ) : Event T :=
  {ω | ∃ arms : Fin j → List T.V,
    (∀ i, IsArmIn T (rotHalfPlane φ) (w i) x r R ω (arms i)) ∧
    (∀ i k, i ≠ k → ∀ v ∈ arms i, v ∉ arms k) ∧
    (∀ i, ∀ v ∈ (arms i).head?,
      (I i).lo ≤ posAngle (coord φ (T.pos v - x)) ∧ posAngle (coord φ (T.pos v - x)) ≤ (I i).hi) ∧
    (∀ i, ∀ v ∈ (arms i).getLast?,
      (J i).lo ≤ posAngle (coord φ (T.pos v - x)) ∧ posAngle (coord φ (T.pos v - x)) ≤ (J i).hi) ∧
    ∀ i, ∀ v ∈ arms i,
      (‖T.pos v - x‖ ≤ 3*r/2 → T.pos v ∈ halfSector φ x (I i)) ∧
      (2*R/3 ≤ ‖T.pos v - x‖ → T.pos v ∈ halfSector φ x (J i))}

theorem guarded_collared {φ : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    guarded T (rotHalfPlane φ) x word (halfEnds φ x I) (halfEnds φ x J) δ r R ⊆
      collared T φ word I J x r R := by
  rintro ω ⟨L, h⟩
  choose l hl hm hf ht using fun i => (h.cross i).path hrR
  refine ⟨l, hl, fun i k hik v hv hw => Set.disjoint_left.mp (h.disjoint hik)
    (hm i v hv) (hm k v hw), ?_, ?_, ?_⟩
  · intro i v hv
    exact half_angular φ x I i _ (h.first i v (hm i _ (List.mem_of_mem_head? hv))
      (by linarith [hf i v hv]))
  · intro i v hv
    exact half_angular φ x J i _ (h.last i v (hm i _ (List.mem_of_mem_getLast? hv))
      (by linarith [ht i v hv]))
  · exact fun i v hv => ⟨h.first i v (hm i v hv), h.last i v (hm i v hv)⟩

theorem GuardedData.half_clear (h : GuardedData T) (hj : 2 ≤ j) (w : Fin j → Bool)
    {η η' : ℝ} (hp : 0 < η) (hη : η < 1/(4*(j:ℝ))) (hp' : 0 < η')
    (hη' : η' < 1/(4*(j:ℝ))) :
    ∃ c s : ℝ, 0 < c ∧ 1 ≤ s ∧ ∀ φ t r R : ℝ, ∀ I J : Fin j → AngleArc,
      s ≤ r → 256*r ≤ R → IsSeparatedHalfPlaneArcs η I → IsSeparatedHalfPlaneArcs η' J →
      let x := Complex.exp (φ * Complex.I) * (t : ℂ)
      c * T.critMeasure.real (halfPlaneArmEvent T φ w x r R) ≤
        T.critMeasure.real (collared T φ w I J x r R) := by
  obtain ⟨s, δ, θ, hs, _, _, _, _, hh⟩ := h hj w η η' hp hη hp' hη'
  have hs' := (max_le_iff.mp hs).1
  refine ⟨θ.rate, s, θ.rate_pos, hs', ?_⟩
  intro φ t r R I J hr hR hi ho
  have hr' := zero_lt_one.trans_le (hs'.trans hr)
  exact ((hh φ t r R I J hr hR hi ho).map (subset_block le_rfl le_rfl)
    (guarded_collared hr' (by linarith : r ≤ R))).lower (hs'.trans hr) hR

end

end PercolationRSW.Annular
