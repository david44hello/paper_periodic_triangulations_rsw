-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.PairOrderGrid

@[expose] public section

/-!
# Ordered witnesses for paired half-plane landings

Relabel the paths, bars and word by a single permutation. In particular
the order comes from geometry and the word is carried along with it.
Reversing the traversal of a list does not alter its physical ray order.
An additional reversal of the inner enumeration is handled separately.
-/

set_option autoImplicit false
noncomputable section

namespace PercolationRSW.ArmSweep.Flat

open GuardAnnuli
open Grid.Both (Valid)

variable {T : PeriodicTriangulation} {m n k : ℕ} {a b h η s L R t : ℝ} {half out : Bool}
  {u v : Grid.Index m η} {paths : Fin m → List T.V} {z y : Fin m → ℂ}
  {f g : Fin m → Face} {ω : T.V → Bool} {word : Fin m → Bool}

namespace PairOrder

theorem reindex_free (σ : Equiv.Perm (Fin m))
    (p : Grid.Free T out R t η paths f z) :
    Grid.Free T out R t η (paths ∘ σ) (f ∘ σ) (z ∘ σ) :=
  ⟨fun i => p.walk (σ i),fun _ _ hij => p.disjoint _ _ (σ.injective.ne hij),
    fun i => p.window (σ i),fun _ _ hij => p.spaced _ _ (σ.injective.ne hij)⟩

theorem reindex_grid (σ : Equiv.Perm (Fin m))
    (p : Grid.OnGrid T out R t η paths z u) :
    Grid.OnGrid T out R t η (paths ∘ σ) (z ∘ σ) (u ∘ σ) :=
  ⟨reindex_free σ p.toFree,fun i => p.near (σ i)⟩

/-- If the inner data are enumerated in reverse as well as taken on
reversed lists, undo that index reversal when matching the outer ends. -/
theorem reverse_sorted (hab : a < b)
    (si : Scales s L η (8*a) n) (so : Scales s L η (8*b) k)
    (ti : Size T a (thickness h a)) (to' : Size T b (thickness h b))
    (hi : Grid.Free T false a (thickness h a) η (fun i : Fin m => (paths i.rev).reverse) f z)
    (ho : Grid.Free T true b (thickness h b) η paths g y)
    (hh : ∀ i, ∀ w ∈ paths i, 0 < (T.pos w).im) :
    let σ := sort (marks true b g y)
    StrictMono (fun i => posAngle (marks false a f z (σ i).rev)) ∧
      StrictMono (fun i => posAngle (marks true b g y (σ i))) := by
  have e : (fun i : Fin m => (paths i.rev).reverse) ∘ Fin.revPerm =
      (fun i => (paths i).reverse) := by
    funext i
    change (paths i.rev.rev).reverse = _
    rw [Fin.rev_rev]
  have hi' := reindex_free (Fin.revPerm (n := m)) hi
  rw [e] at hi'
  exact free_sorted (paths := paths) (f := f ∘ Fin.revPerm) (z := z ∘ Fin.revPerm)
    hab si so ti to' hi' ho hh

theorem reindex_pair (σ : Equiv.Perm (Fin m)) (p : Pair T half a b h η ω word paths f g z y) :
    Pair T half a b h η ω (word ∘ σ) (paths ∘ σ) (f ∘ σ) (g ∘ σ) (z ∘ σ) (y ∘ σ) :=
  ⟨fun i => p.simple (σ i),fun i => p.color (σ i),fun i => p.domain (σ i),
    reindex_free σ p.inside,reindex_free σ p.outside⟩

theorem paired_sorted (ha : Valid T a h η s L n) (hb : Valid T b h η s L k) (hab : a < b)
    (p : Pair T true a b h η ω word paths f g z y) :
    let σ := sort (marks true b g y)
    Pair T true a b h η ω (word ∘ σ) (paths ∘ σ) (f ∘ σ) (g ∘ σ) (z ∘ σ) (y ∘ σ) ∧
    StrictMono (fun i => posAngle (marks false a f z (σ i))) ∧
    StrictMono (fun i => posAngle (marks true b g y (σ i))) :=
  ⟨reindex_pair _ p,free_sorted hab ha.sc hb.sc ha.size hb.size p.inside p.outside
    (fun i w hw => p.domain i w hw rfl)⟩

/-- The full finite-grid cover can be restricted to compatible tuples. -/
theorem paired_cover (ha : Valid T a h η s L n) (hb : Valid T b h η s L k) (hab : a < b)
    (word : Fin m → Bool) :
    paired T true a b h η word =
      ⋃ w : {w : Grid.Index m η × Grid.Index m η // Compatible w.1 w.2},
        Grid.Both.landed T true a b h word w.val := by
  rw [Grid.Both.cover ha hb]
  ext ω
  constructor
  · intro hw
    obtain ⟨⟨u,v⟩,hp⟩ := Set.mem_iUnion.mp hw
    exact Set.mem_iUnion.mpr ⟨⟨(u,v),compatible_of_landed ha hb hab hp⟩,hp⟩
  · intro hw
    obtain ⟨w,hp⟩ := Set.mem_iUnion.mp hw
    exact Set.mem_iUnion.mpr ⟨w.val,hp⟩

/-- Transport a particular transverse path together with all its exclusions. -/
def reindex_bar (σ : Equiv.Perm (Fin m)) (i : Fin m) {c : Bool}
    (p : Grid.Bar T out R u paths (σ i) c ω) :
    Grid.Bar T out R (u ∘ σ) (paths ∘ σ) i c ω :=
  ⟨p.path,p.len,p.walk,p.color,p.support,p.interior,p.bottom,p.top,p.touch,
    fun j hij => p.avoid (σ j) (σ.injective.ne hij),
    fun j hij => p.clear (σ j) (σ.injective.ne hij)⟩

/-- The same witness works after simultaneous permutation of the two
grid tuples and the word, including both sets of already attached bars. -/
def reindex_joined (σ : Equiv.Perm (Fin m))
    (e : Grid.Both.Joined T half a b h word u v ω) :
    Grid.Both.Joined T half a b h (word ∘ σ) (u ∘ σ) (v ∘ σ) ω where
  outer := {
    paths := e.outer.paths ∘ σ
    z := e.outer.z ∘ σ
    onGrid := reindex_grid σ e.outer.onGrid
    paint := fun i => e.outer.paint (σ i)
    keep := ⟨fun i => e.pair.simple (σ i),fun i => e.pair.domain (σ i),
      e.z ∘ σ,reindex_grid σ e.inside⟩
    bar := fun i => reindex_bar σ i (e.outer.bar (σ i)) }
  z := e.z ∘ σ
  inside := reindex_grid σ e.inside
  inner := fun i => reindex_bar σ i (e.inner (σ i))
  separate := fun i j => e.separate (σ i) (σ j)

@[simp] theorem reindex_joined_arm (σ : Equiv.Perm (Fin m))
    (e : Grid.Both.Joined T half a b h word u v ω) (i : Fin m) :
    (reindex_joined σ e).arm i = e.arm (σ i) := rfl

/-- Both sets of normalized grid directions are now strictly increasing
in the labels of the new joined event. -/
theorem joined_sorted (ha : Valid T a h η s L n) (hb : Valid T b h η s L k) (hab : a < b)
    (hw : ω ∈ Grid.Both.joined T true a b h word u v) :
    let σ := gridSort v
    ω ∈ Grid.Both.joined T true a b h (word ∘ σ) (u ∘ σ) (v ∘ σ) ∧
    StrictMono (gridAngle false (u ∘ σ)) ∧ StrictMono (gridAngle true (v ∘ σ)) := by
  obtain ⟨e⟩ := hw
  have hc := compatible_of_joined ha hb hab e
  exact ⟨⟨reindex_joined (gridSort v) e⟩,hc.inner,hc.outer⟩

end PairOrder
end PercolationRSW.ArmSweep.Flat
