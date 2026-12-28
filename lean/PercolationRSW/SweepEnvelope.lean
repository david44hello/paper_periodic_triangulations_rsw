-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PercolationRSW.Sweep
public import PercolationRSW.SweepReroute
public import Mathlib.Data.Fintype.List
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Data.List.Chain
public import Mathlib.Topology.Connected.Basic

@[expose] public section

/-!
# Right envelopes for the crossing sweep

We work with simple proper paths in an undirected graph. For the geometry one
can subdivide every edge once, so that an edge joining two vertices of a cut
has its own site recording which side it lies on. The graph for *access*
from the two banks can additionally connect sites across faces.

A single excursion into the open right side suffices to disprove optimality.
We splice that excursion, in either orientation, and sort paths by the
number of sites accessible from the right bank.

* `surgery` performs the splice for a general label propagated along edges.
* `Banks.family` uses a single-cut minimal separator condition.
* `Algorithm.family` gives executable enumeration and flood fill when the
  finite data have decidable tests and the sites have a linear order.
* `Belt.drawing` erases auxiliary sites and supplies `Reroute.Drawing` on
  the ambient vertex type. `Belt.exists_geometric_sweep` derives this and
  exact visibility from the topological single-crosscut condition.
-/

namespace PercolationRSW.ArmSweep.Envelope

variable {W : Type}

/-- The boundary sets consist of vertices, including the two ends of each
crossing. No assumption on the degrees of the boundary vertices is needed. -/
structure Rectangle (W : Type) where
  graph : SimpleGraph W
  inner : Set W
  outer : Set W

/-- Only the first site is on this boundary. -/
def Starts (s : Set W) (p : List W) : Prop :=
  (∃ x ∈ p.head?, x ∈ s) ∧ ∀ x ∈ p.tail, x ∉ s

/-- Uncoloured candidates for the sweep. -/
structure Proper (D : Rectangle W) (p : List W) : Prop where
  simple : p.Nodup
  chain : p.IsChain D.graph.Adj
  start : Starts D.inner p
  finish : Starts D.outer p.reverse

variable {D : Rectangle W} {p q : List W}

theorem Proper.nonempty (hp : Proper D p) : p ≠ [] := by
  rintro rfl
  simpa using hp.start.1

theorem Proper.walk (hp : Proper D p) : IsVertexWalk D.graph p :=
  fun i hi => hp.chain.getElem i hi

def Rectangle.flip (D : Rectangle W) : Rectangle W := ⟨D.graph, D.outer, D.inner⟩

theorem Proper.reverse (hp : Proper D p) : Proper D.flip p.reverse := by
  refine ⟨List.nodup_reverse.mpr hp.simple, List.isChain_reverse.mpr ?_, hp.finish, ?_⟩
  · exact hp.chain.imp fun _ _ h => h.symm
  · simpa [Rectangle.flip] using hp.start

private theorem starts_append {s : Set W} {a b : List W} (ha : a ≠ []) :
    Starts s (a ++ b) ↔ Starts s a ∧ ∀ x ∈ b, x ∉ s := by
  cases a with
  | nil => contradiction
  | cons x xs => simp [Starts, and_assoc, or_imp, forall_and]

private theorem starts_cons {s : Set W} {a b : List W} {x : W} :
    Starts s (a ++ x :: b) ↔ Starts s (a ++ [x]) ∧ ∀ y ∈ b, y ∉ s := by
  simpa using (starts_append (s := s) (a := a ++ [x]) (b := b) (by simp))

/-- Join a prefix of one proper crossing to a suffix of another at a
common site. The two retained pieces must be disjoint away from the join. -/
theorem splice {a b c d : List W} {x : W}
    (hp : Proper D (a ++ x :: b)) (hq : Proper D (c ++ x :: d))
    (hd : List.Disjoint a d) : Proper D (a ++ x :: d) := by
  refine ⟨?_, List.isChain_split.mpr ⟨(List.isChain_split.mp hp.chain).1,
    (List.isChain_split.mp hq.chain).2⟩, ?_, ?_⟩
  · apply hp.simple.of_append_left.append hq.simple.of_append_right
    intro y hy h
    rcases List.mem_cons.mp h with rfl | h
    · exact List.disjoint_of_nodup_append hp.simple hy (by simp)
    · exact hd hy h
  · exact starts_cons.mpr ⟨(starts_cons.mp hp.start).1, (starts_cons.mp hq.start).2⟩
  · have h := hp.finish
    have k := hq.finish
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append] at h k ⊢
    exact starts_cons.mpr ⟨(starts_cons.mp k).1, (starts_cons.mp h).2⟩

private theorem replace_middle {a b c m : List W} (h : (a ++ b ++ c).Nodup)
    (hm : m.Nodup) (hd : List.Disjoint m (a ++ b ++ c)) : (a ++ m ++ c).Nodup := by
  have ha := h.of_append_left.of_append_left
  have hc := h.of_append_right
  apply (ha.append hm (fun {_} hx hy => hd hy (by simp [hx]))).append hc
  intro x hx hy
  rcases List.mem_append.mp hx with hx | hx
  · exact List.disjoint_of_nodup_append h (by simp [hx]) hy
  · exact hd hx (by simp [hy])

private theorem starts_replace {s : Set W} {a b c m : List W} (ha : a ≠ [])
    (h : Starts s (a ++ b ++ c)) (hm : ∀ x ∈ m, x ∉ s) : Starts s (a ++ m ++ c) := by
  rw [List.append_assoc, starts_append ha] at h ⊢
  refine ⟨h.1, fun x hx => ?_⟩
  exact (List.mem_append.mp hx).elim (hm x) fun hc => h.2 x (by simp [hc])

/-- Replace the part between two contacts by a simple detour. -/
theorem bypass {a b c m : List W} {u v : W}
    (hp : Proper D (a ++ u :: (b ++ v :: c)))
    (hc : (u :: (m ++ [v])).IsChain D.graph.Adj)
    (hn : m.Nodup) (hd : List.Disjoint m (a ++ u :: (b ++ v :: c)))
    (hi : ∀ x ∈ m, x ∉ D.inner) (ho : ∀ x ∈ m, x ∉ D.outer) :
    Proper D (a ++ u :: (m ++ v :: c)) := by
  have hs : Proper D ((a ++ [u]) ++ b ++ v :: c) := by simpa using hp
  have hd' : List.Disjoint m ((a ++ [u]) ++ b ++ v :: c) := by simpa using hd
  constructor
  · simpa using replace_middle hs.simple hn hd'
  · have h := List.isChain_split.mp hp.chain
    apply List.isChain_split.mpr
    exact ⟨h.1, List.isChain_cons_split.mpr ⟨hc, (List.isChain_cons_split.mp h.2).2⟩⟩
  · simpa using starts_replace (a := a ++ [u]) (by simp) hs.start hi
  · have h := hs.finish
    rw [List.reverse_append, List.reverse_append, ← List.append_assoc] at h
    have h' := starts_replace (a := (v :: c).reverse) (m := m.reverse) (by simp) h
      (by simpa using ho)
    simpa using h'

/-- Cut off the initial run avoiding `p`, leaving either an empty list or
one starting at the first contact. -/
private theorem cut (p t : List W) :
    ∃ a b, t = a ++ b ∧ List.Disjoint a p ∧ ∀ x ∈ b.head?, x ∈ p := by
  induction t with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons x t ih =>
    by_cases hx : x ∈ p
    · exact ⟨[], x :: t, rfl, by simp, by simpa using hx⟩
    obtain ⟨a, b, rfl, hd, hb⟩ := ih
    exact ⟨x :: a, b, rfl, List.disjoint_cons_left.mpr ⟨hx, hd⟩, hb⟩

/-- The maximal excursion containing a prescribed site off the old path. -/
private theorem excursion {x : W} (hx : x ∈ q) (hx' : x ∉ p) :
    ∃ a m b, q = a ++ m ++ b ∧ x ∈ m ∧ List.Disjoint m p ∧
      (∀ u ∈ a.getLast?, u ∈ p) ∧ (∀ v ∈ b.head?, v ∈ p) := by
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hx
  obtain ⟨i, a, ha, hi, ha'⟩ := cut p l.reverse
  obtain ⟨j, b, rfl, hj, hb⟩ := cut p r
  have hl : l = a.reverse ++ i.reverse := by
    simpa using congrArg List.reverse ha
  refine ⟨a.reverse, i.reverse ++ x :: j, b, by simp [hl], by simp, ?_, ?_, hb⟩
  · intro y hy
    simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hy
    rcases hy with hy | rfl | hy
    · exact hi hy
    · exact hx'
    · exact hj hy
  · simpa using ha'

private theorem ordered_contacts {u v : W} (hu : u ∈ p) (hv : v ∈ p) (hne : u ≠ v) :
    (∃ a b c, p = a ++ u :: (b ++ v :: c)) ∨ (∃ a b c, p = a ++ v :: (b ++ u :: c)) := by
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hu
  rcases List.mem_append.mp hv with h | h
  · obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp h
    exact .inr ⟨a, b, r, by simp⟩
  · obtain ⟨b, c, rfl⟩ := List.mem_iff_append.mp ((List.mem_cons.mp h).resolve_left hne.symm)
    exact .inl ⟨l, b, c, rfl⟩

private theorem joined_ends {a b m : List W} {x u v : W}
    (hp : Proper D p) (hq : Proper D ((a ++ [u]) ++ m ++ v :: b))
    (hx : x ∈ m) (hd : List.Disjoint m p) (hu : u ∈ p) (hv : v ∈ p) :
    ∃ r, Proper D r ∧ x ∈ r ∧ ∀ y ∈ r, y ∈ p ∨ y ∈ m := by
  have hne : u ≠ v := by
    rintro rfl
    exact List.disjoint_of_nodup_append hq.simple (by simp : u ∈ (a ++ [u]) ++ m) (by simp)
  have hn := hq.simple.of_append_left.of_append_right
  have hc : (u :: (m ++ [v])).IsChain D.graph.Adj := by
    have h : (a ++ u :: (m ++ v :: b)).IsChain D.graph.Adj := by simpa using hq.chain
    exact (List.isChain_cons_split.mp (List.isChain_split.mp h).2).1
  have hi : ∀ y ∈ m, y ∉ D.inner := by
    have h := hq.start
    rw [List.append_assoc, starts_append (by simp)] at h
    exact fun y hy => h.2 y (by simp [hy])
  have ho : ∀ y ∈ m, y ∉ D.outer := by
    have h := hq.finish
    rw [List.reverse_append, List.reverse_append, starts_append (by simp)] at h
    exact fun y hy => h.2 y (by simp [hy])
  rcases ordered_contacts hu hv hne with ⟨l, n, r, rfl⟩ | ⟨l, n, r, rfl⟩
  · refine ⟨_, bypass hp hc hn hd hi ho, by simp [hx], ?_⟩
    intro y hy
    simp only [List.mem_append, List.mem_cons] at hy ⊢
    tauto
  · have hr : (v :: (m.reverse ++ [u])).IsChain D.graph.Adj := by
      have h : (u :: (m ++ [v])).reverse.IsChain D.graph.Adj :=
        List.isChain_reverse.mpr (hc.imp fun _ _ e => e.symm)
      simpa using h
    refine ⟨_, bypass hp hr (List.nodup_reverse.mpr hn) (by simpa using hd)
      (by simpa using hi) (by simpa using ho), by simp [hx], ?_⟩
    intro y hy
    simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hy ⊢
    tauto

private theorem insert_excursion {a b m : List W} {x : W}
    (hp : Proper D p) (hq : Proper D (a ++ m ++ b))
    (hx : x ∈ m) (hd : List.Disjoint m p)
    (ha : ∀ u ∈ a.getLast?, u ∈ p) (hb : ∀ v ∈ b.head?, v ∈ p) :
    ∃ r, Proper D r ∧ x ∈ r ∧ ∀ y ∈ r, y ∈ p ∨ y ∈ m := by
  cases a using List.reverseRecOn with
  | nil =>
    cases b with
    | nil => exact ⟨m, by simpa using hq, hx, fun _ hy => .inr hy⟩
    | cons v b =>
      obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp (hb v (by simp))
      simp only [List.nil_append] at hq
      refine ⟨_, splice hq hp (fun {_} hy hz => hd hy (by simp [hz])), by simp [hx], ?_⟩
      intro y hy
      simp only [List.mem_append, List.mem_cons] at hy ⊢
      tauto
  | append_singleton a u =>
    cases b with
    | nil =>
      obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp (ha u (by simp))
      have h : Proper D (a ++ u :: m) := by simpa using hq
      refine ⟨_, splice hp h (fun {_} hy hz => hd hz (by simp [hy])), by simp [hx], ?_⟩
      intro y hy
      simp only [List.mem_append, List.mem_cons] at hy ⊢
      tauto
    | cons v b => exact joined_ends hp hq hx hd (ha u (by simp)) (hb v (by simp))

/-- A side label propagates along any part of a walk avoiding the cut,
starting at an arbitrary site of that part. -/
theorem propagate {G : SimpleGraph W} {S : W → Prop} {x : W}
    (hq : q.IsChain G.Adj) (hd : List.Disjoint q p) (hx : x ∈ q) (hs : S x)
    (step : ∀ ⦃u v⦄, G.Adj u v → v ∉ p → S u → S v) : ∀ y ∈ q, S y := by
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hx
  have go : ∀ t : List W, (x :: t).IsChain G.Adj → List.Disjoint (x :: t) p →
      ∀ y ∈ x :: t, S y := by
    intro t ht h
    have hc := ht.imp_of_mem_imp (S := fun u v => S u → S v)
      fun _ _ _ hv he => step he (h hv)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hs
    · exact List.IsChain.cons_induction S t hc (fun {_ _} he => he) hs y hy
  obtain ⟨h₁, h₂⟩ := List.isChain_split.mp hq
  have hl : (x :: l.reverse).IsChain G.Adj := by
    have h : (l ++ [x]).reverse.IsChain G.Adj :=
      List.isChain_reverse.mpr (h₁.imp fun _ _ e => e.symm)
    simpa using h
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · apply go _ hl _ y (by simp [hy])
    intro z hz
    exact hd (by simp at hz ⊢; tauto)
  · exact go _ h₂ (fun {_} hz => hd (List.mem_append_right _ hz)) y hy

/-- Surgical form of the right-envelope lemma. Retain any prescribed
right-side site of the competitor. Every new site comes from the same
visible excursion. This also covers a disjoint competitor. -/
theorem surgery {S : W → Prop} {x : W}
    (hp : Proper D p) (hq : Proper D q) (hx : x ∈ q) (hx' : x ∉ p) (hs : S x)
    (step : ∀ ⦃u v⦄, D.graph.Adj u v → v ∉ p → S u → S v) :
    ∃ r, Proper D r ∧ x ∈ r ∧ ∀ y ∈ r, y ∈ p ∨ (y ∈ q ∧ S y) := by
  obtain ⟨a, m, b, rfl, hm, hd, ha, hb⟩ := excursion hx hx'
  obtain ⟨r, hr, hxr, sub⟩ := insert_excursion hp hq hm hd ha hb
  refine ⟨r, hr, hxr, fun y hy => (sub y hy).imp_right fun h => ⟨by simp [h], ?_⟩⟩
  exact propagate hq.chain.left_of_append.right_of_append hd hm hs step y h

/-! ## The two banks and minimal separators -/

/-- The access graph may have additional edges, for example between
sites incident with a common face. The seed sets touch the two banks.
`true` denotes right and `false` denotes left. -/
structure Banks (D : Rectangle W) where
  graph : SimpleGraph W
  extendsGraph : ∀ ⦃x y⦄, D.graph.Adj x y → graph.Adj x y
  seed : Bool → Set W

namespace Banks

variable {B : Banks D} {A C : Set W} {b : Bool} {x y : W}

/-- Access from a bank, allowing only the *last* site to be in the cut. -/
inductive Approach (B : Banks D) (b : Bool) (A : Set W) : W → Prop
  | seed {x : W} : x ∈ B.seed b → Approach B b A x
  | step {x y : W} : Approach B b A x → x ∉ A → B.graph.Adj x y → Approach B b A y

/-- Open component at a bank after blocking `A`. -/
def OpenSide (B : Banks D) (b : Bool) (A : Set W) (x : W) : Prop :=
  B.Approach b A x ∧ x ∉ A

def Separates (B : Banks D) (A : Set W) : Prop :=
  ∀ x, B.OpenSide true A x → B.OpenSide false A x → False

/-- No route between banks survives the cut, but opening *any one*
of its sites restores a route. -/
structure Minimal (B : Banks D) (A : Set W) : Prop where
  separates : B.Separates A
  essential : ∀ x ∈ A, ¬B.Separates (A \ {x})

theorem OpenSide.step (hx : B.OpenSide b A x) (e : B.graph.Adj x y) (hy : y ∉ A) :
    B.OpenSide b A y := ⟨.step hx.1 hx.2 e, hy⟩

theorem Approach.transfer (h : B.Approach b A x)
    (avoid : ∀ y, B.OpenSide b A y → y ∉ C) : B.Approach b C x := by
  induction h with
  | seed h => exact .seed h
  | step h h' e ih => exact .step ih (avoid _ ⟨h, h'⟩) e

theorem OpenSide.transfer (h : B.OpenSide b A x)
    (avoid : ∀ y, B.OpenSide b A y → y ∉ C) : B.OpenSide b C x :=
  ⟨h.1.transfer avoid, avoid _ h⟩

/-- If the two sides meet, any site on the route back to the bank
can be approached from the opposite bank. -/
private theorem backtrack {c : Bool} (h : B.Approach b A y) (hy : B.OpenSide c A y)
    (blocked : x ∉ A → ¬B.Approach c A x) : B.Approach b (insert x A) y := by
  induction h with
  | seed h => exact .seed h
  | step h hz e ih =>
    have z := hy.step e.symm hz
    refine .step (ih z) ?_ e
    rintro (rfl | hm)
    · exact blocked hz z.1
    · exact hz hm

private theorem no_new_access (h : B.Approach b (A \ {x}) y)
    (blocked : ¬B.Approach b A x) : B.Approach b A y := by
  induction h with
  | seed h => exact .seed h
  | step _ hz e ih =>
    refine .step ih (fun hm => hz ⟨hm, ?_⟩) e
    rintro (rfl : _ = x)
    exact blocked ih

/-- The one-cut condition supplies access to *each* cut site from
*both* banks. No pairwise nesting is assumed. -/
theorem Minimal.approach (h : B.Minimal A) (hx : x ∈ A) (b : Bool) :
    B.Approach b A x := by
  by_contra blocked
  apply h.essential x hx
  intro y hr hl
  have aux : ∀ {c}, B.OpenSide b (A \ {x}) y → B.OpenSide c (A \ {x}) y →
      B.OpenSide b A y ∧ B.OpenSide c A y := by
    intro c hb hc
    have hby := no_new_access hb.1 blocked
    have hy : y ∉ A := by
      intro hm
      apply hb.2
      refine ⟨hm, ?_⟩
      rintro (rfl : y = x)
      exact blocked hby
    have hcy := backtrack (x := x) hc.1 hb fun _ he => blocked (no_new_access he blocked)
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx] at hcy
    exact ⟨⟨hby, hy⟩, hcy, hy⟩
  cases b
  · exact h.separates y (aux hl hr).2 (aux hl hr).1
  · exact h.separates y (aux hr hl).1 (aux hr hl).2

theorem minimal_of_approach (h : B.Separates A)
    (ha : ∀ x ∈ A, ∀ b, B.Approach b A x) : B.Minimal A := by
  refine ⟨h, fun x hx he => ?_⟩
  have openX : ∀ b, B.OpenSide b (A \ {x}) x := fun b =>
    ⟨(ha x hx b).transfer (fun _ hy hk => hy.2 hk.1), by simp⟩
  exact he x (openX true) (openX false)

/-- A cut avoiding an open side pushes all the old cut's sites that
are no longer blocked into that side. -/
theorem Minimal.uncovered (h : B.Minimal A)
    (avoid : ∀ y, B.OpenSide b A y → y ∉ C) (hx : x ∈ A) (hx' : x ∉ C) :
    B.OpenSide b C x := ⟨(h.approach hx b).transfer avoid, hx'⟩

/-- The inclusion in the other direction follows from separation alone.
Even sites inaccessible from either bank cause no problem. -/
theorem Minimal.nested (h : B.Minimal A) (k : B.Separates C)
    (avoid : ∀ y, B.OpenSide false A y → y ∉ C)
    (hx : B.OpenSide true C x) : B.OpenSide true A x := by
  exact hx.transfer fun y hy hm => k y hy (h.uncovered avoid hm hy.2)

end Banks

/-! ## Ranking the crossings -/

namespace Banks

variable {B : Banks D}

/-- The only geometric requirement on the access graph. This quantifies
over one crossing at a time. -/
def Cuts (B : Banks D) : Prop :=
  ∀ ⦃p : List W⦄, Proper D p → B.Minimal {x | x ∈ p}

abbrev Right (B : Banks D) (p : List W) : W → Prop := B.OpenSide true {x | x ∈ p}

abbrev Left (B : Banks D) (p : List W) : W → Prop := B.OpenSide false {x | x ∈ p}

/-- No path step can cross the cut. -/
theorem carry ⦃x y : W⦄ (e : D.graph.Adj x y) (hy : y ∉ p) (h : B.Right p x) :
    B.Right p y := h.step (B.extendsGraph e) hy

variable [Fintype W]

noncomputable section

def right (B : Banks D) (p : List W) : Finset W := by
  classical
  exact Finset.univ.filter (B.Right p)

def seen (B : Banks D) (p : List W) : Finset W := by
  classical
  exact Finset.univ.filter (fun x => x ∈ p ∨ B.Right p x)

def score (B : Banks D) (p : List W) : ℕ := (B.right p).card

@[simp] theorem mem_right {x : W} : x ∈ B.right p ↔ B.Right p x := by
  classical
  simp [right]

@[simp] theorem mem_seen {x : W} : x ∈ B.seen p ↔ x ∈ p ∨ B.Right p x := by
  classical
  simp [seen]

/-- In the absence of a right excursion a competitor cannot have a
smaller or equal score, except when the two cuts have the same support. -/
theorem Cuts.tie (H : B.Cuts) (hp : Proper D p) (hq : Proper D q)
    (hs : B.score q ≤ B.score p) (ha : ∀ x ∈ q, ¬B.Right p x) :
    ∀ x, x ∈ p ↔ x ∈ q := by
  have avoid : ∀ y, B.Right p y → y ∉ q := fun y hy hy' => ha y hy' hy
  have he : B.right p = B.right q := by
    apply Finset.eq_of_subset_of_card_le _ hs
    intro y hy
    exact mem_right.mpr ((mem_right.mp hy).transfer (C := {z | z ∈ q}) avoid)
  have same : ∀ y, B.Right p y ↔ B.Right q y := by
    intro y
    rw [← mem_right, ← mem_right, he]
  intro x
  constructor
  · intro hx
    by_contra hx'
    exact ((same x).mpr ((H hp).uncovered (C := {z | z ∈ q}) avoid hx hx')).2 hx
  · intro hx
    by_contra hx'
    have rev : ∀ y, B.Right q y → y ∉ p := fun y hy => ((same y).mpr hy).2
    exact ((same x).mp ((H hq).uncovered (C := {z | z ∈ p}) rev hx hx')).2 hx

/-- A path in the closed right side meeting the open right side has
strictly higher priority. -/
theorem Cuts.improves (H : B.Cuts) (hp : Proper D p) (hq : Proper D q)
    (hsub : ∀ y ∈ q, y ∈ p ∨ B.Right p y) {x : W} (hx : x ∈ q) (hr : B.Right p x) :
    B.score q < B.score p := by
  have avoid : ∀ y, B.Left p y → y ∉ q := by
    intro y hy hm
    exact (hsub y hm).elim hy.2 (fun he => (H hp).separates y he hy)
  apply Finset.card_lt_card
  refine ⟨fun y hy => mem_right.mpr ((H hp).nested (H hq).separates avoid
    (mem_right.mp hy)), ?_⟩
  intro h
  exact (mem_right.mp (h (mem_right.mpr hr))).2 hx

/-- Sorted disjoint crossings face opposite banks. The conclusion gives
both open sides, including strict containment at the boundary feet. -/
theorem Cuts.disjoint (H : B.Cuts) (hp : Proper D p) (hq : Proper D q)
    (hs : B.score p ≤ B.score q) (hd : List.Disjoint p q) :
    (∀ x ∈ q, B.Left p x) ∧ (∀ y ∈ p, B.Right q y) := by
  have avoid : ∀ x, B.Right p x → x ∉ q := by
    intro x hx hq'
    have allRight := propagate (S := B.Right p) hq.chain hd.symm hq' hx carry
    exact hs.not_gt (H.improves hp hq (fun y hy => .inr (allRight y hy)) hq' hx)
  have hr : ∀ y ∈ p, B.Right q y :=
    fun _ hy => (H hp).uncovered (C := {z | z ∈ q}) avoid hy (hd hy)
  have avoid' : ∀ y, B.Left q y → y ∉ p :=
    fun y hy hm => (H hq).separates y (hr y hm) hy
  exact ⟨fun _ hx => (H hq).uncovered (C := {z | z ∈ p}) avoid' hx (hd.symm hx), hr⟩

/-- For any competing path of at least as high priority, either every
site is shared or we can exhibit a strictly improving visible path. -/
theorem Cuts.reroute (H : B.Cuts) (hp : Proper D p) (hq : Proper D q)
    (hs : B.score q ≤ B.score p) :
    (∀ x, x ∈ p ↔ x ∈ q) ∨
    ∃ r, Proper D r ∧ B.score r < B.score p ∧
      ∀ y ∈ r, y ∈ p ∨ (y ∈ q ∧ B.Right p y) := by
  by_cases h : ∃ x ∈ q, B.Right p x
  · obtain ⟨x, hx, hr⟩ := h
    obtain ⟨r, hproper, hm, hsub⟩ := surgery (S := B.Right p) hp hq hx hr.2 hr carry
    exact .inr ⟨r, hproper, H.improves hp hproper
      (fun y hy => (hsub y hy).imp_right And.right) hm hr, hsub⟩
  · exact .inl (H.tie hp hq hs (by simpa using h))

end
end Banks

/-! ## A deterministic order on all candidates -/

noncomputable section

/-- All proper crossings are included, even when a path with fewer
sites could certify the same connection event. -/
abbrev Candidate (D : Rectangle W) := {p : List W // Proper D p}

variable [Fintype W]

instance (D : Rectangle W) : Fintype (Candidate D) := by
  classical
  exact Fintype.ofInjective
    (fun p : Candidate D => (⟨p.val, p.property.simple⟩ : {l : List W // l.Nodup}))
    (fun _ _ he => Subtype.ext (congrArg (fun a : {l : List W // l.Nodup} => a.val) he))

namespace Banks

variable (B : Banks D)

/-- The second coordinate merely breaks ties. It can be chosen without
examining the colours. -/
def key (p : Candidate D) : Lex (ℕ × Fin (Fintype.card (Candidate D))) :=
  toLex (B.score p.val, Fintype.equivFin _ p)

@[instance_reducible] def priority : LinearOrder (Candidate D) :=
  LinearOrder.lift' B.key fun _ _ he =>
    (Fintype.equivFin _).injective (congrArg
      (fun t : Lex (ℕ × Fin (Fintype.card (Candidate D))) => (ofLex t).2) he)

/-- Sort by increasing size of the open right side, with a fixed finite tie breaker. -/
def order : Fin (Fintype.card (Candidate D)) ≃ Candidate D :=
  letI := B.priority
  (monoEquivOfFin (Candidate D) rfl).toEquiv

theorem order_mono : Monotone (fun i => B.score (B.order i).val) := by
  let _ := B.priority
  intro i k hik
  exact Prod.Lex.monotone_fst (B.key (B.order i)) (B.key (B.order k))
    ((monoEquivOfFin (Candidate D) rfl).monotone hik)

variable {B}

/-- The index form of rerouting. No intersection hypothesis is needed.
A tie on identical supports is witnessed by the competitor itself. -/
theorem Cuts.earlier_visible (H : B.Cuts) {n : ℕ} (e : Fin n ≃ Candidate D)
    (mono : Monotone (fun i => B.score (e i).val)) {i k : Fin n} (hk : k < i) :
    ∃ j < i, ∀ y ∈ (e j).val, y ∈ (e i).val ∨
      (y ∈ (e k).val ∧ y ∈ B.seen (e i).val) := by
  rcases H.reroute (e i).property (e k).property (mono hk.le) with
    he | ⟨r, hr, hs, sub⟩
  · exact ⟨k, hk, fun y hy => .inl ((he y).mpr hy)⟩
  obtain ⟨j, hj⟩ := e.surjective ⟨r, hr⟩
  refine ⟨j, ?_, ?_⟩
  · by_contra! hij
    have h : B.score (e i).val ≤ B.score (e j).val := mono hij
    rw [hj] at h
    exact hs.not_ge h
  · rw [hj]
    intro y hy
    exact (sub y hy).imp_right fun h => ⟨h.1, mem_seen.mpr (.inr h.2)⟩

/-- Common correctness proof for a sorted enumeration. Both constructions
below supply the enumeration and compute its visible sets. -/
def ofOrder (B : Banks D) (H : B.Cuts) {n : ℕ} (e : Fin n ≃ Candidate D)
    (mono : Monotone (fun i => B.score (e i).val))
    (visibleSet : List W → Finset W) (visible_eq : ∀ p, visibleSet p = B.seen p) :
    Family W n where
  path i := (e i).val
  tip i := (e i).val.getLast (e i).property.nonempty
  seen i := visibleSet (e i).val
  onPath i := List.getLast_mem _
  visible _ _ hy := by rw [visible_eq]; exact mem_seen.mpr (.inl hy)
  away := by
    intro i k hik hd y hy
    rw [visible_eq]
    have hl := (H.disjoint (e i).property (e k).property (mono hik.le)
      (List.disjoint_left.mpr (fun {_} => hd _))).1 y hy
    exact fun h => (mem_seen.mp h).elim hl.2 (fun h' => (H (e i).property).separates y h' hl)
  earlier := by
    intro i k hki hd y hy
    rw [visible_eq]
    have hr := (H.disjoint (e k).property (e i).property (mono hki.le)
      (List.disjoint_left.mpr (fun {_} => hd _)).symm).2 y hy
    exact mem_seen.mpr (.inr hr)
  envelope := by
    intro i k hki _
    rw [visible_eq]
    exact H.earlier_visible e mono hki

/-- A sweep family, constructed solely from the rectangle, the bank
access graph, and the one-crossing minimal separator property. -/
def family (B : Banks D) (H : B.Cuts) : Family W (Fintype.card (Candidate D)) :=
  B.ofOrder H B.order B.order_mono B.seen (fun _ => rfl)

variable (B) (H : B.Cuts)

theorem proper_path (i) : Proper D ((B.family H).path i) := (B.order i).property

theorem tip_outer (i) : (B.family H).tip i ∈ D.outer := by
  obtain ⟨x, hx, hm⟩ := (B.order i).property.finish.1
  rw [List.head?_reverse, List.getLast?_eq_some_getLast (B.order i).property.nonempty] at hx
  rw [← Option.mem_some_iff.mp hx] at hm
  exact hm

theorem path_injective : Function.Injective (B.family H).path :=
  fun _ _ he => B.order.injective (Subtype.ext he)

@[simp] theorem occurs_iff : (∃ i, (B.family H).path i = p) ↔ Proper D p := by
  constructor
  · rintro ⟨i, rfl⟩
    exact B.proper_path H i
  · intro hp
    obtain ⟨i, hi⟩ := B.order.surjective ⟨p, hp⟩
    exact ⟨i, congrArg Subtype.val hi⟩

@[simp] theorem seen_iff {x : W} {i} : x ∈ (B.family H).seen i ↔
    x ∈ (B.family H).path i ∨ B.Right ((B.family H).path i) x := mem_seen

end Banks
end

/-! ## Edge subdivision

The interior of a chord between two vertices of a cut can lie to
either side. Introducing a midpoint makes the separator test sensitive
to that distinction. Midpoints carry no colour and are erased from the
resulting family.
-/

namespace Subdivision

variable {V : Type}

abbrev Site (V : Type) := V ⊕ Sym2 V

open Sum

/-- Isolated unused pairs are harmless. Actual edges give two incidence
edges in the subdivided graph. -/
def Incident (D : Rectangle V) : Site V → Site V → Prop
  | inl x, inr e | inr e, inl x => x ∈ e ∧ e ∈ D.graph.edgeSet
  | _, _ => False

def board (D : Rectangle V) : Rectangle (Site V) where
  graph := {
    Adj := Incident D
    symm := ⟨by intro a b; cases a <;> cases b <;> simp [Incident]⟩
    loopless := ⟨by intro a; cases a <;> simp [Incident]⟩
  }
  inner := inl '' D.inner
  outer := inl '' D.outer

/-- Insert one midpoint per edge. -/
def expand : List V → List (Site V)
  | [] => []
  | [u] => [inl u]
  | u :: v :: t => inl u :: inr s(u,v) :: expand (v :: t)

/-- Erase the midpoints. -/
def erase (p : List (Site V)) : List V := p.filterMap Sum.getLeft?

variable {R : Rectangle V} {s t : List V} {u v : V}

@[simp] theorem erase_expand (s : List V) : erase (expand s) = s := by
  induction s using expand.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 u v t ih => simp [expand, erase] at ih ⊢; exact ih

@[simp] theorem mem_erase {p : List (Site V)} : u ∈ erase p ↔ inl u ∈ p := by
  simp only [erase, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, he⟩
    cases a with
    | inl y => simp at he; exact he ▸ ha
    | inr e => contradiction
  · exact fun h => ⟨inl u, h, rfl⟩

@[simp] theorem vertex_mem : inl u ∈ expand s ↔ u ∈ s := by
  rw [← mem_erase, erase_expand]

theorem endpoint_mem {e : Sym2 V} (he : inr e ∈ expand s) (hu : u ∈ e) : u ∈ s := by
  induction s using expand.induct with
  | case1 => contradiction
  | case2 => simp [expand] at he
  | case3 x y l ih =>
    simp only [expand, List.mem_cons, Sum.inr.injEq, Sum.inr_ne_inl, false_or] at he
    rcases he with rfl | he
    · rcases Sym2.mem_iff.mp hu with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (ih he)

theorem disjoint_expand (h : List.Disjoint s t) : List.Disjoint (expand s) (expand t) := by
  intro z hs ht
  cases z with
  | inl x => exact h (vertex_mem.mp hs) (vertex_mem.mp ht)
  | inr e =>
    induction e using Sym2.ind with
    | _ x y =>
      have hm : x ∈ s(x,y) := Sym2.mem_iff.mpr (.inl rfl)
      exact h (endpoint_mem hs hm) (endpoint_mem ht hm)

@[simp] theorem nodup_expand : (expand s).Nodup ↔ s.Nodup := by
  induction s using expand.induct with
  | case1 => simp [expand]
  | case2 => simp [expand]
  | case3 x y l ih =>
    simp only [expand, List.nodup_cons, List.mem_cons, Sum.inl_ne_inr, false_or,
      vertex_mem, ih]
    refine ⟨fun ⟨h, _, hn⟩ => ⟨h, hn⟩, fun ⟨h, hn⟩ => ⟨h, ?_, hn⟩⟩
    exact fun he => h (List.mem_cons.mp (endpoint_mem he (Sym2.mem_iff.mpr (.inl rfl))))

private theorem chain_in (R : Rectangle V) (e : Sym2 V) :
    (inr e :: expand (v :: t)).IsChain (board R).graph.Adj ↔
      (v ∈ e ∧ e ∈ R.graph.edgeSet) ∧ (expand (v :: t)).IsChain (board R).graph.Adj := by
  cases t <;> rw [expand, List.isChain_cons_cons] <;> rfl

@[simp] theorem chain_expand :
    (expand s).IsChain (board R).graph.Adj ↔ s.IsChain R.graph.Adj := by
  induction s using expand.induct with
  | case1 => simp [expand]
  | case2 => simp [expand]
  | case3 u v t ih =>
    rw [expand, List.isChain_cons_cons, chain_in, ih, List.isChain_cons_cons]
    change (u ∈ s(u,v) ∧ s(u,v) ∈ R.graph.edgeSet) ∧ _ ↔ _
    simp [Sym2.mem_iff]

private theorem expand_snoc (s : List V) (u v : V) :
    expand (s ++ [u, v]) = expand (s ++ [u]) ++ [inr s(u,v), inl v] := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    cases s with
    | nil => rfl
    | cons y t =>
      simp only [List.cons_append] at ih ⊢
      rw [expand, ih]
      rfl

@[simp] theorem expand_reverse (s : List V) :
    expand s.reverse = (expand s).reverse := by
  induction s using expand.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 x y l ih =>
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      expand_snoc, ← List.reverse_cons, ih]
    conv => rhs; rw [expand]
    simp [Sym2.eq_swap]

private theorem starts_expand {A : Set V} :
    Starts (inl '' A) (expand s) ↔ Starts A s := by
  cases s with
  | nil => simp [Starts, expand]
  | cons x t =>
    cases t with
    | nil => simp [Starts, expand]
    | cons y t =>
      rw [expand]
      simp only [Starts, List.head?_cons, List.tail_cons, Option.mem_some_iff,
        exists_eq_right, Set.mem_image, Sum.inl.injEq, exists_eq_left']
      constructor
      · rintro ⟨ha, hb⟩
        exact ⟨ha, fun z hz h => hb (inl z)
          (List.mem_cons_of_mem _ (vertex_mem.mpr hz)) ⟨z, h, rfl⟩⟩
      · rintro ⟨ha, hb⟩
        refine ⟨ha, ?_⟩
        rintro _ hz ⟨z, h, rfl⟩
        exact hb z (vertex_mem.mp ((List.mem_cons.mp hz).resolve_left (by simp))) h

@[simp] theorem proper_expand : Proper (board R) (expand s) ↔ Proper R s := by
  constructor
  · intro h
    exact ⟨nodup_expand.mp h.simple, chain_expand.mp h.chain, starts_expand.mp h.start,
      starts_expand.mp (by rw [expand_reverse]; exact h.finish)⟩
  · intro h
    refine ⟨nodup_expand.mpr h.simple, chain_expand.mpr h.chain, starts_expand.mpr h.start, ?_⟩
    rw [← expand_reverse]
    exact starts_expand.mpr h.finish

private theorem shape (u z : V) (t : List (Site V))
    (hn : (inl u :: t).Nodup) (hc : (inl u :: t).IsChain (board R).graph.Adj)
    (hl : (inl u :: t).getLast? = some (inl z)) :
    ∃ l : List V, inl u :: t = expand (u :: l) := by
  induction t using List.twoStepInduction generalizing u with
  | nil => exact ⟨[], rfl⟩
  | singleton a =>
    have h := (List.isChain_cons_cons.mp hc).1
    simp at hl
    subst a
    exact False.elim h
  | cons_cons a b t ih _ =>
    obtain ⟨ha, hc'⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨hb, hc''⟩ := List.isChain_cons_cons.mp hc'
    cases a with
    | inl _ => exact False.elim ha
    | inr e =>
      cases b with
      | inr _ => exact False.elim hb
      | inl y =>
        have hne : u ≠ y := by
          rintro rfl
          exact (List.nodup_cons.mp hn).1 (by simp)
        have he : e = s(u,y) := (Sym2.mem_and_mem_iff hne).mp
          ⟨(show u ∈ e ∧ _ from ha).1, (show y ∈ e ∧ _ from hb).1⟩
        have hlast : (inl y :: t).getLast? = some (inl z) := by
          simpa using hl
        obtain ⟨l, h⟩ := ih y hn.tail.tail hc'' hlast
        exact ⟨y :: l, by rw [expand, ← h, he]⟩

theorem expand_erase {p : List (Site V)} (hp : Proper (board R) p) :
    expand (erase p) = p := by
  obtain ⟨_, hx, u, _, rfl⟩ := hp.start.1
  obtain ⟨_, hz, z, _, rfl⟩ := hp.finish.1
  rw [List.head?_reverse] at hz
  cases p with
  | nil => contradiction
  | cons a t =>
    simp at hx
    subst a
    obtain ⟨l, h⟩ := shape _ _ t hp.simple hp.chain hz
    rw [h, erase_expand]

theorem proper_erase {p : List (Site V)} (hp : Proper (board R) p) :
    Proper R (erase p) := proper_expand.mp (by rw [expand_erase hp]; exact hp)

theorem cuts_iff (B : Banks (board R)) :
    B.Cuts ↔ ∀ ⦃s : List V⦄, Proper R s → B.Minimal {x | x ∈ expand s} := by
  constructor
  · exact fun h _ hs => h (proper_expand.mpr hs)
  · intro h p hp
    simpa only [expand_erase hp] using h (proper_erase hp)

noncomputable section

variable {n : ℕ}

private theorem disjoint_of_erase {p q : List (Site V)} (hp : Proper (board R) p)
    (hq : Proper (board R) q) (hd : ∀ x ∈ erase p, x ∉ erase q) :
    ∀ x ∈ p, x ∉ q := by
  have h := disjoint_expand (s := erase p) (t := erase q)
    (List.disjoint_left.mpr fun {_} => hd _)
  rw [expand_erase hp, expand_erase hq] at h
  exact fun _ hx => h hx

/-- Keep only original vertices in a finite visible set. -/
def vertices (s : Finset (Site V)) : Finset V := by
  classical
  exact s.toList.filterMap Sum.getLeft? |>.toFinset

@[simp] theorem mem_vertices {s : Finset (Site V)} : u ∈ vertices s ↔ inl u ∈ s := by
  classical
  change u ∈ (erase s.toList).toFinset ↔ _
  simp

/-- Erasure on families. If two subdivided paths share an edge midpoint,
they also share its endpoints. Consequently checking disjointness on
the retained vertices suffices. -/
def project (F : Family (Site V) n) (hF : ∀ i, Proper (board R) (F.path i)) :
    Family V n where
  path i := erase (F.path i)
  tip i := (erase (F.path i)).getLast (proper_erase (hF i)).nonempty
  seen i := vertices (F.seen i)
  onPath _ := List.getLast_mem _
  visible i _ h := mem_vertices.mpr (F.visible i _ (mem_erase.mp h))
  away := by
    intro i k hik hd y hy hm
    exact F.away hik (disjoint_of_erase (hF i) (hF k) hd) _
      (mem_erase.mp hy) (mem_vertices.mp hm)
  earlier := by
    intro i k hki hd y hy
    exact mem_vertices.mpr (F.earlier hki (disjoint_of_erase (hF i) (hF k) hd) _
      (mem_erase.mp hy))
  envelope := by
    rintro i k hki ⟨y, hy, hy'⟩
    obtain ⟨j, hj, hsub⟩ := F.envelope hki ⟨_, mem_erase.mp hy, mem_erase.mp hy'⟩
    refine ⟨j, hj, fun z hz => ?_⟩
    rcases hsub _ (mem_erase.mp hz) with h | ⟨h, hs⟩
    · exact .inl (mem_erase.mpr h)
    · exact .inr ⟨mem_erase.mpr h, mem_vertices.mpr hs⟩

variable [Fintype V] (B : Banks (board R)) (H : B.Cuts)

/-- The rightmost sweep on the *unsubdivided* vertex set. It suffices
to check minimal separation for the expanded proper paths of `R`. -/
def family (B : Banks (board R)) (H : B.Cuts) :
    Family V (Fintype.card (Candidate (board R))) :=
  project (B.family H) (B.proper_path H)

theorem expand_path (i) : expand ((family B H).path i) = (B.family H).path i :=
  expand_erase (B.proper_path H i)

theorem proper_path (i) : Proper R ((family B H).path i) :=
  proper_erase (B.proper_path H i)

theorem tip_outer (i) : (family B H).tip i ∈ R.outer := by
  obtain ⟨x, hx, hm⟩ := (proper_path B H i).finish.1
  rw [List.head?_reverse, List.getLast?_eq_some_getLast (proper_path B H i).nonempty] at hx
  rw [← Option.mem_some_iff.mp hx] at hm
  exact hm

theorem path_injective : Function.Injective (family B H).path := by
  intro i k he
  apply B.path_injective H
  rw [← expand_path, ← expand_path, he]

@[simp] theorem occurs_iff : (∃ i, (family B H).path i = s) ↔ Proper R s := by
  constructor
  · rintro ⟨i, rfl⟩
    exact proper_path B H i
  · intro hs
    obtain ⟨i, hi⟩ := (B.occurs_iff H).mpr (proper_expand.mpr hs)
    exact ⟨i, (congrArg erase hi).trans (erase_expand _)⟩

@[simp] theorem seen_iff {x : V} {i} : x ∈ (family B H).seen i ↔
    x ∈ (family B H).path i ∨ B.Right (expand ((family B H).path i)) (inl x) := by
  change x ∈ vertices ((B.family H).seen i) ↔ _
  rw [mem_vertices, B.seen_iff, ← expand_path, vertex_mem]

theorem disjoint_sides {i k} (hik : i < k)
    (hd : List.Disjoint ((family B H).path i) ((family B H).path k)) :
    (∀ x ∈ (family B H).path k, B.Left (expand ((family B H).path i)) (inl x)) ∧
    (∀ x ∈ (family B H).path i, B.Right (expand ((family B H).path k)) (inl x)) := by
  have hd' := disjoint_expand hd
  rw [expand_path, expand_path] at hd' ⊢
  obtain ⟨hl, hr⟩ := H.disjoint (B.proper_path H i) (B.proper_path H k)
    (B.order_mono hik.le) hd'
  exact ⟨fun _ hx => hl _ (mem_erase.mp hx), fun _ hx => hr _ (mem_erase.mp hx)⟩

end
end Subdivision

/-! ## Computing the sides from the finite graph -/

namespace Banks

variable [Fintype W] [DecidableEq W] (B : Banks D)
variable [DecidableRel B.graph.Adj] [DecidablePred (· ∈ B.seed true)]

/-- One breadth-first expansion, never entering a blocked site. -/
def grow (p : List W) (s : Finset W) : Finset W :=
  s ∪ Finset.univ.filter fun x => x ∉ p ∧
    (x ∈ B.seed true ∨ ∃ y ∈ s, B.graph.Adj y x)

/-- Flood from the right, for a bounded number of rounds. -/
def flood (p : List W) : ℕ → Finset W
  | 0 => ∅
  | n + 1 => B.grow p (flood p n)

variable {B} {x : W} {n : ℕ}

private theorem mem_grow {s : Finset W} : x ∈ B.grow p s ↔ x ∈ s ∨
    x ∉ p ∧ (x ∈ B.seed true ∨ ∃ y ∈ s, B.graph.Adj y x) := by
  simp [grow]

theorem flood_sound (h : x ∈ B.flood p n) : B.Right p x := by
  induction n generalizing x with
  | zero => simp [flood] at h
  | succ n ih =>
    rcases mem_grow.mp h with h | ⟨hx, hs | ⟨y, hy, he⟩⟩
    · exact ih h
    · exact ⟨.seed hs, hx⟩
    · exact (ih hy).step he hx

private theorem flood_stable (B : Banks D) [DecidableRel B.graph.Adj]
    [DecidablePred (· ∈ B.seed true)] (p : List W) :
    B.flood p (Fintype.card W + 1) = B.flood p (Fintype.card W) := by
  have bound : ∀ k, B.flood p (k + 1) = B.flood p k ∨ k < (B.flood p (k + 1)).card := by
    intro k
    have grows (i : ℕ) (h : B.flood p (i + 1) ≠ B.flood p i) :
        (B.flood p i).card < (B.flood p (i + 1)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun _ hx => mem_grow.mpr (.inl hx), Ne.symm h⟩)
    induction k with
    | zero => exact or_iff_not_imp_left.mpr fun he =>
        lt_of_le_of_lt (Nat.zero_le _) (grows 0 he)
    | succ k ih =>
      rcases ih with h | h
      · exact .inl (congrArg (B.grow p) h)
      · exact or_iff_not_imp_left.mpr fun he => lt_of_le_of_lt h (grows _ he)
  exact (bound _).resolve_right (Nat.not_lt.mpr (Finset.card_le_univ _))

theorem mem_flood : x ∈ B.flood p (Fintype.card W) ↔ B.Right p x := by
  refine ⟨flood_sound, ?_⟩
  rintro ⟨h, hx⟩
  induction h with
  | seed h =>
    rw [← flood_stable, flood]
    exact mem_grow.mpr (.inr ⟨hx, .inl h⟩)
  | step _ hy e ih =>
    rw [← flood_stable, flood]
    exact mem_grow.mpr (.inr ⟨hx, .inr ⟨_, ih hy, e⟩⟩)

end Banks

namespace Algorithm

variable [Fintype W] [LinearOrder W]

def startsDec (s : Set W) [DecidablePred (· ∈ s)] (l : List W) :
    Decidable (Starts s l) := by
  cases l with
  | nil => exact .isFalse (by simp [Starts])
  | cons x xs =>
    exact decidable_of_iff (x ∈ s ∧ ∀ y ∈ xs, y ∉ s) (by simp [Starts])

variable (D : Rectangle W) [DecidableRel D.graph.Adj]
  [DecidablePred (· ∈ D.inner)] [DecidablePred (· ∈ D.outer)]

def properDec (p : List W) : Decidable (Proper D p) := by
  letI := startsDec D.inner p
  letI := startsDec D.outer p.reverse
  exact decidable_of_iff (p.Nodup ∧ p.IsChain D.graph.Adj ∧
    Starts D.inner p ∧ Starts D.outer p.reverse)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩,
      fun h => ⟨h.simple, h.chain, h.start, h.finish⟩⟩

/-- Exhaustive finite enumeration before sorting. -/
@[instance_reducible] def candidates : Fintype (Candidate D) := by
  letI : DecidablePred (Proper D) := properDec D
  let s := Finset.univ.map (⟨Subtype.val, Subtype.val_injective⟩ :
    {l : List W // l.Nodup} ↪ List W)
  apply Fintype.subtype (s.filter (Proper D))
  intro p
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro hp
  exact Finset.mem_map.mpr ⟨⟨p, hp.simple⟩, Finset.mem_univ _, rfl⟩

variable {D} (B : Banks D) [DecidableRel B.graph.Adj] [DecidablePred (· ∈ B.seed true)]

/-- Rank by flood size, resolving ties lexicographically. -/
def key (p : Candidate D) : Lex (ℕ × List W) :=
  toLex ((B.flood p.val (Fintype.card W)).card, p.val)

@[instance_reducible] def priority : LinearOrder (Candidate D) :=
  LinearOrder.lift' (key B) fun _ _ he =>
    Subtype.ext (congrArg (fun t : Lex (ℕ × List W) => (ofLex t).2) he)

def count (D : Rectangle W) [DecidableRel D.graph.Adj] [DecidablePred (· ∈ D.inner)]
    [DecidablePred (· ∈ D.outer)] : ℕ := @Fintype.card (Candidate D) (candidates D)

def order : Fin (count D) ≃ Candidate D :=
  letI := candidates D
  letI := priority B
  (monoEquivOfFin (Candidate D) rfl).toEquiv

def seen (p : List W) := p.toFinset ∪ B.flood p (Fintype.card W)

omit [DecidableRel D.graph.Adj] [DecidablePred (· ∈ D.inner)]
  [DecidablePred (· ∈ D.outer)] in
theorem seen_eq : seen B p = B.seen p := by
  ext
  simp [seen, Banks.mem_flood]

theorem order_mono : Monotone (fun i => B.score (order B i).val) := by
  let _ := candidates D
  let _ := priority B
  have h (s : Candidate D) : B.score s.val = (ofLex (key B s)).1 := by
    have he : B.right s.val = B.flood s.val (Fintype.card W) := by
      ext
      simp [Banks.mem_flood]
    exact congrArg Finset.card he
  intro i k hik
  dsimp only
  rw [h, h]
  have hmono := (monoEquivOfFin (Candidate D) (k := count D) rfl).map_rel_iff'.mpr hik
  exact Prod.Lex.monotone_fst (key B (order B i)) (key B (order B k)) hmono

/-- Executable sweep with fixed lexicographic tie-breaking. The proof
of separation has no computational content. -/
def family (H : B.Cuts) : Family W (count D) :=
  B.ofOrder H (order B) (order_mono B) (seen B) (fun _ => seen_eq B)

theorem proper_path (H : B.Cuts) (i) : Proper D ((family B H).path i) :=
  (order B i).property

theorem path_injective (H : B.Cuts) : Function.Injective (family B H).path :=
  fun _ _ he => (order B).injective (Subtype.ext he)

theorem occurs_iff (H : B.Cuts) : (∃ i, (family B H).path i = p) ↔ Proper D p := by
  constructor
  · rintro ⟨i, rfl⟩
    exact proper_path B H i
  · intro hp
    obtain ⟨i, hi⟩ := (order B).surjective ⟨p, hp⟩
    exact ⟨i, congrArg Subtype.val hi⟩

theorem seen_iff (H : B.Cuts) {x : W} {i} : x ∈ (family B H).seen i ↔
    x ∈ (family B H).path i ∨ B.Right ((family B H).path i) x := by
  change x ∈ seen B (order B i).val ↔ _
  rw [seen_eq]
  exact Banks.mem_seen

end Algorithm

/-! ## From topological crosscuts to the finite separator test

Take `X` to be the rectangle with its relative topology. Partition it
into finitely many preconnected cells. These can be vertices, open edge
interiors and faces, with the two witness segments attached to their
respective boundary vertices. Face labels can be isolated vertices of
the crossing graph. In the subdivision model, unused unordered pairs
are available for such labels. The access graph below is constructed
from the partition. The only separation input is about one crosscut
at a time.
-/

variable {X : Type*} [TopologicalSpace X]

/-- A cell may be empty (e.g. an unused pair of vertices). Only the
crossing graph edges must join nonempty cells with connected union. -/
structure Cells (D : Rectangle W) (X : Type*) [TopologicalSpace X] where
  label : X → W
  bank : Bool → X
  connected : ∀ x, IsPreconnected {z | label z = x}
  incident : ∀ ⦃x y⦄, D.graph.Adj x y →
    {z | label z = x}.Nonempty ∧ {z | label z = y}.Nonempty ∧
    IsPreconnected ({z | label z = x} ∪ {z | label z = y})

namespace Cells

def cell (C : Cells D X) (x : W) : Set X := {z | C.label z = x}

/-- Adjacency means one can pass between the two cells without using
any other cell. In particular an open edge and its endpoint are adjacent. -/
def banks (C : Cells D X) : Banks D where
  graph := {
    Adj x y := x ≠ y ∧ (C.cell x).Nonempty ∧ (C.cell y).Nonempty ∧
      IsPreconnected (C.cell x ∪ C.cell y)
    symm := ⟨by
      rintro x y ⟨h, hx, hy, hc⟩
      exact ⟨h.symm, hy, hx, Set.union_comm _ _ ▸ hc⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩
  }
  extendsGraph := fun {_ _} h => ⟨h.ne, C.incident h⟩
  seed b := {C.label (C.bank b)}

/-- The complement of a single cut consists of two open preconnected
sides, each touching every cut cell in its closure. -/
structure Crosscut (C : Cells D X) (A : Set W) (U : Bool → Set X) : Prop where
  isOpen : ∀ b, IsOpen (U b)
  connected : ∀ b, IsPreconnected (U b)
  bank : ∀ b, C.bank b ∈ U b
  disjoint : Disjoint (U true) (U false)
  complement : ∀ z, C.label z ∉ A ↔ z ∈ U true ∪ U false
  boundary : ∀ x ∈ A, ∀ b, ∃ z ∈ closure (U b), C.label z = x

variable {C : Cells D X} {A : Set W} {U : Bool → Set X} {x y : W} {b : Bool} {z : X}

private theorem contact (hz : z ∈ closure (C.cell x)) (hne : x ≠ C.label z) :
    C.banks.graph.Adj x (C.label z) := by
  have hn : (C.cell x).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, closure_empty] at hz
    contradiction
  refine ⟨hne, hn, ⟨z, rfl⟩, ?_⟩
  have h : IsPreconnected (insert z (C.cell x)) := by
    apply (C.connected x).subset_closure (Set.subset_insert _ _)
    exact Set.insert_subset hz subset_closure
  have hu := h.union z (Set.mem_insert _ _) (show z ∈ C.cell (C.label z) from rfl)
    (C.connected (C.label z))
  rw [Set.insert_union, Set.insert_eq_of_mem (Set.mem_union_right _ (show
    z ∈ C.cell (C.label z) from rfl))] at hu
  exact hu

private theorem Crosscut.one_side (h : C.Crosscut A U) {S : Set X} (hs : IsPreconnected S)
    (ha : ∀ z ∈ S, C.label z ∉ A) (hi : (S ∩ U b).Nonempty) : S ⊆ U b := by
  have sub : S ⊆ U true ∪ U false := fun z hz => (h.complement z).mp (ha z hz)
  cases b
  · exact hs.subset_right_of_subset_union (h.isOpen _) (h.isOpen _) h.disjoint sub hi
  · exact hs.subset_left_of_subset_union (h.isOpen _) (h.isOpen _) h.disjoint sub hi

/-- Graph access cannot jump from one topological side to the other. -/
theorem Crosscut.cell_subset (h : C.Crosscut A U) (hx : C.banks.OpenSide b A x) :
    (C.cell x).Nonempty ∧ C.cell x ⊆ U b := by
  obtain ⟨ha, hn⟩ := hx
  induction ha with
  | @seed x hx =>
    change x = C.label (C.bank b) at hx
    subst x
    exact ⟨⟨_, rfl⟩, h.one_side (C.connected _)
      (fun _ he => by rw [show C.label _ = _ from he]; exact hn)
      ⟨C.bank b, rfl, h.bank b⟩⟩
  | @step x y _ hx e ih =>
    obtain ⟨_, _, hy, hc⟩ := e
    obtain ⟨⟨z, hz⟩, sub⟩ := ih hx
    refine ⟨hy, Set.Subset.trans Set.subset_union_right
      (h.one_side hc ?_ ⟨z, .inl hz, sub hz⟩)⟩
    rintro w (hw | hw)
    · rw [show C.label w = x from hw]
      exact hx
    · rw [show C.label w = y from hw]
      exact hn

theorem Crosscut.separates (h : C.Crosscut A U) : C.banks.Separates A := by
  intro x hr hl
  obtain ⟨⟨z, hz⟩, s⟩ := h.cell_subset hr
  exact Set.disjoint_left.mp h.disjoint (s hz) ((h.cell_subset hl).2 hz)

variable [Finite W]

/-- A limit point of a union of finitely many cells is incident to at
least one of these cells. This is where finiteness of the partition enters. -/
private theorem limit_cell {S : Set W} (hz : z ∈ closure (C.label ⁻¹' S)) :
    ∃ x ∈ S, x = C.label z ∨ C.banks.graph.Adj x (C.label z) := by
  have he : C.label ⁻¹' S = ⋃ x ∈ S, C.cell x := by
    ext t
    simp [cell]
  rw [he, (Set.toFinite S).closure_biUnion] at hz
  obtain ⟨x, hx, h⟩ := Set.mem_iUnion₂.mp hz
  exact ⟨x, hx, or_iff_not_imp_left.mpr (contact h)⟩

private theorem approach_limit
    (hz : z ∈ closure (C.label ⁻¹' {x | C.banks.OpenSide b A x})) :
    C.banks.Approach b A (C.label z) := by
  obtain ⟨x, hx, h | h⟩ := limit_cell hz
  · rw [← h]
    exact hx.1
  · exact .step hx.1 hx.2 h

/-- Conversely, the finite access graph reaches every point of the
appropriate side, even when a route through the side visits a cell
infinitely often. -/
theorem Crosscut.reachable (h : C.Crosscut A U) (hz : z ∈ U b) :
    C.banks.OpenSide b A (C.label z) := by
  let R : Set W := {x | C.banks.OpenSide b A x}
  let L : Set W := {x | x ∉ A ∧ x ∉ R}
  have off : ∀ w ∈ U b, C.label w ∉ A := by
    intro w hw
    apply (h.complement w).mpr
    cases b
    · exact .inr hw
    · exact .inl hw
  have cover : U b ⊆ closure (C.label ⁻¹' R) ∪ closure (C.label ⁻¹' L) := by
    intro w hw
    by_cases hr : C.label w ∈ R
    · exact .inl (subset_closure hr)
    · exact .inr (subset_closure (show C.label w ∈ L from ⟨off _ hw, hr⟩))
  by_contra hn
  have hb : C.label (C.bank b) ∈ R := ⟨.seed rfl, off _ (h.bank b)⟩
  obtain ⟨w, hw, hr, hl⟩ := isPreconnected_closed_iff.mp (h.connected b) _ _
    isClosed_closure isClosed_closure cover ⟨_, h.bank b, subset_closure hb⟩
    ⟨z, hz, subset_closure (show C.label z ∈ L from ⟨off _ hz, hn⟩)⟩
  have hw' : C.banks.OpenSide b A (C.label w) := ⟨approach_limit hr, off _ hw⟩
  obtain ⟨x, hx, he | he⟩ := limit_cell hl
  · exact hx.2 (he.symm ▸ hw')
  · exact hx.2 (hw'.step he.symm hx.1)

/-- A topological crosscut gives a minimal vertex separator in the
computed cell graph. -/
theorem Crosscut.minimal (h : C.Crosscut A U) : C.banks.Minimal A := by
  apply Banks.minimal_of_approach h.separates
  intro x hx b
  obtain ⟨z, hz, rfl⟩ := h.boundary x hx b
  exact approach_limit (closure_mono (fun _ hw => h.reachable hw) hz)

/-- The required finite input follows from the ordinary single-crosscut
statement. No comparison of two different crosscuts is required. -/
theorem cuts (C : Cells D X) (h : ∀ ⦃p⦄, Proper D p →
    ∃ U, C.Crosscut {x | x ∈ p} U) : C.banks.Cuts := by
  intro p hp
  obtain ⟨_, hU⟩ := h hp
  exact hU.minimal

end Cells

/-! ## Strict priority for gains at a vertex or at a chord -/

namespace Subdivision

open Sum

variable {V : Type} {R : Rectangle V} {B : Banks (board R)}
  {s t : List V} {u v : V}

def Right (B : Banks (board R)) (s : List V) (u : V) : Prop :=
  B.Right (expand s) (inl u)

/-- The edge interior is strictly on the right. Its endpoints need
not be strictly on the right. -/
def Chord (B : Banks (board R)) (s : List V) (u v : V) : Prop :=
  B.Right (expand s) (inr s(u,v))

theorem midpoint_mem (h : [u, v] <:+: s) : inr s(u,v) ∈ expand s := by
  obtain ⟨a, b, rfl⟩ := h
  induction a with
  | nil => simp [expand]
  | cons x a ih =>
    cases a with
    | nil => simp only [List.cons_append, List.nil_append] at ih ⊢; rw [expand]; simp [ih]
    | cons y a =>
      simp only [List.cons_append] at ih ⊢
      rw [expand]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ih)

theorem chord_of_right (e : R.graph.Adj u v) (h : Right B s v) :
    Chord B s u v := by
  have he : (board R).graph.Adj (inl v) (inr s(u,v)) :=
    ⟨Sym2.mem_iff.mpr (.inr rfl), e⟩
  exact Banks.carry he (fun hm => h.2 (vertex_mem.mpr
    (endpoint_mem hm (Sym2.mem_iff.mpr (.inr rfl))))) h

theorem endpoints_of_chord (e : R.graph.Adj u v) (h : Chord B s u v) :
    (Right B s u ∨ u ∈ s) ∧ (Right B s v ∨ v ∈ s) := by
  constructor
  · refine or_iff_not_imp_right.mpr fun hu => Banks.carry
      (show (board R).graph.Adj (inr s(u,v)) (inl u) from
        ⟨Sym2.mem_iff.mpr (.inl rfl), e⟩) (fun h' => hu (vertex_mem.mp h')) h
  · refine or_iff_not_imp_right.mpr fun hv => Banks.carry
      (show (board R).graph.Adj (inr s(u,v)) (inl v) from
        ⟨Sym2.mem_iff.mpr (.inr rfl), e⟩) (fun h' => hv (vertex_mem.mp h')) h

theorem barrier (e : R.graph.Adj u v) (h : Right B s v) : Right B s u ∨ u ∈ s :=
  (endpoints_of_chord e (chord_of_right e h)).1

/-- Permitted edges either meet the right, follow a directed step of
the old path, or have a strictly right interior. -/
def Permitted (B : Banks (board R)) (s : List V) (u v : V) : Prop :=
  Right B s u ∨ Right B s v ∨ [u, v] <:+: s ∨ Chord B s u v

private theorem permitted_sites (e : R.graph.Adj u v) (h : Permitted B s u v) :
    (∀ z ∈ expand [u,v], z ∈ expand s ∨ B.Right (expand s) z) := by
  by_cases he : [u,v] <:+: s
  · intro z hz
    left
    simp only [expand, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact vertex_mem.mpr (he.subset (by simp))
    · exact midpoint_mem he
    · exact vertex_mem.mpr (he.subset (by simp))
  have hc : Chord B s u v := by
    rcases h with hu | hv | h | h
    · have h' := chord_of_right e.symm hu
      unfold Chord at h' ⊢
      rwa [Sym2.eq_swap] at h'
    · exact chord_of_right e hv
    · exact (he h).elim
    · exact h
  obtain ⟨hu, hv⟩ := endpoints_of_chord e hc
  intro z hz
  simp only [expand, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact hu.symm.imp_left vertex_mem.mpr
  · exact .inr hc
  · exact hv.symm.imp_left vertex_mem.mpr

private theorem visible_walk (hc : t.IsChain R.graph.Adj)
    (hs : t.IsChain (Permitted B s)) (ht : 2 ≤ t.length) :
    ∀ z ∈ expand t, z ∈ expand s ∨ B.Right (expand s) z := by
  induction t using expand.induct with
  | case1 => simp at ht
  | case2 => simp at ht
  | case3 x y l ih =>
    obtain ⟨e, hc⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨h, hs⟩ := List.isChain_cons_cons.mp hs
    have hw := permitted_sites e h
    cases l with
    | nil => exact hw
    | cons a l =>
      intro z hz
      rw [expand] at hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hw _ (by simp [expand])
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hw _ (by simp [expand])
      exact ih hc hs (by simp) _ hz

variable [Fintype V] (B) (H : B.Cuts)
  {i k : Fin (Fintype.card (Candidate (board R)))}

theorem gain (hs : ((family B H).path k).IsChain (Permitted B ((family B H).path i)))
    {z : Site V} (hz : z ∈ expand ((family B H).path k))
    (hr : B.Right (expand ((family B H).path i)) z) : k < i := by
  have hall : ∀ x ∈ expand ((family B H).path k),
      x ∈ expand ((family B H).path i) ∨ B.Right (expand ((family B H).path i)) x := by
    by_cases h : 2 ≤ ((family B H).path k).length
    · exact visible_walk (proper_path B H k).chain hs h
    generalize (family B H).path k = t at h hz ⊢
    cases t with
    | nil => simp [expand] at hz
    | cons x t =>
      have he : t = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
      subst t
      simp [expand] at hz ⊢
      subst z
      exact .inr hr
  rw [expand_path, expand_path] at hall
  rw [expand_path] at hz hr
  have hi := H.improves (B.proper_path H i) (B.proper_path H k) hall hz hr
  exact lt_of_not_ge fun hik => hi.not_ge (B.order_mono hik)

theorem priority
    (hs : ((family B H).path k).IsChain (fun x y => Right B ((family B H).path i) x ∨
      Right B ((family B H).path i) y ∨ [x, y] <:+: (family B H).path i))
    (hr : ∃ v ∈ (family B H).path k, Right B ((family B H).path i) v) : k < i := by
  obtain ⟨v, hv, hr⟩ := hr
  exact gain B H (hs.imp fun _ _ h => h.imp_right fun h' => h'.imp_right Or.inl)
    (vertex_mem.mpr hv) hr

omit [Fintype V] in
theorem shortcut_chain {P : V → V → Prop} {a b c : List V}
    (h : (a ++ u :: (b ++ v :: c)).IsChain P) (he : P u v) :
    (a ++ u :: v :: c).IsChain P := by
  obtain ⟨h₁, h₂⟩ := List.isChain_split.mp h
  exact List.isChain_split.mpr ⟨h₁, List.isChain_cons_cons.mpr
    ⟨he, (List.isChain_cons_split.mp h₂).2⟩⟩

theorem shortcut {a b c : List V}
    (hi : (family B H).path i = a ++ u :: (b ++ v :: c))
    (hc : Chord B ((family B H).path i) u v)
    (hk : (family B H).path k = a ++ u :: v :: c) : k < i := by
  apply gain B H _ _ hc
  · have h : ((family B H).path i).IsChain (Permitted B ((family B H).path i)) :=
      (List.isChain_isInfix _).imp fun _ _ h => .inr (.inr (.inl h))
    rw [hk]
    apply shortcut_chain (b := b) _ (.inr (.inr (.inr hc)))
    exact hi ▸ h
  · rw [hk]
    exact midpoint_mem ⟨a, c, by simp⟩

end Subdivision

/-! ## Returning to the ambient vertex type -/

variable {V : Type} {n : ℕ}

private theorem pulls_disjoint (e : W ↪ V) (h : ∀ x ∈ p.map e, x ∉ q.map e) :
    ∀ x ∈ p, x ∉ q :=
  fun x hx hy => h (e x) (List.mem_map_of_mem hx) (List.mem_map_of_mem hy)

/-- An injective relabelling, in particular inclusion of the finite belt
into the original, possibly infinite, graph. -/
def relabel (e : W ↪ V) (F : Family W n) : Family V n where
  path i := (F.path i).map e
  tip i := e (F.tip i)
  seen i := (F.seen i).map e
  onPath i := List.mem_map_of_mem (F.onPath i)
  visible := by
    intro i y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact Finset.mem_map.mpr ⟨x, F.visible i x hx, rfl⟩
  away := by
    intro i k hik hd y hy hs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨z, hz, he⟩ := Finset.mem_map.mp hs
    exact F.away hik (pulls_disjoint e hd) x hx (e.injective he ▸ hz)
  earlier := by
    intro i k hki hd y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact Finset.mem_map.mpr ⟨x, F.earlier hki (pulls_disjoint e hd) x hx, rfl⟩
  envelope := by
    rintro i k hk ⟨x, hx, hx'⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, hs⟩ := F.envelope hk
      ⟨y, hy, (List.mem_map_of_injective e.injective).mp hx'⟩
    refine ⟨j, hj, ?_⟩
    intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    rcases hs w hw with hm | ⟨hm, hv⟩
    · exact .inl (List.mem_map_of_mem hm)
    · exact .inr ⟨List.mem_map_of_mem hm, Finset.mem_map.mpr ⟨w, hv, rfl⟩⟩

theorem Starts.iff_head {A : Set W} (hn : p.Nodup) :
    Starts A p ↔ (∃ x ∈ A, p.head? = some x) ∧
      ∀ x ∈ p, x ∈ A → p.head? = some x := by
  cases p with
  | nil => simp [Starts]
  | cons u t =>
    simp only [Starts, List.head?_cons, List.tail_cons, Option.mem_some_iff, List.mem_cons,
      Option.some.injEq]
    constructor
    · rintro ⟨⟨x, hx, hm⟩, h⟩
      refine ⟨⟨x, hm, hx⟩, ?_⟩
      rintro y (rfl | hy) ha
      · rfl
      · exact (h y hy ha).elim
    · rintro ⟨⟨x, hm, hx⟩, h⟩
      refine ⟨⟨x, hx, hm⟩, ?_⟩
      intro y hy ha
      exact (List.nodup_cons.mp hn).1 ((h y (.inr hy) ha).symm ▸ hy)

/-- The endpoint formulation used when tracing arms. -/
theorem proper_iff : Proper D p ↔
    p.Nodup ∧ IsVertexWalk D.graph p ∧
    (∃ v ∈ D.inner, p.head? = some v) ∧ (∃ v ∈ D.outer, p.getLast? = some v) ∧
    (∀ v ∈ p, v ∈ D.inner → p.head? = some v) ∧
    (∀ v ∈ p, v ∈ D.outer → p.getLast? = some v) := by
  have finish (h : p.Nodup) : Starts D.outer p.reverse ↔
      (∃ x ∈ D.outer, p.getLast? = some x) ∧
        ∀ x ∈ p, x ∈ D.outer → p.getLast? = some x := by
    simpa using (Starts.iff_head (A := D.outer) (List.nodup_reverse.mpr h))
  constructor
  · intro h
    have a := (Starts.iff_head h.simple).mp h.start
    have b := (finish h.simple).mp h.finish
    exact ⟨h.simple, h.walk, a.1, b.1, a.2, b.2⟩
  · rintro ⟨hn, hw, ha, hb, hf, hl⟩
    exact ⟨hn, List.isChain_iff_getElem.mpr hw, (Starts.iff_head hn).mpr ⟨ha, hf⟩,
      (finish hn).mpr ⟨hb, hl⟩⟩

namespace Belt

open Subdivision

def restrict (R : Rectangle V) (K : Set V) : Rectangle K where
  graph := R.graph.induce K
  inner := Subtype.val ⁻¹' R.inner
  outer := Subtype.val ⁻¹' R.outer

variable {R : Rectangle V} {K : Set V} {l : List K} {s : List V}

private theorem starts_map {A : Set V} :
    Starts A (l.map Subtype.val) ↔ Starts (Subtype.val ⁻¹' A) l := by
  cases l with
  | nil => simp [Starts]
  | cons u t => simp [Starts]

theorem proper_map :
    Proper R (l.map Subtype.val) ↔ Proper (restrict R K) l := by
  constructor
  · intro h
    exact ⟨h.simple.of_map _, (List.isChain_map (R := R.graph.Adj) Subtype.val).mp h.chain,
      starts_map.mp h.start, starts_map.mp (by rw [List.map_reverse]; exact h.finish)⟩
  · intro h
    refine ⟨h.simple.map Subtype.val_injective, (List.isChain_map _).mpr h.chain,
      starts_map.mpr h.start, ?_⟩
    rw [← List.map_reverse]
    exact starts_map.mpr h.finish

private theorem reflect_edge {x y : K} (h : [x.val, y.val] <:+: l.map Subtype.val) :
    [x, y] <:+: l := by
  induction l using List.twoStepInduction with
  | nil => simp at h
  | singleton a => simp [List.infix_cons_iff, List.cons_prefix_cons] at h
  | cons_cons a b t _ ih =>
    rw [List.map_cons, List.infix_cons_iff] at h
    apply List.infix_cons_iff.mpr
    rcases h with h | h
    · simp only [List.map_cons, List.cons_prefix_cons] at h
      exact .inl (List.cons_prefix_cons.mpr ⟨Subtype.ext h.1,
        List.cons_prefix_cons.mpr ⟨Subtype.ext h.2.1, List.nil_prefix⟩⟩)
    · exact .inr (ih b h)

noncomputable section

variable [Fintype K] (B : Banks (board (restrict R K))) (H : B.Cuts)

def family : Family V (Fintype.card (Candidate (board (restrict R K)))) :=
  relabel (Function.Embedding.subtype (· ∈ K)) (Subdivision.family B H)

theorem path_injective : Function.Injective (family B H).path :=
  Subtype.val_injective.list_map.comp (Subdivision.path_injective B H)

theorem proper (i) : Proper R ((family B H).path i) :=
  proper_map.mpr (Subdivision.proper_path B H i)

theorem inside (i) : ∀ v ∈ (family B H).path i, v ∈ K := by
  intro v hv
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
  exact u.property

theorem tip (i) : ((family B H).path i).getLast? = some ((family B H).tip i) := by
  change (((Subdivision.family B H).path i).map Subtype.val).getLast? = _
  rw [List.getLast?_map, List.getLast?_eq_some_getLast (Subdivision.proper_path B H i).nonempty]
  rfl

theorem complete (hs : Proper R s) (hin : ∀ x ∈ s, x ∈ K) :
    ∃ i, (family B H).path i = s := by
  let p : List K := s.attachWith (· ∈ K) hin
  have he : p.map Subtype.val = s := by simp [p]
  obtain ⟨i, hi⟩ := (Subdivision.occurs_iff B H).mpr
    ((proper_map (l := p)).mp (he.symm ▸ hs))
  refine ⟨i, ?_⟩
  exact (congrArg (List.map Subtype.val) hi).trans he

def right (i : Fin (Fintype.card (Candidate (board (restrict R K))))) : Set V :=
  Subtype.val '' {u | Right B ((Subdivision.family B H).path i) u}

def chord (i : Fin (Fintype.card (Candidate (board (restrict R K))))) (y x : V) : Prop :=
  ∃ u v : K, u.val = y ∧ v.val = x ∧ Chord B ((Subdivision.family B H).path i) u v

theorem buffered (i) : right B H i ⊆ K := by
  rintro _ ⟨u, _, rfl⟩
  exact u.property

@[simp] theorem right_iff {i} {u : K} :
    u.val ∈ right B H i ↔ Right B ((Subdivision.family B H).path i) u := by
  simp [right]

@[simp] theorem chord_iff {i} {u v : K} :
    chord B H i u.val v.val ↔ Chord B ((Subdivision.family B H).path i) u v := by
  constructor
  · rintro ⟨w, z, h, h', hc⟩
    rwa [← Subtype.ext h, ← Subtype.ext h']
  · exact fun h => ⟨_, _, rfl, rfl, h⟩

theorem off (i) : ∀ v ∈ right B H i, v ∉ (family B H).path i := by
  rintro _ ⟨u, hu, rfl⟩ h
  exact hu.2 (vertex_mem.mpr ((List.mem_map_of_injective Subtype.val_injective).mp h))

theorem barrier (closed : ∀ ⦃u v⦄, R.graph.Adj u v → v ∈ K → u ∈ K)
    (i) {u v : V} (e : R.graph.Adj u v) (h : v ∈ right B H i) :
    u ∈ right B H i ∨ u ∈ (family B H).path i := by
  obtain ⟨v, hv, rfl⟩ := h
  let w : K := ⟨u, closed e v.property⟩
  have h' := Subdivision.barrier (show (restrict R K).graph.Adj w v from e) hv
  exact h'.imp (fun h => ⟨w, h, rfl⟩) (fun h => List.mem_map_of_mem h)

theorem priority (i k) (hs : ((family B H).path k).IsChain (fun x y =>
    x ∈ right B H i ∨ y ∈ right B H i ∨ [x, y] <:+: (family B H).path i))
    (hg : ∃ v ∈ (family B H).path k, v ∈ right B H i) : k < i := by
  apply Subdivision.priority B H
  · have hm := (List.isChain_map (Subtype.val : K → V)).mp hs
    refine hm.imp ?_
    intro x y h
    exact h.imp (right_iff B H).mp fun h' =>
      h'.imp (right_iff B H).mp reflect_edge
  · obtain ⟨_, hv, v, hm, rfl⟩ := hg
    exact ⟨v, (List.mem_map_of_injective Subtype.val_injective).mp hv, hm⟩

theorem shortcut {i k} {a b c : List V} {y x : V}
    (hi : (family B H).path i = a ++ y :: (b ++ x :: c))
    (hc : chord B H i y x)
    (hk : (family B H).path k = a ++ y :: x :: c) : k < i := by
  obtain ⟨u, v, rfl, rfl, hc⟩ := hc
  apply Subdivision.gain B H _ _ hc
  · let P := fun y x => [y, x] <:+: (family B H).path i ∨ chord B H i y x
    have h : ((family B H).path i).IsChain P :=
      (List.isChain_isInfix _).imp fun _ _ h => .inl h
    have h' : ((family B H).path k).IsChain P := by
      rw [hk]
      apply shortcut_chain (b := b) _ (.inr ⟨_, _, rfl, rfl, hc⟩)
      exact hi ▸ h
    have hm := (List.isChain_map (Subtype.val : K → V)).mp h'
    exact hm.imp fun _ _ e => .inr (.inr (e.imp reflect_edge (chord_iff B H).mp))
  · have he : [u.val, v.val] <:+: (family B H).path k := ⟨a, c, by simp [hk]⟩
    exact midpoint_mem (reflect_edge he)

/-- Precise visibility after erasure and relabelling. In particular,
nothing outside the buffered graph has been seen. -/
theorem seen_iff {i} {v : V} : v ∈ (family B H).seen i ↔
    v ∈ (family B H).path i ∨ v ∈ right B H i := by
  constructor
  · intro hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    exact ((Subdivision.seen_iff B H).mp hu).imp (fun h => List.mem_map_of_mem h)
      (fun h => ⟨_, h, rfl⟩)
  · rintro (h | ⟨x, hx, rfl⟩)
    · exact (family B H).visible i v h
    · exact Finset.mem_map.mpr ⟨x, (Subdivision.seen_iff B H).mpr (.inr hx), rfl⟩

end
end Belt

/-! ## Visibility and the two topological sides -/

theorem Banks.Cuts.visible_before [Fintype W] {B : Banks D} (H : B.Cuts)
    (hp : Proper D p) (hq : Proper D q) (hs : B.score p ≤ B.score q)
    (hd : List.Disjoint p q) {x} (hx : x ∈ B.seen p) : B.Right q x := by
  obtain ⟨hl, hr⟩ := H.disjoint hp hq hs hd
  rcases Banks.mem_seen.mp hx with hx | hx
  · exact hr _ hx
  · exact hx.transfer fun y hy hm => (H hp).separates y hy (hl y hm)

namespace Cells

variable [Finite W] {C : Cells D X} {A : Set W} {U : Bool → Set X} {b : Bool} {z : X}

theorem Crosscut.side_iff (h : C.Crosscut A U) :
    C.banks.OpenSide b A (C.label z) ↔ z ∈ U b :=
  ⟨fun ha => (h.cell_subset ha).2 rfl, h.reachable⟩

theorem Crosscut.visible_iff (h : C.Crosscut A U) :
    C.label z ∈ A ∨ C.banks.OpenSide true A (C.label z) ↔ z ∉ U false := by
  rw [h.side_iff]
  constructor
  · rintro (ha | hr) hl
    · exact (h.complement z).mpr (.inr hl) ha
    · exact Set.disjoint_left.mp h.disjoint hr hl
  · intro hl
    exact or_iff_not_imp_left.mpr fun ha => ((h.complement _).mp ha).resolve_right hl

end Cells

namespace Belt

open Subdivision

variable {R : Rectangle V} {K : Set V} [Fintype K] (B : Banks (board (restrict R K)))
  (H : B.Cuts) {i k : Fin (Fintype.card (Candidate (board (restrict R K))))}

/-- For a disjoint later choice, *all* earlier exposures are strictly
on the right. Thus the union along a disjoint prefix reduces to the
last visible set. -/
theorem visible_before (hik : i < k)
    (hd : List.Disjoint ((family B H).path i) ((family B H).path k))
    {x : V} (hx : x ∈ (family B H).seen i) : x ∈ right B H k := by
  have hdis : List.Disjoint ((Subdivision.family B H).path i)
      ((Subdivision.family B H).path k) :=
    fun {_} h h' => hd (List.mem_map_of_mem h) (List.mem_map_of_mem h')
  have hd' := disjoint_expand hdis
  rw [expand_path, expand_path] at hd'
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
  apply (right_iff B H).mpr
  unfold Right
  rw [expand_path]
  exact H.visible_before (B.proper_path H i) (B.proper_path H k)
    (B.order_mono hik.le) hd' (mem_vertices.mp hu)

theorem seen_ssubset (hik : i < k)
    (hd : List.Disjoint ((family B H).path i) ((family B H).path k)) :
    (family B H).seen i ⊂ (family B H).seen k := by
  refine ⟨fun _ hx => (seen_iff B H).mpr (.inr (visible_before B H hik hd hx)), ?_⟩
  intro he
  have ht := (family B H).onPath k
  exact off B H k _ (visible_before B H hik hd (he ((family B H).visible k _ ht))) ht

variable (C : Cells (board (restrict R K)) X)

/-- To instantiate the sweep it suffices to give two geometric open
sides for each proper crossing of the original finite belt. -/
theorem cuts_of_crosscuts (h : ∀ ⦃p⦄, Proper (restrict R K) p →
    ∃ U, C.Crosscut {x | x ∈ expand p} U) : C.banks.Cuts := by
  apply (cuts_iff C.banks).mpr
  intro p hp
  obtain ⟨_, hU⟩ := h hp
  exact hU.minimal

variable {C} (hc : C.banks.Cuts) {U : Bool → Set X} {z : X} {x y : K}

/-- A point in the cell of an original vertex determines its exact
geometric side. -/
theorem right_topological
    (h : C.Crosscut {w | w ∈ expand ((Subdivision.family C.banks hc).path i)} U)
    (hz : C.label z = Sum.inl x) :
    x.val ∈ right C.banks hc i ↔ z ∈ U true := by
  rw [right_iff, Right, ← hz]
  exact h.side_iff

theorem chord_topological
    (h : C.Crosscut {w | w ∈ expand ((Subdivision.family C.banks hc).path i)} U)
    (hz : C.label z = Sum.inr s(x,y)) :
    chord C.banks hc i x.val y.val ↔ z ∈ U true := by
  rw [chord_iff, Chord, ← hz]
  exact h.side_iff

/-- The vertex is exposed exactly when its cell lies off the open left
side of this crosscut. -/
theorem seen_topological
    (h : C.Crosscut {w | w ∈ expand ((Subdivision.family C.banks hc).path i)} U)
    (hz : C.label z = Sum.inl x) :
    x.val ∈ (family C.banks hc).seen i ↔ z ∉ U false := by
  rw [seen_iff, right_iff, Right, ← h.visible_iff, hz]
  change x.val ∈ (((Subdivision.family C.banks hc).path i).map Subtype.val) ∨ _ ↔
    Sum.inl x ∈ expand ((Subdivision.family C.banks hc).path i) ∨ _
  rw [List.mem_map_of_injective Subtype.val_injective, vertex_mem]

end Belt

/-! ## The buffered drawing used by the backward rerouting argument -/

namespace Belt

open Subdivision

abbrev rect (D : Reroute.Domain V) : Rectangle V := ⟨D.H, D.entry, D.outer⟩

abbrev refined (D : Reroute.Domain V) := board (restrict (rect D) D.belt)

variable {D : Reroute.Domain V} {l : List V}

theorem crossing_iff : Reroute.Crossing D l ↔
    Proper (rect D) l ∧ ∀ x ∈ l, x ∈ D.belt := by
  rw [proper_iff]
  constructor
  · intro h
    exact ⟨⟨h.simple, h.walk, h.start, h.finish, h.first, h.last⟩, h.inside⟩
  · rintro ⟨⟨hn, hw, ha, hb, hf, hl⟩, hi⟩
    exact ⟨hn, hw, hi, ha, hb, hf, hl⟩

variable [Fintype D.belt] (B : Banks (refined D)) (H : B.Cuts)

/-- All fields of the downstream drawing, including strict priority for
an edge-only shortcut. The buffered graph has no edge leaving its belt. -/
noncomputable def drawing
    (closed : ∀ ⦃u v⦄, D.H.Adj u v → v ∈ D.belt → u ∈ D.belt) :
    Reroute.Drawing D (family B H) where
  right := right B H
  proper i := crossing_iff.mpr ⟨proper B H i, inside B H i⟩
  tip := tip B H
  complete _ h := complete B H (crossing_iff.mp h).1 (crossing_iff.mp h).2
  buffered := buffered B H
  off := off B H
  barrier := barrier B H closed
  priority := priority B H
  chord := chord B H
  shortcut := shortcut B H

/-- A successful nonempty prefix exposes precisely the final closed
right side. This uses neither a colour law nor a stopping assumption. -/
theorem run_sites {m : ℕ} {ω : V → Bool}
    {f : History (Fintype.card (Candidate (refined D))) (m + 1)}
    (h : (family B H).Run ω f) :
    (family B H).sites f = (family B H).seen (f (Fin.last m)).1 := by
  ext x
  rw [Family.sites_mem]
  refine ⟨?_, fun hx => ⟨_, hx⟩⟩
  rintro ⟨i, hi⟩
  rcases (Fin.le_last i).eq_or_lt with rfl | hl
  · exact hi
  · exact (seen_ssubset B H (h.ordered hl)
      (List.disjoint_left.mpr fun {_} => h.disjoint i _ hl.ne _)).1 hi

theorem stable_of_last {m : ℕ} {ω σ : V → Bool}
    {f : History (Fintype.card (Candidate (refined D))) (m + 1)}
    (h : (family B H).Run ω f)
    (he : ∀ v ∈ (family B H).seen (f (Fin.last m)).1, ω v = σ v) :
    (family B H).Run σ f := by
  apply h.stable
  rw [run_sites B H h]
  exact he

omit [Fintype D.belt] in
/-- Topological input and output for the finite buffered graph. Each
original proper crossing must cut the rectangle into two open connected
sides with the prescribed banks. This supplies the entire sweep and
drawing, including the geometric interpretations of its three predicates.
The last assertion is the prefix visibility assertion of Step 5b. -/
theorem exists_geometric_sweep (D : Reroute.Domain V) (finite : D.belt.Finite)
    (closed : ∀ ⦃u v⦄, D.H.Adj u v → v ∈ D.belt → u ∈ D.belt)
    (C : Cells (refined D) X)
    (cut : ∀ p : List D.belt, Reroute.Crossing D (p.map Subtype.val) →
      ∃ U, C.Crosscut {w | w ∈ expand p} U) :
    ∃ (n : ℕ) (F : Family V n) (A : Reroute.Drawing D F),
      Function.Injective F.path ∧
      (∀ i v, v ∈ F.seen i ↔ v ∈ F.path i ∨ v ∈ A.right i) ∧
      (∀ i, ∃ (p : List D.belt) (U : Bool → Set X),
        F.path i = p.map Subtype.val ∧ C.Crosscut {w | w ∈ expand p} U ∧
        (∀ (x : D.belt) (z : X), C.label z = Sum.inl x →
          (x.val ∈ A.right i ↔ z ∈ U true) ∧ (x.val ∈ F.seen i ↔ z ∉ U false)) ∧
        (∀ (x y : D.belt) (z : X), C.label z = Sum.inr s(x,y) →
          (A.chord i x.val y.val ↔ z ∈ U true))) ∧
      ∀ {m : ℕ} {ω : V → Bool} {f : History n (m + 1)}, F.Run ω f →
        F.sites f = F.seen (f (Fin.last m)).1 := by
  let _ := finite.fintype
  have hc : C.banks.Cuts := by
    apply cuts_of_crosscuts C
    intro p hp
    refine cut p (crossing_iff.mpr ⟨proper_map.mpr hp, ?_⟩)
    intro v hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    exact w.property
  let A := drawing C.banks hc closed
  refine ⟨_, _, A, path_injective C.banks hc, fun _ _ => seen_iff C.banks hc, ?_,
    fun h => run_sites C.banks hc h⟩
  intro i
  obtain ⟨U, hU⟩ := cut ((Subdivision.family C.banks hc).path i) (A.proper i)
  exact ⟨_, U, rfl, hU,
    fun _ _ hz => ⟨right_topological hc hU hz, seen_topological hc hU hz⟩,
    fun _ _ _ hz => chord_topological hc hU hz⟩

end Belt

end PercolationRSW.ArmSweep.Envelope
