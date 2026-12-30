module

public import NonLocalLib.Kernel.MatchChains
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary components and winding counts of cell sets

Read a subset of a square mesh by decomposing its oriented boundary.
Account for inner components and signed winding when summing the
deviations of the enclosed cells.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {s g t : Finset Arc} {a b c : Vertex} {u v : ℕ → Vertex} {n m j : ℕ}

theorem Trail.append (hu : Trail s u) (hv : Trail t v) (hd : Disjoint s t)
    (he : u s.card = v 0) : Trail (s ∪ t) (paste u s.card v) := by
  constructor;intro f
  rw [card_union_of_disjoint hd,paste_sum he,hu.edges,hv.edges,sum_union hd]

theorem Trail.rotate (h : Trail s u) (hc : u s.card = u 0) (hi : j ≤ s.card) :
    ∃ v, Trail s v ∧ v 0 = u j ∧ v s.card = u j := by
  let w := fun i => u (j+i)
  let n := s.card - j
  have hn : j + n = s.card := Nat.add_sub_of_le hi
  have he : w n = u 0 := by unfold w;rw [hn,hc]
  refine ⟨paste w n u,⟨fun f => ?_⟩,(paste_initial he (Nat.zero_le _)).trans (by simp [w]),?_⟩
  · rw [← h.edges,← hn,split_sum f u,add_comm j n,paste_sum he,add_comm]
  rw [← hn,add_comm j n,paste_tail]

def incident (s : Finset Arc) (a : Vertex) : Prop :=
  ∃ e ∈ s, e.1 = a ∨ e.2 = a

theorem Trail.at_vertex (h : Trail s u) (ha : incident s a) :
    ∃ i ≤ s.card, u i = a := by
  obtain ⟨e,he,H⟩ := ha
  obtain ⟨i,hi,rfl⟩ := h.occurs he
  rcases H with ha|ha
  · exact ⟨i,hi.le,ha⟩
  · exact ⟨i+1,hi,ha⟩

theorem balanced.outgoing (hg : balanced g) (ha : incident g a) :
    ∃ e ∈ g, e.1 = a := by
  by_contra! hh
  let f := fun z : Vertex => if z = a then (1:ℝ) else 0
  obtain ⟨e,he,h1⟩ := ha
  have h2 := h1.resolve_left (hh e he)
  have hp : 0 < ∑ e ∈ g, (f e.2 - f e.1) := by
    apply sum_pos'
    · intro q hq
      simp [f,hh q hq]
      split <;> norm_num
    exact ⟨e,he,by simp [f,h2,hh e he]⟩
  exact hp.ne' (hg f)

theorem Trail.escape (h : Trail s u) (hg : balanced g) (hs : s ⊆ g)
    (hh : u s.card ≠ u 0) :
    ∃ e ∈ g \ s, e.1 = u s.card := by
  by_contra! hn
  let f := fun z : Vertex => if z = u s.card then (1:ℝ) else 0
  have hr : 0 ≤ ∑ e ∈ g \ s, (f e.2 - f e.1) := by
    apply sum_nonneg
    intro q hq
    simp [f,hn q hq]
    split <;> norm_num
  have hu := Finset.sum_sdiff hs (f:=fun e => f e.2 - f e.1)
  rw [hg f,h.difference] at hu
  have ha : f (u s.card) = 1 := by simp [f]
  have hb : f (u 0) = 0 := by simp [f,Ne.symm hh]
  linarith

theorem one_arc (e : Arc) :
    ∃ u, Trail {e} u ∧ u 0 = e.1 ∧ u 1 = e.2 := by
  refine ⟨fun i => if i = 0 then e.1 else e.2,⟨fun f => ?_⟩,rfl,rfl⟩
  simp [pathSum]

#print axioms Trail.append
#print axioms Trail.rotate
#print axioms Trail.at_vertex
#print axioms balanced.outgoing
#print axioms Trail.escape
#print axioms one_arc

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {s g t : Finset Arc} {a b c : Vertex} {u v : ℕ → Vertex} {n m j : ℕ}

theorem extremal (g : Finset Arc) (P : Finset Arc → Prop)
    (h : ∃ s ⊆ g, s.Nonempty ∧ P s) :
    ∃ s ⊆ g, s.Nonempty ∧ P s ∧
      ∀ t ⊆ g \ s, t.Nonempty → ¬ P (s ∪ t) := by
  let F := g.powerset.filter (fun s => s.Nonempty ∧ P s)
  have hF : F.Nonempty := by
    obtain ⟨s,hs,hn,hp⟩ := h
    exact ⟨s,mem_filter.mpr ⟨mem_powerset.mpr hs,hn,hp⟩⟩
  obtain ⟨s,hs,hh⟩ := Finset.exists_max_image F Finset.card hF
  obtain ⟨hg,hn,hp⟩ := mem_filter.mp hs
  have hsg := mem_powerset.mp hg
  refine ⟨s,hsg,hn,hp,fun t ht hnt hu => ?_⟩
  have ht' : t ⊆ g := ht.trans Finset.sdiff_subset
  have hst : Disjoint s t := Finset.disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (ht hj)).2 hi
  have hi := hh (s ∪ t) (mem_filter.mpr ⟨mem_powerset.mpr (union_subset hsg ht'),
    hn.mono subset_union_left,hu⟩)
  rw [card_union_of_disjoint hst] at hi
  have := card_pos.mpr hnt
  omega

theorem balanced.through (h : balanced g) (ha : incident g a) :
    ∃ s ⊆ g, s.Nonempty ∧ ∃ u, Trail s u ∧ u 0 = a ∧ u s.card = a := by
  obtain ⟨e,he,he'⟩ := h.outgoing ha
  obtain ⟨w,hw,hw',_⟩ := one_arc e
  let P := fun q => ∃ u, Trail q u ∧ u 0 = a
  have he₁ : ∃ q ⊆ g, q.Nonempty ∧ P q :=
    ⟨{e},singleton_subset_iff.mpr he,singleton_nonempty e,w,hw,hw'.trans he'⟩
  obtain ⟨s,hs,hn,⟨u,hu,hu'⟩,hx⟩ := extremal g P he₁
  refine ⟨s,hs,hn,u,hu,hu',?_⟩
  by_contra hh
  obtain ⟨e,he,he'⟩ := hu.escape h hs (hh ∘ (·.trans hu'))
  obtain ⟨v,hv,hv',_⟩ := one_arc e
  have hd : Disjoint s {e} := disjoint_singleton_right.mpr (mem_sdiff.mp he).2
  have h0 := he'.symm.trans hv'.symm
  exact hx {e} (singleton_subset_iff.mpr he) (singleton_nonempty e)
    ⟨_,hu.append hv hd h0,(paste_initial h0 (Nat.zero_le _)).trans hu'⟩

def separated (s t : Finset Arc) := ∀ a, incident s a → ¬ incident t a

theorem balanced.component (h : balanced g) (hn : g.Nonempty) :
    ∃ s ⊆ g, s.Nonempty ∧ (∃ u, Trail s u ∧ u s.card = u 0) ∧ separated s (g \ s) := by
  obtain ⟨e,he⟩ := hn
  obtain ⟨r,hr,hr',w,hw,h0,h1⟩ := h.through (a:=e.1) ⟨e,he,Or.inl rfl⟩
  let P := fun q : Finset Arc => ∃ u, Trail q u ∧ u q.card = u 0
  obtain ⟨s,hs,hs',⟨u,hu,hc⟩,hx⟩ := extremal g P
    ⟨r,hr,hr',w,hw,h1.trans h0.symm⟩
  refine ⟨s,hs,hs',⟨u,hu,hc⟩,fun x hy hz => ?_⟩
  obtain ⟨t,ht,ht',v,hv,hv₀,hv₁⟩ := (h.remove (hu.cycle hc) hs).through hz
  obtain ⟨i,hi,rfl⟩ := hu.at_vertex hy
  obtain ⟨p,hp,hp₀,hp₁⟩ := hu.rotate hc hi
  have hd : Disjoint s t := Finset.disjoint_left.mpr fun _ hq he => (mem_sdiff.mp (ht he)).2 hq
  have hj := hp₁.trans hv₀.symm
  refine hx t ht ht' ⟨_,hp.append hv hd hj,?_⟩
  rw [card_union_of_disjoint hd,paste_tail,paste_initial hj (Nat.zero_le _),hv₁,hp₀]

#print axioms extremal
#print axioms balanced.through
#print axioms balanced.component

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {s g t : Finset Arc} {a b c : Vertex} {u v : ℕ → Vertex} {n m j : ℕ}

def axial (a b : Vertex) := (a.2 = b.2 ∧ (a.1+1 = b.1 ∨ b.1+1 = a.1)) ∨
    (a.1 = b.1 ∧ (a.2+1 = b.2 ∨ b.2+1 = a.2))

def unitGrid (g : Finset Arc) := ∀ e ∈ g, axial e.1 e.2

def above (x i : ℤ) : ℝ := if i < x then 1 else 0

def crossX (a b z : Vertex) :=
  (above a.2 z.2 - above b.2 z.2) * above b.1 z.1

def indexAt (s : Finset Arc) (z : Vertex) := ∑ e ∈ s, scan e.1 e.2 z

theorem axial.near (h : axial a b) : close a b 1 := by
  have h1 : |b.1 - a.1| ≤ (1:ℤ) := by rw [abs_le]; unfold axial at h; omega
  have h2 : |b.2 - a.2| ≤ (1:ℤ) := by rw [abs_le]; unfold axial at h; omega
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩

theorem axial.scan_eq (h : axial a b) (z : Vertex) :
    scan a b z = (above b.1 z.1 - above a.1 z.1) * above a.2 z.2 := by
  rcases h with ⟨h,_⟩|⟨h,_⟩
  · have h1 : ht a b z.1 = a.2 := by simp [ht,h]
    have h2 : ht b a z.1 = a.2 := by simp [ht,h]
    simp only [Plane.scan,rightScan,h1,h2,below,above,Int.cast_lt]
    split_ifs <;> first | omega | norm_num
  have hn : ¬ (b.1 ≤ z.1 ∧ z.1 < b.1) := by omega
  simp [Plane.scan,rightScan,h,hn]

theorem balanced.columns (hg : balanced g) (hu : unitGrid g) (z : Vertex) :
    indexAt g z = ∑ e ∈ g, crossX e.1 e.2 z := by
  let f := fun a : Vertex => above a.1 z.1 * above a.2 z.2
  rw [indexAt,← sub_eq_zero,← sum_sub_distrib]
  refine (sum_congr rfl ?_).trans (hg f)
  intro e he
  rw [(hu e he).scan_eq]
  unfold f crossX;ring

theorem axial.south (h : axial a b) (i j : ℤ)
    (ha : a ≠ (i,j)) (hb : b ≠ (i,j)) :
    scan a b (i,j) = scan a b (i,j-1) := by
  rw [h.scan_eq,h.scan_eq]
  have ha' : a.1 ≠ i ∨ a.2 ≠ j := by by_contra! hh;exact ha (Prod.ext hh.1 hh.2)
  have hb' : b.1 ≠ i ∨ b.2 ≠ j := by by_contra! hh;exact hb (Prod.ext hh.1 hh.2)
  simp only [above]
  unfold axial at h
  split_ifs <;> first | omega | norm_num

theorem axial.west (h : axial a b) (i j : ℤ)
    (ha : a ≠ (i,j)) (hb : b ≠ (i,j)) :
    crossX a b (i,j) = crossX a b (i-1,j) := by
  have ha' : a.1 ≠ i ∨ a.2 ≠ j := by by_contra! hh;exact ha (Prod.ext hh.1 hh.2)
  have hb' : b.1 ≠ i ∨ b.2 ≠ j := by by_contra! hh;exact hb (Prod.ext hh.1 hh.2)
  simp only [crossX,above]
  unfold axial at h
  split_ifs <;> first | omega | norm_num

#print axioms axial.near
#print axioms axial.scan_eq
#print axioms balanced.columns
#print axioms axial.south
#print axioms axial.west

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {s g t : Finset Arc} {a b c : Vertex} {u v : ℕ → Vertex} {n m j : ℕ}

theorem unitGrid.restrict (h : unitGrid g) (hs : s ⊆ g) : unitGrid s :=
  fun e he => h e (hs he)

theorem unitGrid.south (h : unitGrid g) (i j : ℤ) (ha : ¬ incident g (i,j)) :
    indexAt g (i,j) = indexAt g (i,j-1) := by
  refine sum_congr rfl fun e he => (h e he).south i j ?_ ?_
  · exact fun hh => ha ⟨e,he,.inl hh⟩
  · exact fun hh => ha ⟨e,he,.inr hh⟩

theorem unitGrid.west (h : unitGrid g) (hg : balanced g) (i j : ℤ)
    (ha : ¬ incident g (i,j)) : indexAt g (i,j) = indexAt g (i-1,j) := by
  rw [hg.columns h,hg.columns h]
  refine sum_congr rfl fun e he => (h e he).west i j ?_ ?_
  · exact fun hh => ha ⟨e,he,.inl hh⟩
  · exact fun hh => ha ⟨e,he,.inr hh⟩

theorem unitGrid.across (h : unitGrid g) (hg : balanced g)
    (hu : axial a b) (ha : ¬ incident g a) (hb : ¬ incident g b) :
    indexAt g a = indexAt g b := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  rcases hu with ⟨h1,h2|h2⟩|⟨h1,h2|h2⟩
  · have he : i = k-1 := by simp at h2; omega
    rw [show j = l from h1,he]
    exact (h.west hg k l hb).symm
  · have he : k = i-1 := by simp at h2; omega
    rw [show l = j from h1.symm,he]
    exact h.west hg i j ha
  · have he : j = l-1 := by simp at h2; omega
    rw [show i = k from h1,he]
    exact (h.south k l hb).symm
  · have he : l = j-1 := by simp at h2; omega
    rw [show k = i from h1.symm,he]
    exact h.south i j ha

theorem Trail.off_component (h : Trail s u) (hs : unitGrid s)
    (hg : balanced g) (hu : unitGrid g) (hd : separated s g)
    (ha : incident s a) : indexAt g a = indexAt g (u 0) := by
  obtain ⟨i,hi,rfl⟩ := h.at_vertex ha
  clear ha
  induction i with
  | zero => rfl
  | succ i ih =>
    have he := h.used i hi
    exact (hu.across hg (hs _ he) (hd _ ⟨_,he,.inl rfl⟩)
      (hd _ ⟨_,he,.inr rfl⟩)).symm.trans (ih (Nat.le_of_succ_le hi))

theorem unitGrid.upper_zero (h : unitGrid g) (i j : ℤ)
    (he : ∀ e ∈ g, e.1.2 ≤ j) : indexAt g (i,j) = 0 := by
  apply sum_eq_zero
  intro e he'
  rw [(h _ he').scan_eq]
  simp [above,not_lt.mpr (he e he')]

#print axioms unitGrid.restrict
#print axioms unitGrid.south
#print axioms unitGrid.west
#print axioms unitGrid.across
#print axioms Trail.off_component
#print axioms unitGrid.upper_zero

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {s g t : Finset Arc} {a b c : Vertex} {u v : ℕ → Vertex} {n m j : ℕ}

def binaryIndex (g : Finset Arc) :=
  ∀ z, 0 ≤ indexAt g z ∧ indexAt g z ≤ 1

theorem index_remove (hs : s ⊆ g) (z : Vertex) :
    indexAt (g \ s) z + indexAt s z = indexAt g z := Finset.sum_sdiff hs

theorem Trail.binary (h : Trail s u) (hn : s.Nonempty) (hc : u s.card = u 0)
    (hs : s ⊆ g) (hh : balanced g) (hu : unitGrid g)
    (hd : separated s (g \ s)) (hb : binaryIndex g) (z : Vertex) :
    |indexAt s z| ≤ 1 := by
  have hs' := hu.restrict hs
  have hr := hh.remove (h.cycle hc) hs
  have ht := hu.restrict (Finset.sdiff_subset : g \ s ⊆ g)
  have ha {a : Vertex} (hx : incident s a) := h.off_component hs' hr ht hd hx
  obtain ⟨e,he,he'⟩ := Finset.exists_max_image s (fun e => e.1.2) hn
  have h0 : indexAt s e.1 = 0 := hs'.upper_zero _ _ he'
  have h1 := ha (a:=e.1) ⟨e,he,Or.inl rfl⟩
  have h2 := index_remove hs e.1
  have hi := hb e.1
  have hk : 0 ≤ indexAt (g \ s) (u 0) ∧ indexAt (g \ s) (u 0) ≤ 1 :=
    ⟨by linarith [hi.1],by linarith [hi.2]⟩
  obtain ⟨i,j⟩ := z
  suffices ∀ N : ℕ, ∀ j : ℤ, e.1.2 ≤ j+N → |indexAt s (i,j)| ≤ 1 from
    this (e.1.2-j).toNat j (by omega)
  intro N
  induction N with
  | zero =>
    intro j hj
    rw [hs'.upper_zero i j (fun q hq => (he' q hq).trans (by simpa using hj))]
    norm_num
  | succ N ih =>
    intro j hj
    by_cases hx : incident s (i,j+1)
    · have hi' := ht.south i (j+1) (hd _ hx)
      rw [ha hx,add_sub_cancel_right] at hi'
      have hh' := index_remove hs (i,j)
      rw [← hi'] at hh'
      have h3 := hb (i,j)
      rw [abs_le];constructor <;> linarith [hk.1,hk.2,h3.1,h3.2]
    have heq := hs'.south i (j+1) hx
    rw [add_sub_cancel_right] at heq
    rw [← heq]
    exact ih (j+1) (by omega)

theorem Trail.loop (h : Trail s u) (hn : s.Nonempty) (hc : u s.card = u 0)
    (hg : unitGrid s) (he : ∀ e ∈ s, e.1 ∈ starts m) :
    ∃ v, Loop m s.card 1 v ∧ wind v s.card = indexAt s := by
  let v := fun i => if i < s.card then u i else u 0
  have hv (i) (hi : i ≤ s.card) : v i = u i := by
    rcases eq_or_lt_of_le hi with h'|h'
    · subst i; simp [v,hc]
    simp [v,h']
  refine ⟨v,⟨?_,?_,?_⟩,?_⟩
  · intro i
    have hi : v i ∈ starts m := by
      unfold v;split
      next h' => exact he _ (h.used _ h')
      exact he _ (h.used 0 (card_pos.mpr hn))
    simpa [starts,and_assoc] using hi
  · intro i hi
    rw [hv 0 (Nat.zero_le _)]
    simp [v,not_lt.mpr hi]
  · intro i
    rcases lt_or_ge i s.card with hi|hi
    · rw [hv i hi.le,hv (i+1) hi]; exact (hg _ (h.used i hi)).near
    simp [v,close,not_lt.mpr hi,show ¬ i+1 < s.card by omega]
  funext z
  rw [indexAt,← h.edges]
  refine sum_congr rfl fun i hi => ?_
  rw [hv i (mem_range.mp hi).le,hv (i+1) (mem_range.mp hi)]

#print axioms index_remove
#print axioms Trail.binary
#print axioms Trail.loop

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {s g t : Finset Arc} {a b c : Vertex} {u v : ℕ → Vertex} {n m j : ℕ}

theorem incident.mono (h : incident s a) (hs : s ⊆ g) : incident g a := by
  obtain ⟨e,he,he'⟩ := h
  exact ⟨e,hs he,he'⟩

theorem separated.parts (h : separated s (g \ s)) (ht : t ⊆ s)
    (hd : separated t (s \ t)) :
    separated t (g \ t) ∧ separated (s \ t) (g \ (s \ t)) := by
  constructor
  · rintro a ha ⟨e,he,he'⟩
    obtain ⟨hg,hn⟩ := mem_sdiff.mp he
    by_cases hh : e ∈ s
    · exact hd a ha ⟨e,mem_sdiff.mpr ⟨hh,hn⟩,he'⟩
    exact h a (ha.mono ht) ⟨e,mem_sdiff.mpr ⟨hg,hh⟩,he'⟩
  rintro a ha ⟨e,he,he'⟩
  obtain ⟨hg,hn⟩ := mem_sdiff.mp he
  by_cases hh : e ∈ s
  · have he₁ : e ∈ t := Classical.byContradiction fun H => hn (mem_sdiff.mpr ⟨hh,H⟩)
    exact hd a ⟨e,he₁,he'⟩ ha
  exact h a (ha.mono Finset.sdiff_subset) ⟨e,mem_sdiff.mpr ⟨hg,hh⟩,he'⟩

variable {ξ : ℝ} {δ : Vertex → ℝ}

theorem allLoops.connected_parts (h : allLoops m ξ δ) (hg : balanced g) (hu : unitGrid g)
    (he : ∀ e ∈ g, e.1 ∈ starts m) (hn : g.card ≤ 4*m^2) (hb : binaryIndex g)
    (hs : s ⊆ g) (hd : separated s (g \ s)) (ha : balanced s) :
    |score m δ (indexAt s)| ≤ ξ * s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hz|hz
    · subst s; simp [score,indexAt]
    obtain ⟨t,ht,htn,⟨u,hp,hc⟩,hsep⟩ := ha.component hz
    obtain ⟨h1,h2⟩ := hd.parts ht hsep
    have ht' := ht.trans hs
    obtain ⟨v,hv,hew⟩ := hp.loop htn hc (hu.restrict ht') (fun e hh => he e (ht' hh))
    have ht₁ := h _ ((Finset.card_le_card ht').trans hn) v hv
      (by rw [hew]; exact hp.binary htn hc ht' hg hu h1 hb)
    rw [hew] at ht₁
    have hst : s \ t ⊂ s := by
      obtain ⟨e,he⟩ := htn
      exact ⟨Finset.sdiff_subset,fun q => (mem_sdiff.mp (q (ht he))).2 he⟩
    have hr := ih _ hst (Finset.sdiff_subset.trans hs) h2 (ha.remove (hp.cycle hc) ht)
    have ha' : score m δ (indexAt s) = score m δ (indexAt (s \ t)) + score m δ (indexAt t) := by
      unfold score
      rw [← sum_add_distrib]
      exact sum_congr rfl fun z _ => by rw [← add_mul,index_remove ht]
    rw [ha']
    refine (abs_add_le _ _).trans ((add_le_add hr ht₁).trans_eq ?_)
    have hc' : (s \ t).card + t.card = s.card := by
      rw [card_sdiff_of_subset ht,Nat.sub_add_cancel (Finset.card_le_card ht)]
    rw [← mul_add,← Nat.cast_add,hc']

theorem allLoops.aggregate (h : allLoops m ξ δ) (hg : balanced g) (hu : unitGrid g)
    (he : ∀ e ∈ g, e.1 ∈ starts m) (hn : g.card ≤ 4*m^2) (hb : binaryIndex g) :
    |score m δ (indexAt g)| ≤ ξ * g.card := by
  apply h.connected_parts hg hu he hn hb (Finset.Subset.refl _) _ hg
  rintro a _ ⟨e,he,_⟩
  simp at he

#print axioms incident.mono
#print axioms separated.parts
#print axioms allLoops.connected_parts
#print axioms allLoops.aggregate

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {s g t : Finset Arc} {a b c : Vertex} {u v : ℕ → Vertex} {n m j : ℕ}
variable {S T : Finset Vertex} {e : Arc} {z : Vertex} {d : Fin 4}

def side (z : Vertex) : Fin 4 → Arc
  | 0 => ((z.1,z.2+1),(z.1+1,z.2+1))
  | 1 => ((z.1+1,z.2),z)
  | 2 => (z,(z.1,z.2+1))
  | 3 => ((z.1+1,z.2+1),(z.1+1,z.2))

def across (z : Vertex) : Fin 4 → Vertex
  | 0 => (z.1,z.2+1)
  | 1 => (z.1,z.2-1)
  | 2 => (z.1-1,z.2)
  | 3 => (z.1+1,z.2)

def opposite : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

def origin (e : Arc) : Vertex :=
  if e.1.1 < e.2.1 then (e.1.1,e.1.2-1)
  else if e.2.1 < e.1.1 then e.2
  else if e.1.2 < e.2.2 then e.1 else (e.1.1-1,e.2.2)

def direction (e : Arc) : Fin 4 :=
  if e.1.1 < e.2.1 then 0 else if e.2.1 < e.1.1 then 1 else if e.1.2 < e.2.2 then 2 else 3

theorem origin_side (z : Vertex) (d : Fin 4) : origin (side z d) = z := by
  fin_cases d <;> simp [origin,side]

theorem direction_side (z : Vertex) (d : Fin 4) : direction (side z d) = d := by
  fin_cases d <;> simp [direction,side]

theorem revoked (z : Vertex) (d : Fin 4) : (side z d).swap = side (across z d) (opposite d) := by
  fin_cases d <;> simp [side,across,opposite]

theorem side_axial (z : Vertex) (d : Fin 4) : axial (side z d).1 (side z d).2 := by
  fin_cases d <;> simp [side,axial]

theorem across_axial (z : Vertex) (d : Fin 4) : axial z (across z d) := by
  fin_cases d <;> simp [across,axial]

theorem side_inj : Function.Injective (fun p : Vertex × Fin 4 => side p.1 p.2) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  change side x i = side y j at he
  exact Prod.ext (by simpa only [origin_side] using congrArg origin he)
    (by simpa only [direction_side] using congrArg direction he)

theorem side_start (hz : z ∈ board m) (d : Fin 4) : (side z d).1 ∈ starts m := by
  simp only [board,columns,Finset.mem_product,Finset.mem_Ico] at hz
  fin_cases d <;> simp [starts,side] <;> omega

#print axioms origin_side
#print axioms direction_side
#print axioms revoked
#print axioms side_axial
#print axioms across_axial
#print axioms side_inj
#print axioms side_start

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {s g t : Finset Arc} {a b c : Vertex} {u v : ℕ → Vertex} {n m j : ℕ}
variable {S T : Finset Vertex} {e : Arc} {z : Vertex} {d : Fin 4}

def faces (S : Finset Vertex) : Finset Arc :=
  (S ×ˢ (Finset.univ : Finset (Fin 4))).image fun p => side p.1 p.2

def border (S : Finset Vertex) := (faces S).filter fun e => e.swap ∉ faces S

theorem faces_card (S : Finset Vertex) : (faces S).card = S.card * 4 := by
  rw [faces,card_image_of_injective _ side_inj,card_product,card_univ,Fintype.card_fin]

theorem in_faces : e ∈ faces S ↔ ∃ z ∈ S, ∃ d, side z d = e := by
  simp [faces]

theorem side_in_faces : side z d ∈ faces S ↔ z ∈ S := by
  refine ⟨fun h => ?_,fun h => in_faces.mpr ⟨z,h,d,rfl⟩⟩
  obtain ⟨y,hy,j,hj⟩ := in_faces.mp h
  have hh : y = z := by simpa only [origin_side] using congrArg origin hj
  exact hh ▸ hy

theorem side_in_border : side z d ∈ border S ↔ z ∈ S ∧ across z d ∉ S := by
  rw [border,mem_filter,revoked,side_in_faces,side_in_faces]

theorem border_face (h : e ∈ border S) :
    ∃ z ∈ S, ∃ d : Fin 4, side z d = e ∧ across z d ∉ S := by
  obtain ⟨z,hz,d,rfl⟩ := in_faces.mp (mem_filter.mp h).1
  exact ⟨z,hz,d,rfl,(side_in_border.mp h).2⟩

theorem on_board (h : S ⊆ board m) :
    unitGrid (border S) ∧ (∀ e ∈ border S, e.1 ∈ starts m) ∧
      (border S).card ≤ 4*m^2 := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨z,_,d,rfl,_⟩ := border_face he
    exact side_axial z d
  · intro e he
    obtain ⟨_,hz,d,rfl,_⟩ := border_face he
    exact side_start (h hz) d
  have hh : (board m).card = m^2 := by simp [board,columns,sq]
  refine (Finset.card_le_card (filter_subset _ _)).trans ?_
  rw [faces_card]
  have hs := Finset.card_le_card h
  omega

theorem flow_sum (S : Finset Vertex) (f : Arc → ℝ) (hf : ∀ e, f e.swap = - f e) :
    ∑ e ∈ border S, f e = ∑ z ∈ S, ∑ d, f (side z d) := by
  let t := (faces S).filter fun e => e.swap ∈ faces S
  have he : t.image Prod.swap = t := by
    ext e
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp hy).2,(mem_filter.mp hy).1⟩
    exact fun h => mem_image.mpr ⟨e.swap,mem_filter.mpr
      ⟨(mem_filter.mp h).2,(mem_filter.mp h).1⟩,rfl⟩
  have ht : ∑ e ∈ t, f e = 0 := by
    have hz := Finset.sum_image (f:=f) (s:=t) Prod.swap_injective.injOn
    rw [he] at hz
    simp_rw [hf,sum_neg_distrib] at hz
    linarith
  have heq := Finset.sum_filter_add_sum_filter_not (faces S)
    (fun e => e.swap ∈ faces S) f
  rw [ht,zero_add] at heq
  refine heq.trans ?_
  rw [faces,sum_image side_inj.injOn,sum_product]

#print axioms faces_card
#print axioms in_faces
#print axioms side_in_faces
#print axioms side_in_border
#print axioms border_face
#print axioms on_board
#print axioms flow_sum

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {s g t : Finset Arc} {a b c : Vertex} {u v : ℕ → Vertex} {n m j : ℕ}
variable {S T : Finset Vertex} {e : Arc} {z : Vertex} {d : Fin 4}

theorem square_scan (a z : Vertex) :
    (∑ d, scan (side a d).1 (side a d).2 z) = if a = z then 1 else 0 := by
  simp_rw [(side_axial a _).scan_eq]
  rw [Fin.sum_univ_four]
  have h (i j : ℤ) : above (i+1) j - above i j = if i = j then 1 else 0 := by
    unfold above
    split_ifs <;> first | omega | norm_num
  simp only [side,sub_self,zero_mul,add_zero]
  calc
    _ = (above (a.1+1) z.1 - above a.1 z.1) *
        (above (a.2+1) z.2 - above a.2 z.2) := by ring
    _ = _ := by
      rw [h,h]
      by_cases he : a = z
      · subst a; simp
      rw [ite_eq_right he]
      rcases not_and_or.mp (mt Prod.ext_iff.mpr he) with h1|h2
      · simp [h1]
      simp [h2]

theorem border_balanced (S : Finset Vertex) : balanced (border S) := by
  intro f
  rw [flow_sum S (fun e => f e.2 - f e.1) (by intro e;simp)]
  refine sum_eq_zero fun z _ => ?_
  rw [Fin.sum_univ_four]
  simp only [side];ring

theorem border_scan (S : Finset Vertex) (z : Vertex) :
    indexAt (border S) z = if z ∈ S then 1 else 0 := by
  rw [indexAt,flow_sum S (fun e => scan e.1 e.2 z) (fun e => reverse_scan e.1 e.2 z)]
  simp [square_scan]

theorem border_binary (S : Finset Vertex) : binaryIndex (border S) := by
  intro z;rw [border_scan];split <;> norm_num

def discrepancy (m : ℕ) (ε : ℝ) (δ : Vertex → ℝ) :=
  ∀ S ⊆ board m, |∑ z ∈ S, δ z| ≤ ε * (border S).card

theorem allLoops.regions {ε : ℝ} {δ : Vertex → ℝ} (h : allLoops m ε δ) :
    discrepancy m ε δ := by
  intro S hs
  obtain ⟨hu,he,hn⟩ := on_board hs
  have ht := h.aggregate (border_balanced S) hu he hn (border_binary S)
  have hq : score m δ (indexAt (border S)) = ∑ z ∈ S, δ z := by
    unfold score
    simp_rw [border_scan,ite_mul,one_mul,zero_mul]
    rw [← sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hs]
  rwa [hq] at ht

#print axioms square_scan
#print axioms border_balanced
#print axioms border_scan
#print axioms border_binary
#print axioms allLoops.regions

end NonLocalLib.Kernel.MassAssignment.Plane
