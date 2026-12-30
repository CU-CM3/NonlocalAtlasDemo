module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Borel allocation with real quotas

On an atomless standard Borel probability space, an assignment with
prescribed real masses exists exactly when every union has sufficient
measure. No discreteness of the quotas is assumed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
variable {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {S : Set E} {f : E → ℝ} {a b t : ℝ}

/-- A measurable sweep of an atomless standard Borel space, starting
with the empty set and ending with the entire space. -/
structure Sweep (μ : Measure E) where
  pass : ℝ → Set E
  start : ℝ
  stop : ℝ
  order : start ≤ stop
  initial : pass start = ∅
  terminal : pass stop = univ
  measurable : ∀ s, MeasurableSet (pass s)
  stable : ∀ t, ∀ᵐ x ∂μ, ∀ᶠ u in 𝓝 t, x ∈ pass u ↔ x ∈ pass t

theorem has_sweep [StandardBorelSpace E] [NullSingletonClass μ] : Nonempty (Sweep μ) := by
  obtain ⟨g,hg⟩ := exists_measurableEmbedding_real E
  let p := fun x => Real.arctan (g x)
  have hm : Measurable p := Real.continuous_arctan.measurable.comp hg.measurable
  have hi : Function.Injective p := Real.arctan_strictMono.injective.comp hg.injective
  refine ⟨⟨fun t => p ⁻¹' Iic t,-(Real.pi/2),Real.pi/2,by linarith [Real.pi_pos],
    ?_,?_,fun _ => hm measurableSet_Iic,?_⟩⟩
  · ext x
    simp [p,not_le.mpr (Real.neg_pi_div_two_lt_arctan (g x))]
  · ext x
    simp [p,(Real.arctan_lt_pi_div_two (g x)).le]
  intro t
  have hn : ∀ᵐ x ∂μ, p x ≠ t := by
    have h : Set.Subsingleton {x | p x = t} :=
      fun _ hx _ hy => hi (Eq.trans hx (Eq.symm hy))
    simpa [ae_iff] using h.countable.measure_zero μ
  filter_upwards [hn] with x hx
  change ∀ᶠ u in 𝓝 t, p x ≤ u ↔ p x ≤ t
  rcases hx.lt_or_gt with h|h
  · exact (lt_mem_nhds h).mono fun _ hu => iff_of_true hu.le h.le
  exact (gt_mem_nhds h).mono fun _ hu => iff_of_false hu.not_ge h.not_ge

/-- A varying region is allowed to change at a null set at each parameter. -/
theorem moving_mass [IsFiniteMeasure μ] {M : ℝ → Set E}
    (hm : ∀ t, MeasurableSet (M t))
    (he : ∀ t, ∀ᵐ x ∂μ, ∀ᶠ u in 𝓝 t, x ∈ M u ↔ x ∈ M t) :
    Continuous (fun t => μ.real (M t)) := by
  let g : ℝ → E → ℝ := fun t => (M t).indicator 1
  have hw : (fun t => μ.real (M t)) = (fun t => ∫ x, g t x ∂μ) :=
    funext fun t => (integral_indicator_one (hm t)).symm
  rw [hw,continuous_iff_continuousAt]
  intro t
  apply continuousAt_of_dominated (bound := fun _ => (1:ℝ))
  · exact Eventually.of_forall fun u => (measurable_one.indicator (hm u)).aestronglyMeasurable
  · refine Eventually.of_forall fun u => Eventually.of_forall fun x => ?_
    by_cases h : x ∈ M u <;> simp [g,h]
  · exact integrable_const _
  filter_upwards [he t] with x hx
  apply continuousAt_const.congr
  filter_upwards [hx] with u hu
  change g t x = g u x
  simp only [g,indicator,hu]

#print axioms has_sweep
#print axioms moving_mass

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
variable {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {S : Set E} {f : E → ℝ} {a b t : ℝ}

theorem Sweep.piece (h : Sweep μ) [IsFiniteMeasure μ]
    (hm : MeasurableSet S) (ha : 0 ≤ a) (hb : a ≤ μ.real S) :
    ∃ B ⊆ S, MeasurableSet B ∧ μ.real B = a := by
  let g := fun t => S ∩ h.pass t
  have hg : ∀ t, MeasurableSet (g t) := fun _ => hm.inter (h.measurable _)
  have hc : Continuous fun t => μ.real (g t) := by
    apply moving_mass hg
    intro t
    filter_upwards [h.stable t] with x hx
    filter_upwards [hx] with u hu
    simp only [g,mem_inter_iff,hu]
  obtain ⟨r,_,hr⟩ := intermediate_value_Icc h.order hc.continuousOn
    (show a ∈ Icc _ _ from ⟨by simpa [g,h.initial] using ha,by simpa [g,h.terminal] using hb⟩)
  exact ⟨g r,inter_subset_left,hg _,hr⟩

theorem first_barrier {ι : Type*} (L : Finset ι) {v : ι → ℝ → ℝ}
    (hc : ∀ i ∈ L, Continuous (v i)) (hab : a ≤ b)
    (hl : ∀ i ∈ L, 0 ≤ v i a) (hr : ¬ ∀ i ∈ L, 0 ≤ v i b) :
    ∃ t, (∀ i ∈ L, 0 ≤ v i t) ∧ ∃ i ∈ L, v i t = 0 := by
  have hn : L.Nonempty := by
    by_contra! h
    exact hr (by simp [h])
  let g := fun x => L.inf' hn (fun i => v i x)
  have hg : Continuous g := Continuous.finset_inf'_apply hn hc
  have h1 : 0 ≤ g a := (Finset.le_inf'_iff hn _).mpr hl
  have h2 : g b ≤ 0 := by
    by_contra! h
    exact hr ((Finset.le_inf'_iff hn _).mp h.le)
  obtain ⟨u,_,hu⟩ := intermediate_value_Icc' hab hg.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨h2,h1⟩)
  obtain ⟨i,hi,hx⟩ := Finset.exists_mem_eq_inf' hn (fun i => v i u)
  exact ⟨u,(Finset.le_inf'_iff hn _).mp hu.ge,i,hi,hx.symm.trans hu⟩

#print axioms Sweep.piece
#print axioms first_barrier

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
variable {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    {s t : Finset ι} {A B : ι → Set E} {w : ι → ℝ} {i j : ι}

/-- Points that can serve at least one of the given labels. -/
def pool (A : ι → Set E) (s : Finset ι) := ⋃ i ∈ s, A i

def Fits (μ : Measure E) (A : ι → Set E) (w : ι → ℝ) (s : Finset ι) : Prop :=
  ∀ t ⊆ s, ∑ i ∈ t, w i ≤ μ.real (pool A t)

def Saturated (μ : Measure E) (A : ι → Set E) (w : ι → ℝ) (s : Finset ι) : Prop :=
  ∃ t, t ⊂ s ∧ t.Nonempty ∧ μ.real (pool A t) = ∑ i ∈ t, w i

/-- Pieces are disjoint as sets. There may be unused mass. -/
structure Pieces (μ : Measure E) (A B : ι → Set E) (w : ι → ℝ) (s : Finset ι) : Prop where
  inside : ∀ i ∈ s, B i ⊆ A i
  measurable : ∀ i ∈ s, MeasurableSet (B i)
  mass : ∀ i ∈ s, μ.real (B i) = w i
  apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j)

omit [MeasurableSpace E] in
theorem mem_pool {x : E} : x ∈ pool A s ↔ ∃ i ∈ s, x ∈ A i := by simp [pool]

omit [MeasurableSpace E] in
theorem piece_in (hi : i ∈ s) : A i ⊆ pool A s :=
  fun _ h => mem_pool.mpr ⟨i,hi,h⟩

omit [MeasurableSpace E] in
theorem pool_union (A : ι → Set E) (s t : Finset ι) :
    pool A (s ∪ t) = pool A s ∪ pool A t := by
  ext x
  simp only [mem_pool,Finset.mem_union,mem_union]
  grind

omit [MeasurableSpace E] in
theorem pool_singleton (A : ι → Set E) (i : ι) : pool A {i} = A i := by simp [pool]

theorem pool_measurable (hm : ∀ i ∈ s, MeasurableSet (A i)) :
    MeasurableSet (pool A s) :=
  MeasurableSet.biUnion s.countable_toSet hm

#print axioms mem_pool
#print axioms piece_in
#print axioms pool_union
#print axioms pool_singleton
#print axioms pool_measurable

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
variable {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    {s t : Finset ι} {A B : ι → Set E} {w : ι → ℝ} {i j : ι}

def trim (A : ι → Set E) (i j : ι) (S : Set E) :=
  fun k => if k = i then A k \ (A j ∩ S) else A k

omit [MeasurableSpace E] in
theorem trim_subset (A : ι → Set E) (i j k : ι) (S : Set E) : trim A i j S k ⊆ A k := by
  unfold trim
  split
  · exact sdiff_subset
  exact Subset.rfl

theorem trim_measurable (hm : ∀ i ∈ s, MeasurableSet (A i)) (hj : j ∈ s)
    (i : ι) {S : Set E} (h : MeasurableSet S) :
    ∀ k ∈ s, MeasurableSet (trim A i j S k) := by
  intro k hk
  unfold trim
  split
  · exact (hm k hk).diff ((hm j hj).inter h)
  exact hm k hk

omit [MeasurableSpace E] in
theorem trim_other (i j : ι) (hji' : j ≠ i) (S : Set E) (h : ¬ (i ∈ t ∧ j ∉ t)) :
    pool (trim A i j S) t = pool A t := by
  ext x
  simp only [mem_pool,trim]
  constructor
  · rintro ⟨k,hk,hx⟩
    exact ⟨k,hk,trim_subset A i j k S hx⟩
  rintro ⟨k,hk,hx⟩
  by_cases he : k = i
  · subst k
    by_cases hj : x ∈ A j ∩ S
    · have hji : j ∈ t := by by_contra h'; exact h ⟨hk,h'⟩
      exact ⟨j,hji,by simpa [hji'] using hj.1⟩
    exact ⟨i,hk,by simpa using And.intro hx hj⟩
  exact ⟨k,hk,by simpa [he] using hx⟩

theorem continuous_trim [IsFiniteMeasure μ] (h : Sweep μ)
    (hm : ∀ k ∈ s, MeasurableSet (A k)) (ht : t ⊆ s) (i : ι) (hj : j ∈ s) :
    Continuous (fun r => μ.real (pool (trim A i j (h.pass r)) t)) := by
  apply moving_mass
  · intro r
    exact pool_measurable fun k hk => trim_measurable hm hj i (h.measurable r) k (ht hk)
  intro r
  filter_upwards [h.stable r] with x hx
  filter_upwards [hx] with u hu
  have ha : ∀ k, x ∈ trim A i j (h.pass u) k ↔ x ∈ trim A i j (h.pass r) k := by
    intro k
    unfold trim
    split <;> simp [hu]
  simp only [mem_pool,ha]

#print axioms trim_subset
#print axioms trim_measurable
#print axioms trim_other
#print axioms continuous_trim

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
variable {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    {s t : Finset ι} {A B : ι → Set E} {w : ι → ℝ} {i j : ι}

def outsidePool (A : ι → Set E) (t : Finset ι) := fun i => A i \ pool A t

omit [MeasurableSpace E] in
theorem outside_union (A : ι → Set E) (s t : Finset ι) :
    pool (outsidePool A t) s ∪ pool A t = pool A (s ∪ t) := by
  rw [pool_union]
  ext x
  simp only [outsidePool,mem_union,mem_pool,Set.mem_sdiff]
  grind

omit [MeasurableSpace E] in
theorem outside_disjoint (A : ι → Set E) (s t : Finset ι) :
    Disjoint (pool (outsidePool A t) s) (pool A t) := by
  refine Set.disjoint_left.mpr ?_
  intro x h hx
  obtain ⟨i,_,hi⟩ := mem_pool.mp h
  exact hi.2 hx

theorem Fits.outside [IsFiniteMeasure μ] (hh : Fits μ A w s) (ht : t ⊆ s)
    (hm : MeasurableSet (pool A t)) (hs : μ.real (pool A t) = ∑ i ∈ t, w i) :
    Fits μ (outsidePool A t) w (s \ t) := by
  intro u hu
  have hd : Disjoint u t :=
    Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp (hu hi)).2 hj
  have h := hh (u ∪ t) (Finset.union_subset (hu.trans Finset.sdiff_subset) ht)
  rw [Finset.sum_union hd,← outside_union,measureReal_union (outside_disjoint A u t) hm,hs] at h
  exact le_of_add_le_add_right h

theorem Pieces.join {C : ι → Set E} (hp : Pieces μ A B w t)
    (hq : Pieces μ (outsidePool A t) C w (s \ t)) :
    ∃ D, Pieces μ A D w s := by
  let D := fun i => if i ∈ t then B i else C i
  have hmc : ∀ i ∈ s, i ∉ t → i ∈ s \ t := fun _ hi hn => Finset.mem_sdiff.mpr ⟨hi,hn⟩
  have hd : ∀ i ∈ t, ∀ j ∈ s \ t, Disjoint (B i) (C j) := by
    intro i hi j hj
    exact Set.disjoint_left.mpr fun _ hx hy =>
      (hq.inside j hj hy).2 (piece_in hi (hp.inside i hi hx))
  refine ⟨D,?_,?_,?_,?_⟩
  · intro i hi
    dsimp only [D]
    split
    · exact hp.inside i ‹_›
    · exact (hq.inside i (hmc _ hi ‹_›)).trans sdiff_subset
  · intro i hi
    dsimp only [D]
    split
    · exact hp.measurable i ‹_›
    · exact hq.measurable i (hmc _ hi ‹_›)
  · intro i hi
    dsimp only [D]
    split
    · exact hp.mass i ‹_›
    · exact hq.mass i (hmc _ hi ‹_›)
  intro i hi j hj hne
  dsimp only [D]
  split <;> split
  · exact hp.apart i ‹_› j ‹_› hne
  · exact hd i ‹_› j (hmc _ hj ‹_›)
  · exact (hd j ‹_› i (hmc _ hi ‹_›)).symm
  · exact hq.apart i (hmc _ hi ‹_›) j (hmc _ hj ‹_›) hne

#print axioms outside_union
#print axioms outside_disjoint
#print axioms Fits.outside
#print axioms Pieces.join

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
variable {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    {s t : Finset ι} {A B : ι → Set E} {w : ι → ℝ} {i j : ι}

def clashes (s : Finset ι) (A : ι → Set E) :=
  (s ×ˢ s).filter fun p => p.1 ≠ p.2 ∧ ¬ Disjoint (A p.1) (A p.2)

omit [MeasurableSpace E] in
theorem clash_decreases (h : ∀ k, B k ⊆ A k) (hi : i ∈ s) (hj : j ∈ s)
    (hne : i ≠ j) (ha : ¬ Disjoint (A i) (A j)) (hb : Disjoint (B i) (B j)) :
    (clashes s B).card < (clashes s A).card := by
  apply Finset.card_lt_card
  constructor
  · intro p hp
    obtain ⟨hl,hij,hx⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hl,hij,fun he => hx (he.mono (h _) (h _))⟩
  intro ht
  have h' : (i,j) ∈ clashes s A :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hne,ha⟩
  exact (Finset.mem_filter.mp (ht h')).2.2 hb

theorem Pieces.enlarge {C : ι → Set E} (hp : Pieces μ B C w s)
    (h : ∀ k, B k ⊆ A k) : Pieces μ A C w s :=
  {hp with inside := fun k hk => (hp.inside k hk).trans (h k)}

theorem Fits.disjoint_pieces [IsFiniteMeasure μ] (hh : Fits μ A w s) (h : Sweep μ)
    (hm : ∀ k ∈ s, MeasurableSet (A k)) (hp : ∀ k ∈ s, 0 ≤ w k)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j)) :
    ∃ B, Pieces μ A B w s := by
  have hs : ∀ k : ι, ∃ D : Set E, k ∈ s → D ⊆ A k ∧ MeasurableSet D ∧ μ.real D = w k := by
    intro k
    by_cases hk : k ∈ s
    · have hl := hh {k} (Finset.singleton_subset_iff.mpr hk)
      rw [Finset.sum_singleton,pool_singleton] at hl
      obtain ⟨D,hs,hm',he⟩ := h.piece (hm k hk) (hp k hk) hl
      exact ⟨D,fun _ => ⟨hs,hm',he⟩⟩
    exact ⟨∅,fun he => False.elim (hk he)⟩
  choose B hB using hs
  exact ⟨B,fun i hi => (hB i hi).1,fun i hi => (hB i hi).2.1,
    fun i hi => (hB i hi).2.2,fun i hi j hj hij =>
    (hd i hi j hj hij).mono (hB i hi).1 (hB j hj).1⟩

#print axioms clash_decreases
#print axioms Pieces.enlarge
#print axioms Fits.disjoint_pieces

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
variable {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    {s t : Finset ι} {A B : ι → Set E} {w : ι → ℝ} {i j : ι}

/-- If removing every competing point for a pair would breach a quota,
stop at the first binding proper subfamily. -/
theorem Fits.tighten [IsFiniteMeasure μ] (hh : Fits μ A w s) (h : Sweep μ)
    (hm : ∀ k ∈ s, MeasurableSet (A k)) (hj : j ∈ s) (hne : i ≠ j) :
    ∃ B : ι → Set E, (∀ k, B k ⊆ A k) ∧ (∀ k ∈ s, MeasurableSet (B k)) ∧
      Fits μ B w s ∧ (Saturated μ B w s ∨ Disjoint (B i) (B j)) := by
  let L := s.powerset.filter fun t => i ∈ t ∧ j ∉ t
  have mem (t : Finset ι) : t ∈ L ↔ t ⊆ s ∧ i ∈ t ∧ j ∉ t := by
    simp [L]
  let g := fun (t : Finset ι) (r : ℝ) =>
    μ.real (pool (trim A i j (h.pass r)) t) - ∑ k ∈ t, w k
  have hg : ∀ t ∈ L, Continuous (g t) := fun t ht =>
    (continuous_trim h hm ((mem _).mp ht).1 i hj).sub continuous_const
  have hl : ∀ t ∈ L, 0 ≤ g t h.start := by
    intro t ht
    have em : trim A i j (h.pass h.start) = A := by
      ext k x
      simp [h.initial,trim]
    exact sub_nonneg.mpr (by rw [em]; exact hh t ((mem t).mp ht).1)
  have good (r : ℝ) (hr : ∀ t ∈ L, 0 ≤ g t r) :
      Fits μ (trim A i j (h.pass r)) w s := by
    intro t ht
    by_cases ht' : i ∈ t ∧ j ∉ t
    · exact sub_nonneg.mp (hr _ ((mem t).mpr ⟨ht,ht'⟩))
    rw [trim_other i j hne.symm _ ht']
    exact hh t ht
  by_cases he : ∀ t ∈ L, 0 ≤ g t h.stop
  · refine ⟨_,fun k => trim_subset A i j k (h.pass h.stop),
      trim_measurable hm hj i (h.measurable h.stop),good _ he,Or.inr ?_⟩
    simp [trim,h.terminal,hne.symm]
    exact Set.disjoint_left.mpr fun _ hx hy => hx.2 hy
  obtain ⟨r,hg',t,ht,ht'⟩ := first_barrier L hg h.order hl he
  obtain ⟨hts,hi,hj'⟩ := (mem _).mp ht
  refine ⟨_,fun k => trim_subset A i j k (h.pass r),
    trim_measurable hm hj i (h.measurable r),good _ hg',Or.inl ?_⟩
  exact ⟨t,⟨hts,fun le => hj' (le hj)⟩,⟨_,hi⟩,sub_eq_zero.mp ht'⟩

#print axioms Fits.tighten

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
variable {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    {s t : Finset ι} {A B : ι → Set E} {w : ι → ℝ} {i j : ι}

/-- Among all feasible reductions of the allowed sets choose one with the
fewest overlaps. A sweep can then stop only at a binding constraint. -/
theorem Fits.resolve [IsFiniteMeasure μ] (hh : Fits μ A w s) (h : Sweep μ)
    (hm : ∀ k ∈ s, MeasurableSet (A k)) (hp : ∀ k ∈ s, 0 ≤ w k) :
    (∃ C, Pieces μ A C w s) ∨
      ∃ B, (∀ k, B k ⊆ A k) ∧ (∀ k ∈ s, MeasurableSet (B k)) ∧
        Fits μ B w s ∧ Saturated μ B w s := by
  let Q := fun n => ∃ B : ι → Set E, (∀ k, B k ⊆ A k) ∧
    (∀ k ∈ s, MeasurableSet (B k)) ∧ Fits μ B w s ∧ (clashes s B).card = n
  have hx : ∃ n, Q n := ⟨_,A,fun _ => Subset.rfl,hm,hh,rfl⟩
  obtain ⟨B,hb,hmb,hb',hc⟩ := Nat.find_spec hx
  by_cases hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j)
  · obtain ⟨C,hC⟩ := hb'.disjoint_pieces h hmb hp hd
    exact Or.inl ⟨C,hC.enlarge hb⟩
  push Not at hd
  obtain ⟨i,hi,j,hj,hn,hd⟩ := hd
  obtain ⟨C,hcb,hmC,hc',hor⟩ := hb'.tighten h hmb hj hn
  have hs : ∀ k, C k ⊆ A k := fun k => (hcb k).trans (hb k)
  rcases hor with he|he
  · exact Or.inr ⟨C,hs,hmC,hc',he⟩
  have less := clash_decreases hcb hi hj hn hd he
  rw [hc] at less
  exact False.elim (Nat.find_min hx less ⟨C,hs,hmC,hc',rfl⟩)

theorem Fits.pieces [IsFiniteMeasure μ] (hh : Fits μ A w s) (h : Sweep μ)
    (hm : ∀ k ∈ s, MeasurableSet (A k)) (hp : ∀ k ∈ s, 0 ≤ w k) :
    ∃ C, Pieces μ A C w s := by
  induction s using Finset.strongInductionOn generalizing A with
  | _ s ih =>
    rcases hh.resolve h hm hp with he|⟨B,hb,hmb,hb',t,ht,hn,he⟩
    · exact he
    have htM := pool_measurable (s:=t) fun i hi => hmb i (ht.1 hi)
    obtain ⟨C,hC⟩ := ih t ht (A:=B) (fun _ hu => hb' _ (hu.trans ht.1))
      (fun i hi => hmb i (ht.1 hi)) (fun i hi => hp i (ht.1 hi))
    obtain ⟨D,hD⟩ := ih (s \ t) (Finset.sdiff_ssubset ht.1 hn) (hb'.outside ht.1 htM he)
      (fun i hi => (hmb i (Finset.mem_sdiff.mp hi).1).diff htM)
      (fun i hi => hp i (Finset.mem_sdiff.mp hi).1)
    obtain ⟨F,hF⟩ := hC.join hD
    exact ⟨F,hF.enlarge hb⟩

#print axioms Fits.resolve
#print axioms Fits.pieces

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
variable {E ι : Type*} [MeasurableSpace E] {μ : Measure E}

variable [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    {A B : ι → Set E} {w : ι → ℝ}

omit [MeasurableSpace ι] [Nonempty ι] in
theorem Pieces.cover [IsFiniteMeasure μ] (h : Pieces μ A B w Finset.univ)
    (hs : ∑ i, w i = μ.real univ) :
    ∀ᵐ x ∂μ, ∃ i, x ∈ B i := by
  have hm : ∀ i, MeasurableSet (B i) := fun i => h.measurable i (Finset.mem_univ _)
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    exact h.apart _ (Finset.mem_univ _) _ (Finset.mem_univ _) hij
  have he : μ.real (⋃ i, B i) = μ.real univ := by
    rw [measureReal_iUnion_fintype hd hm,← hs]
    exact Finset.sum_congr rfl h.mass
  have hz : μ ((⋃ i, B i)ᶜ) = 0 := by
    rw [← measureReal_eq_zero_iff,measureReal_compl (MeasurableSet.iUnion hm),he,sub_self]
  rw [ae_iff,show {x | ¬ ∃ i, x ∈ B i} = (⋃ i, B i)ᶜ by ext; simp]
  exact hz

theorem Pieces.label [IsFiniteMeasure μ] (h : Pieces μ A B w Finset.univ)
    (hs : ∑ i, w i = μ.real univ) :
    ∃ f : E → ι, Measurable f ∧ (∀ i, μ.real {x | f x = i} = w i) ∧
      ∀ᵐ x ∂μ, x ∈ A (f x) := by
  let z : ι := Classical.arbitrary ι
  let L : Set E := {x | ∃ i, x ∈ B i}
  let f := fun x => if hx : ∃ i, x ∈ B i then Classical.choose hx else z
  have he : ∀ x ∈ L, x ∈ B (f x) := by
    intro x hx
    change ∃ i, x ∈ B i at hx
    simpa [f,hx] using Classical.choose_spec hx
  have eq (x : E) (hx : x ∈ L) (i : ι) : f x = i ↔ x ∈ B i := by
    constructor
    · rintro rfl
      exact he x hx
    intro hi
    by_contra hn
    exact Set.disjoint_left.mp (h.apart _ (Finset.mem_univ _) _ (Finset.mem_univ _) hn)
      (he x hx) hi
  refine ⟨f,?_,?_,?_⟩
  · apply measurable_to_countable
    intro y
    let i := f y
    change MeasurableSet (f ⁻¹' {i})
    have hi : MeasurableSet (B i) := h.measurable i (Finset.mem_univ _)
    have hm : MeasurableSet L := by
      rw [show L = ⋃ i, B i by ext; simp [L]]
      exact MeasurableSet.iUnion fun j => h.measurable j (Finset.mem_univ _)
    have ha : f ⁻¹' {i} = (L ∩ B i) ∪ (if z = i then Lᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ L
      · by_cases hz : z = i <;> simp [hx,hz,eq x hx]
      change ¬ ∃ i, x ∈ B i at hx
      by_cases hz : z = i <;> simp [L,f,hx,hz]
    rw [ha]
    split <;> exact (hm.inter hi).union (by first | exact hm.compl | exact MeasurableSet.empty)
  · intro i
    rw [← h.mass _ (Finset.mem_univ i)]
    apply measureReal_congr
    filter_upwards [h.cover hs] with x hx
    exact eq x hx i
  filter_upwards [h.cover hs] with x hx
  exact h.inside _ (Finset.mem_univ _) (he x hx)

#print axioms Pieces.cover
#print axioms Pieces.label

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
variable {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    {s t : Finset ι} {A B : ι → Set E} {w : ι → ℝ} {i j : ι}

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [IsFiniteMeasure μ]

theorem measurable_quota {f : E → ι} (hf : Measurable f)
    (hw : ∀ i, μ.real {x | f x = i} = w i) (s : Finset ι) :
    μ.real {x | f x ∈ s} = ∑ i ∈ s, w i := by
  let B := fun i => {x | f x = i}
  have he : {x | f x ∈ s} = pool B s := by
    ext x
    simp [mem_pool,B]
  have hm : ∀ i, MeasurableSet (B i) := fun i => hf (measurableSet_singleton i)
  have hd : (s : Set ι).PairwiseDisjoint B := by
    intro i _ j _ h
    exact Set.disjoint_left.mpr fun _ hi hj => h (Eq.trans (Eq.symm hi) hj)
  rw [he,pool,measureReal_biUnion_finset hd (fun i _ => hm i)]
  exact Finset.sum_congr rfl fun i _ => hw i

theorem charged [Fintype ι] {f : E → ι} (hf : Measurable f)
    (hw : ∀ i, μ.real {x | f x = i} = w i) (he : ∀ᵐ x ∂μ, x ∈ A (f x)) :
    Fits μ A w Finset.univ := by
  intro s _
  rw [← measurable_quota hf hw s]
  have hs : {x | f x ∈ s} ≤ᵐ[μ] pool A s := by
    filter_upwards [he] with x hx
    exact fun h => mem_pool.mpr ⟨_,h,hx⟩
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)

/-- Finite real quotas on an atomless standard Borel space. The union
condition concerns every subfamily, including subsets of repeated labels. -/
theorem quota_iff [Fintype ι] [Nonempty ι] [StandardBorelSpace E] [NullSingletonClass μ]
    (hm : ∀ i, MeasurableSet (A i)) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = μ.real univ) :
    Fits μ A w Finset.univ ↔ ∃ f : E → ι, Measurable f ∧
      (∀ i, μ.real {x | f x = i} = w i) ∧ ∀ᵐ x ∂μ, x ∈ A (f x) := by
  constructor
  · intro hh
    obtain ⟨q⟩ := has_sweep (μ:=μ)
    obtain ⟨C,hC⟩ := hh.pieces q (fun i _ => hm i) (fun i _ => hw i)
    exact hC.label hs
  rintro ⟨f,hf,hp,he⟩
  exact charged hf hp he

#print axioms measurable_quota
#print axioms charged
#print axioms quota_iff

end NonLocalLib.Kernel.MassAssignment
