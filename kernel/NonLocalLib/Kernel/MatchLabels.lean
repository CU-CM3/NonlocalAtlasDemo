module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import NonLocalLib.Kernel.EmpiricalEnergy
public import NonLocalLib.Kernel.MatchQuotas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Empirical measures, repeated labels and displacement scales
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric NonLocalLib.Kernel.RadialGraph
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {μ : Measure E} {z : ι → E} {r : ℝ}

/-- Ball-union inequalities for the finite list of labels. -/
def enough (μ : Measure E) (z : ι → E) (r : ℝ) :=
  Fits μ (fun i => closedBall (z i) r) (fun _ => (Fintype.card ι : ℝ)⁻¹) Finset.univ

def allocation (μ : Measure E) (z : ι → E) (r : ℝ) (g : E → ι) :=
  MeasurePreserving g μ (equalMass ι) ∧ ∀ᵐ x ∂μ, dist x (z (g x)) ≤ r

def within (μ : Measure E) (z : ι → E) (r : ℝ) (T : E → E) :=
  MeasurePreserving T μ (Measure.map z (equalMass ι)) ∧ ∀ᵐ x ∂μ, dist x (T x) ≤ r

theorem equal_singleton (i : ι) :
    equalMass ι {i} = (Fintype.card ι : ℝ≥0∞)⁻¹ := by
  simp [equalMass]

omit [MetricSpace E] [BorelSpace E] in
theorem preserve_by_cells [IsProbabilityMeasure μ] [Nonempty ι] {g : E → ι}
    (hg : Measurable g) (hm : ∀ i, μ.real {x | g x = i} = (Fintype.card ι : ℝ)⁻¹) :
    MeasurePreserving g μ (equalMass ι) := by
  refine ⟨hg,Measure.ext_of_singleton fun i => ?_⟩
  rw [Measure.map_apply hg (measurableSet_singleton i),equal_singleton]
  have h := congrArg ENNReal.ofReal (hm i)
  have ht : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_inv_of_pos ht,ENNReal.ofReal_natCast] at h
  exact h

theorem enough.assign [Nonempty ι] [StandardBorelSpace E] [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hh : enough μ z r) : ∃ g, allocation μ z r g := by
  have hs : (∑ _i : ι, (Fintype.card ι : ℝ)⁻¹) = μ.real univ := by
    have ht : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=ι)).ne'
    simp [measureReal_def,ht]
  obtain ⟨g,hg,hm,ha⟩ := (quota_iff (μ:=μ)
    (A:=fun i => closedBall (z i) r) (w:=fun _ => (Fintype.card ι : ℝ)⁻¹)
    (fun _ => measurableSet_closedBall) (fun _ => by positivity) hs).mp hh
  exact ⟨g,preserve_by_cells hg hm,ha⟩

omit [BorelSpace E] in
theorem allocation.map {g : E → ι} (h : allocation μ z r g) :
    within μ z r (z ∘ g) :=
  ⟨(show MeasurePreserving z (equalMass ι) (Measure.map z (equalMass ι)) from
    ⟨measurable_of_countable _,rfl⟩).comp h.1,h.2⟩

#print axioms equal_singleton
#print axioms preserve_by_cells
#print axioms enough.assign
#print axioms allocation.map

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric NonLocalLib.Kernel.RadialGraph
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {μ : Measure E} {z : ι → E} {r : ℝ}

theorem counting : (Measure.count : Measure ι) = ∑ i, Measure.dirac i := by
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.count_singleton,sum_apply]
  simp [Set.indicator]

omit [MetricSpace E] [BorelSpace E] in
/-- Map equal-weight labels to the observed sample points. Multiple labels at
the same location contribute with their actual multiplicity. -/
theorem prefix_measure (x : ℕ → E) (n : ℕ) :
    Measure.map (fun i : Fin n => x i.val) (equalMass (Fin n)) =
      (n:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (x i) := by
  have hm : Measurable (fun i : Fin n => x i.val) := measurable_of_countable _
  rw [equalMass,counting,Fintype.card_fin,Measure.map_smul _ hm.aemeasurable,
    Measure.map_finset_sum hm.aemeasurable,← Fin.sum_univ_eq_sum_range]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Measure.map_dirac _

omit [BorelSpace E] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem enough.mono [IsFiniteMeasure μ] (hh : enough μ z r) {s : ℝ} (hs : r ≤ s) : enough μ z s := by
  intro L hL
  apply (hh L hL).trans
  apply measureReal_mono
  · intro x hx
    obtain ⟨i,hi,ha⟩ := mem_pool.mp hx
    exact mem_pool.mpr ⟨i,hi,closedBall_subset_closedBall hs ha⟩
  · exact measure_ne_top _ _

#print axioms counting
#print axioms prefix_measure
#print axioms enough.mono

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric NonLocalLib.Kernel.RadialGraph
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {μ : Measure E} {z : ι → E} {r : ℝ}

omit [MetricSpace E] [BorelSpace E] in
theorem some_labels [Nonempty ι] [StandardBorelSpace E] [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : ∃ g : E → ι, MeasurePreserving g μ (equalMass ι) := by
  let w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹
  have hw : ∀ i, 0 ≤ w i := fun _ => by unfold w; positivity
  have hs : (∑ i, w i) = μ.real univ := by
    have ht : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=ι)).ne'
    simp [measureReal_def,ht,w]
  have fit : Fits μ (fun _ => univ) w Finset.univ := by
    intro L hL
    by_cases h : L.Nonempty
    · have he : pool (fun _ : ι => (univ:Set E)) L = univ := by
        obtain ⟨i,hi⟩ := h
        exact Set.eq_univ_of_forall fun _ => mem_pool.mpr ⟨i,hi,trivial⟩
      rw [he,← hs]
      exact Finset.sum_le_sum_of_subset_of_nonneg hL fun i _ _ => hw i
    simp [Finset.not_nonempty_iff_eq_empty.mp h,measureReal_nonneg]
  obtain ⟨g,hg,hm,_⟩ := (quota_iff (fun _ => MeasurableSet.univ) hw hs).mp fit
  exact ⟨g,preserve_by_cells hg hm⟩

omit [MetricSpace E] [BorelSpace E] in
theorem initial_cloud [StandardBorelSpace E] [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (x : ℕ → E) {n : ℕ} (hn : 0 < n) :
    ∃ T, MeasurePreserving T μ ((n:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (x i)) ∧
      ∀ a, ∃ i < n, T a = x i := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨g,hg⟩ := some_labels (μ:=μ) (ι:=Fin n)
  let Y := fun i : Fin n => x i.val
  have hp : MeasurePreserving Y (equalMass (Fin n)) (Measure.map Y (equalMass (Fin n))) :=
    ⟨measurable_of_countable _,rfl⟩
  rw [← prefix_measure]
  exact ⟨_,hp.comp hg,fun a => ⟨(g a).val,(g a).isLt,rfl⟩⟩

omit [MetricSpace E] [BorelSpace E] in
theorem sequence_for_tail [StandardBorelSpace E] [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (x : ℕ → E) {F : ℕ → (E → E) → Prop}
    (h : ∀ᶠ n : ℕ in atTop, ∃ T, MeasurePreserving T μ
        ((n:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (x i)) ∧
        (∀ a, ∃ i < n, T a = x i) ∧ F n T) :
    ∃ T : ℕ → E → E, (∀ n : ℕ, 0 < n → MeasurePreserving (T n) μ
        ((n:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (x i)) ∧
        ∀ a, ∃ i < n, T n a = x i) ∧
      ∀ᶠ n in atTop, F n (T n) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  have ex : ∀ n : ℕ, ∃ T, (0 < n → MeasurePreserving T μ
      ((n:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (x i)) ∧
        ∀ a, ∃ i < n, T a = x i) ∧
      (m ≤ n → F n T) := by
    intro n
    by_cases hn : m ≤ n
    · obtain ⟨T,ht,hr,hf⟩ := hm n hn
      exact ⟨T,fun _ => ⟨ht,hr⟩,fun _ => hf⟩
    by_cases hp : 0 < n
    · obtain ⟨T,ht⟩ := initial_cloud (μ:=μ) x hp
      exact ⟨T,fun _ => ht,fun h => False.elim (hn h)⟩
    exact ⟨id,fun h => False.elim (hp h),fun h => False.elim (hn h)⟩
  choose T hT using ex
  exact ⟨T,fun n => (hT n).1,eventually_atTop.mpr ⟨m,fun n => (hT n).2⟩⟩

#print axioms some_labels
#print axioms initial_cloud
#print axioms sequence_for_tail

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

/-- Powers are written as a quotient to expose the two exponents. -/
def cloudRate (d n : ℕ) : ℝ :=
  (Real.log n) ^ (if d = 2 then (3/4:ℝ) else (d:ℝ)⁻¹) / (n:ℝ) ^ (d:ℝ)⁻¹

theorem cloudRate_plane (n : ℕ) :
    cloudRate 2 n = (Real.log n) ^ (3/4:ℝ) / Real.sqrt n := by
  simp [cloudRate,Real.sqrt_eq_rpow]

theorem cloudRate_higher {n d : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) :
    cloudRate d n = (Real.log n / n) ^ (d:ℝ)⁻¹ := by
  rw [cloudRate,Real.div_rpow (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)]
  rw [ite_eq_right (show d ≠ 2 by omega)]

theorem positive_rate (d : ℕ) : ∀ᶠ n in atTop, 0 < cloudRate d n := by
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  exact div_pos (Real.rpow_pos_of_pos (Real.log_pos (Nat.one_lt_cast.mpr hn)) _)
    (Real.rpow_pos_of_pos (by positivity) _)

theorem vanishing_rate {d : ℕ} (hd : 0 < d) :
    Tendsto (cloudRate d) atTop (𝓝 0) := by
  let a := if d = 2 then (3/4:ℝ) else (d:ℝ)⁻¹
  exact (isLittleO_log_rpow_rpow_atTop a (by positivity : 0 < (d:ℝ)⁻¹)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop

theorem ratio_envelope {f : ℕ → ℝ} {a b : ℝ} (h : ∀ᶠ n in atTop, a ≤ f n ∧ f n ≤ b) :
    a ≤ liminf f atTop ∧ liminf f atTop ≤ limsup f atTop ∧ limsup f atTop ≤ b := by
  have hl := h.mono fun _ q => q.1
  have hu := h.mono fun _ q => q.2
  have hu' := isBoundedUnder_of_eventually_le hu
  have hl' := isBoundedUnder_of_eventually_ge hl
  exact ⟨le_liminf_of_le hu'.isCoboundedUnder_ge hl,liminf_le_limsup hu' hl',
    limsup_le_of_le hl'.isCoboundedUnder_le hu⟩

#print axioms cloudRate_plane
#print axioms cloudRate_higher
#print axioms positive_rate
#print axioms vanishing_rate
#print axioms ratio_envelope

end NonLocalLib.Kernel.MassAssignment
