module

public import NonLocalLib.Kernel.ClosedShadow
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two closed-set estimates for laws on path spaces

Form the probability estimates using real outer measures. Only the
finite-coordinate tests need measurability. Tail unions of these tests
are sufficient to transfer a deterministic exclusion property.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Skorokhod

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [MetricSpace E] {x y : ℝ → E} {s t : ℕ → ℝ}
    {n : ℕ} {a b c d h T ε δ : ℝ}

variable {Ω W ι : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [MeasurableSpace E] [BorelSpace E] {l : Filter ι}
    {X : ι → Ω → ℝ → E} {A : W → ℝ → E}

theorem eventual_upper {f : ι → Ω → E} {g : W → E}
    (h : TendstoInDistribution f l g (fun _ => P) Q) {C : Set E}
    (hc : IsClosed C) (he : 0 < ε) :
    ∀ᶠ i in l, P.real (f i ⁻¹' C) < Q.real (g ⁻¹' C) + ε := by
  have hb := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hc
  change limsup (fun i => P.map (f i) C) l ≤ Q.map g C at hb
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hc.measurableSet] at hb
  let r := Q.real (g ⁻¹' C) + ε
  have hr : 0 < r := add_pos_of_nonneg_of_pos measureReal_nonneg he
  have ha : Q (g ⁻¹' C) < ENNReal.ofReal r := by
    rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by finiteness),ENNReal.toReal_ofReal hr.le]
    exact lt_add_of_pos_right _ he
  filter_upwards [eventually_lt_of_limsup_lt (hb.trans_lt ha) (by isBoundedDefault)] with i hi
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable i) hc.measurableSet,
    ← ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by finiteness),ENNReal.toReal_ofReal hr.le] at hi
  exact hi

theorem tail_upper {D : ℕ → Set W} {S : Set W} (hm : ∀ i, NullMeasurableSet (D i) Q)
    (h : ∀ᵐ w ∂Q, w ∉ S → ∀ᶠ i in atTop, w ∉ D i) (he : 0 < ε) :
    ∀ᶠ i in atTop, Q.real (D i) < Q.real S + ε := by
  let F (i : ℕ) := ⋃ j ≥ i, D j
  have hf (i : ℕ) : NullMeasurableSet (F i) Q :=
    .iUnion fun j => .iUnion fun _ => hm j
  have ha : Antitone F := by
    intro i j hij
    exact iUnion₂_mono' fun k hk => ⟨k,hij.trans hk,Subset.rfl⟩
  have ht := tendsto_measure_iInter_atTop hf ha ⟨0,measure_ne_top _ _⟩
  have hv : Q (⋂ i, F i) ≤ Q S := by
    apply measure_mono_ae
    filter_upwards [h] with w h'
    intro hw
    by_contra hn
    obtain ⟨i,hi⟩ := eventually_atTop.mp (h' hn)
    obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp (mem_iInter.mp hw i)
    exact hi j hj hj'
  have hu := (ENNReal.toReal_mono (measure_ne_top _ _) hv).trans_lt (lt_add_of_pos_right _ he)
  filter_upwards [((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht).eventually
    (gt_mem_nhds hu)] with i hi
  exact (measureReal_mono (μ := Q) (show D i ⊆ F i from
    fun _ hw => mem_iUnion₂.mpr ⟨i,le_rfl,hw⟩)).trans_lt hi

#print axioms eventual_upper
#print axioms tail_upper

end NonLocalLib.Kernel.Skorokhod
