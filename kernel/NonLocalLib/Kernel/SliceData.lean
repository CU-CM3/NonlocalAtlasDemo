module

public import NonLocalLib.Kernel.SliceSelect
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Strong L² data on a slice and its zero extension -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {z : ℕ → ℝ → ℝ} {s : ℕ → ℝ} {L : ℝ}

structure Data (D : Set ℝ) (f : ℝ → ℝ) (M A B : ℝ)
    (s : ℕ → ℝ) (z : ℕ → ℝ → ℝ) (u : ℝ → ℝ) : Prop where
  domain : IsOpen D
  inside : D ⊆ Ioo A B
  room : A < B
  step : ∀ n, 0 < s n
  small : Tendsto s atTop (𝓝 0)
  meas : ∀ n, Measurable (z n)
  input : MemLp u 2 (volume.restrict D)
  conv : Tendsto (fun n => eLpNorm (z n - u) 2 (volume.restrict D)) atTop (𝓝 0)
  nonneg : 0 ≤ M
  bound : ∀ n, ∀ᵐ x ∂volume.restrict D, |z n x| ≤ M
  energy : ∃ C : ℝ, ∀ n, action D f (s n) (z n) ≤ C

theorem Data.limit_bound (T : Data D f M A B s z u) :
    ∀ᵐ x ∂volume.restrict D, |u x| ≤ M := by
  obtain ⟨φ,_,hφ⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
    T.conv).exists_seq_tendsto_ae
  filter_upwards [hφ,ae_all_iff.mpr T.bound] with x hx hv
  exact le_of_tendsto hx.abs (Eventually.of_forall fun n => hv (φ n))

theorem Data.integrable (T : Data D f M A B s z u) :
    Integrable (D.indicator u) := by
  have hfin : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
        exact (measure_mono T.inside).trans_lt measure_Ioo_lt_top⟩
  exact (integrable_indicator_iff T.domain.measurableSet).mpr
    (T.input.integrable (by norm_num))

theorem Data.close (T : Data D f M A B s z u) :
    Tendsto (fun n => diff A (B+1) (bounded D M (z n)) (D.indicator u)) atTop (𝓝 0) := by
  let μ := volume.restrict D
  have hfin : IsFiniteMeasure μ :=
    ⟨by rw [show μ = volume.restrict D from rfl,Measure.restrict_apply MeasurableSet.univ,univ_inter]
        exact (measure_mono T.inside).trans_lt measure_Ioo_lt_top⟩
  have ht : Tendsto (fun n => eLpNorm (z n-u) 1 μ) atTop (𝓝 0) := by
    have hh := ENNReal.Tendsto.mul_const (b := μ univ ^
      (1/(1:ℝ≥0∞).toReal - 1/(2:ℝ≥0∞).toReal)) T.conv
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)))
    rw [zero_mul] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => bot_le)
      fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
        ((T.meas n).aestronglyMeasurable.sub T.input.aestronglyMeasurable)
  have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at hh
  refine hh.congr fun n => ?_
  have hm : AEStronglyMeasurable (z n-u) μ :=
    (T.meas n).aestronglyMeasurable.sub T.input.aestronglyMeasurable
  change (eLpNorm (z n-u) 1 μ).toReal = _
  rw [eLpNorm_one_eq_lintegral_eNorm hm,← integral_norm_eq_lintegral_eNorm hm]
  simp only [μ,Pi.sub_apply,Real.norm_eq_abs]
  unfold diff
  rw [← integral_indicator T.domain.measurableSet,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [bounded_eq T.domain.measurableSet (T.bound n)] with x hx
  by_cases hd : x ∈ D
  · have hr : x ∈ Ioc A (B+1) := ⟨(T.inside hd).1,by linarith [(T.inside hd).2]⟩
    simp [hd,hr,hx]
  by_cases hr : x ∈ Ioc A (B+1) <;> simp [hd,hr,hx]

#print axioms Data.limit_bound
#print axioms Data.integrable
#print axioms Data.close
end NonLocalLib.Kernel.SliceLimit
