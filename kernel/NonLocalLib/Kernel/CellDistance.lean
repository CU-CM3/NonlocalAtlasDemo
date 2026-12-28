module

public import NonLocalLib.Kernel.CellWeighted
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Strong convergence of transport cell averages -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.CellAverage
open MeasureTheory Filter Topology Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {p : ℕ} {u v w : X → ℝ}

def error (μ : Measure X) (p : ℕ) (f g : X → ℝ) := ∫ x, ‖f x - g x‖^p ∂μ

omit [IsFiniteMeasure μ] in
theorem error_pos : 0 ≤ error μ p u v := integral_nonneg fun _ => by positivity

omit [IsFiniteMeasure μ] in
theorem reverse : error μ p u v = error μ p v u := by
  unfold error
  exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp; rw [abs_sub_comm])

theorem error_bound (hu : MemLp u p μ) (hv : MemLp v p μ) (hw : MemLp w p μ) :
    error μ p u w ≤ 2^p * (error μ p u v + error μ p v w) := by
  have huv := (hu.sub hv).integrable_norm_pow'
  have hvw := (hv.sub hw).integrable_norm_pow'
  have huw := (hu.sub hw).integrable_norm_pow'
  simp only [Pi.sub_apply] at huv hvw huw
  unfold error
  rw [← integral_add huv hvw,← integral_const_mul]
  apply integral_mono huw ((huv.add hvw).const_mul _)
  intro x
  have hl : ‖u x-w x‖ ≤ ‖u x-v x‖+‖v x-w x‖ := by
    simpa only [dist_eq_norm] using dist_triangle (u x) (v x) (w x)
  rcases le_total ‖u x-v x‖ ‖v x-w x‖ with h|h
  · have hh := pow_le_pow_left₀ (norm_nonneg (u x-w x))
      (show ‖u x-w x‖ ≤ 2*‖v x-w x‖ by linarith only [h,hl]) p
    rw [mul_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
  · have hh := pow_le_pow_left₀ (norm_nonneg (u x-w x))
      (show ‖u x-w x‖ ≤ 2*‖u x-v x‖ by linarith only [h,hl]) p
    rw [mul_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))

variable [MetricSpace X] [BorelSpace X]

theorem test_mem {T : X → X} (p : ℕ) (g : BoundedContinuousFunction X ℝ)
    (hT : Measurable T) : MemLp (g ∘ T) p μ :=
  MemLp.of_bound (g.continuous.measurable.comp hT).aestronglyMeasurable ‖g‖
    (Eventually.of_forall fun x => g.norm_coe_le_norm (T x))

theorem test_limit (hp : 1 ≤ p) (g : BoundedContinuousFunction X ℝ)
    {T : ℕ → X → X} (ht : ∀ n, Measurable (T n))
    (move : ∀ᵐ x ∂μ, Tendsto (fun n => T n x) atTop (𝓝 x)) :
    Tendsto (fun n => error μ p (g ∘ T n) g) atTop (𝓝 0) := by
  unfold error
  have h := tendsto_integral_of_dominated_convergence
    (μ := μ) (F := fun n x => ‖g (T n x)-g x‖^p) (f := fun _ => (0:ℝ))
    (fun _ => (2*‖g‖)^p)
    (fun n => (((g.continuous.measurable.comp (ht n)).sub
      g.continuous.measurable).norm.pow_const _).aestronglyMeasurable)
    (integrable_const _)
    (fun n => Eventually.of_forall (fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (by linarith [norm_sub_le (g (T n x)) (g x),g.norm_coe_le_norm (T n x),
          g.norm_coe_le_norm x]) _))
    (by
      filter_upwards [move] with x hx
      have h₀ := ((g.continuous.continuousAt.tendsto.comp hx).sub_const (g x)).norm.pow p
      simpa [Function.comp_def,zero_pow (by omega : p ≠ 0)] using h₀)
  simpa only [integral_zero,Function.comp_def] using h

#print axioms error_bound
#print axioms test_limit
end NonLocalLib.Kernel.CellAverage
