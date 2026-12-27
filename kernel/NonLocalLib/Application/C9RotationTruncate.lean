module

public import NonLocalLib.Application.C9RotationEven
public import NonLocalLib.Application.C10RoundTwoCuts
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded cutoffs converge on every finite Lp
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Rotation
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average


theorem dominated_zero {v : ℕ → X → ℝ} {w : X → ℝ} (hp : 1 ≤ p) (ht : p ≠ ⊤)
    (hv : ∀ k, MemLp (v k) p volume) (hw : MemLp w p volume)
    (hb : ∀ k x, ‖v k x‖ ≤ ‖w x‖) (he : ∀ x, Tendsto (fun k => v k x) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (v k) p volume) atTop (𝓝 0) := by
  have hz := (zero_lt_one.trans_le hp).ne'
  have hr := ENNReal.toReal_pos hz ht
  have h : Tendsto (fun k => ∫ x, ‖v k x‖ ^ p.toReal) atTop (𝓝 0) := by
    rw [← integral_zero X ℝ (μ:=volume)]
    apply tendsto_integral_of_dominated_convergence (fun x => ‖w x‖ ^ p.toReal)
      (fun k => ((hv k).integrable_norm_rpow hz ht).1) (hw.integrable_norm_rpow hz ht)
    · intro k
      filter_upwards with x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hb k x) hr.le
    filter_upwards with x
    simpa [Function.comp_def,Real.zero_rpow hr.ne'] using
      (Real.continuous_rpow_const hr.le).continuousAt.tendsto.comp (he x).norm
  simp_rw [fun i => (hv i).eLpNorm_eq_integral_rpow_norm hz ht]
  simpa [Function.comp_def,Real.zero_rpow (inv_pos.mpr hr).ne'] using
    ENNReal.tendsto_ofReal ((Real.continuous_rpow_const (inv_nonneg.mpr hr.le)).continuousAt.tendsto.comp h)

def truncate (χ : C10.Cutoffs n) (f : X → ℝ) (k : ℕ) := χ.η k * f

theorem truncate_le (χ : C10.Cutoffs n) (f : X → ℝ) (k : ℕ) (x : X) :
    ‖truncate χ f k x‖ ≤ ‖f x‖ ∧ ‖(truncate χ f k - f) x‖ ≤ ‖f x‖ := by
  obtain ⟨a,b⟩ := χ.range k x
  rw [Pi.sub_apply,truncate,Pi.mul_apply,← sub_one_mul,norm_mul,norm_mul]
  constructor <;> apply mul_le_of_le_one_left (norm_nonneg _) <;>
    rw [Real.norm_eq_abs,abs_le] <;> constructor <;> linarith

theorem truncate_mem (χ : C10.Cutoffs n) (hf : MemLp f p volume) (k : ℕ) :
    MemLp (truncate χ f k) p volume :=
  hf.mono ((χ.smooth k).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun x => (truncate_le χ f k x).1)

theorem truncate_lim (χ : C10.Cutoffs n) (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : MemLp f p volume) :
    Tendsto (fun k => eLpNorm (truncate χ f k - f) p volume) atTop (𝓝 0) := by
  apply dominated_zero hp ht (fun k => (truncate_mem χ hf k).sub hf) hf
    (fun k x => (truncate_le χ f k x).2)
  intro x
  simpa [truncate] using ((χ.limit x).mul_const (f x)).sub_const (f x)

end NonLocalLib.Application.C9.Rotation
