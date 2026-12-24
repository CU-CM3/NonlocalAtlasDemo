module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Smooth sign tests for nonlinear extension equations

The trace law is allowed to be any strictly increasing function. The
additional interior energy uses the square of the gradient magnitude
times a nonnegative, possibly nonconstant weight.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SignTest
open MeasureTheory Filter Topology Real

def smooth (n : ℕ) (z : ℝ) := smoothTransition (n*z)

theorem continuous (n : ℕ) : Continuous (smooth n) :=
  smoothTransition.continuous.comp (continuous_const.mul continuous_id)

theorem increasing (n : ℕ) : Monotone (smooth n) :=
  fun _ _ h => smoothTransition.monotone (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))

theorem unit (n : ℕ) (z : ℝ) : ‖smooth n z‖ ≤ 1 := by
  rw [smooth,Real.norm_eq_abs,abs_of_nonneg (smoothTransition.nonneg _)]
  exact smoothTransition.le_one _

theorem limit {a t : ℝ} (h : 0 < t ↔ 0 < a) :
    Tendsto (fun n => a * smooth n t) atTop (𝓝 (max a 0)) := by
  apply tendsto_const_nhds.congr'
  by_cases ht : 0 < t
  · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/t))]
      with n hn
    rw [smooth,smoothTransition.one_of_one_le ((div_le_iff₀ ht).mp hn),
      max_eq_left (h.mp ht).le,mul_one]
  · have ha := le_of_not_gt (mt h.mpr ht)
    filter_upwards with n
    rw [smooth,smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (le_of_not_gt ht)),
      max_eq_right ha,mul_zero]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f g w : X → ℝ}

def plus (μ : Measure X) (f : X → ℝ) := ∫ x, max (f x) 0 ∂μ

theorem integrable_plus (hf : Integrable f μ) : Integrable (fun x => max (f x) 0) μ :=
  hf.sup (integrable_zero X ℝ μ)

theorem convergence (hf : Integrable f μ) (hw : AEStronglyMeasurable w μ)
    (hs : ∀ᵐ x ∂μ, 0 < w x ↔ 0 < f x) :
    Tendsto (fun n => ∫ x, f x * smooth n (w x) ∂μ) atTop (𝓝 (plus μ f)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => |f x|)
    (fun n => hf.aestronglyMeasurable.mul ((continuous n).comp_aestronglyMeasurable hw))
    hf.abs (fun n => Eventually.of_forall fun x => ?_) (hs.mono fun _ hx => limit hx)
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (unit n _)

theorem forcing (hg : Integrable g μ) (hw : AEStronglyMeasurable w μ) (n : ℕ) :
    (∫ x, g x * smooth n (w x) ∂μ) ≤ plus μ g := by
  refine integral_mono (hg.mul_bdd ((continuous n).comp_aestronglyMeasurable hw)
    (Eventually.of_forall fun x => unit n _)) (integrable_plus hg) ?_
  intro x
  rcases le_total 0 (g x) with h|h
  · exact (mul_le_of_le_one_right h (smoothTransition.le_one _)).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonpos_of_nonneg h (smoothTransition.nonneg _)).trans (le_max_right _ _)

def dissipation (ρ U G : Y → ℝ) (n : ℕ) (y : Y) :=
  ρ y * deriv (smooth n) (U y) * (G y)^2

structure WeakTests (μ : Measure X) (ν : Measure Y)
    (f g w : X → ℝ) (ρ U G : Y → ℝ) : Prop where
  trace : AEStronglyMeasurable w μ
  order : ∀ᵐ x ∂μ, 0 < w x ↔ 0 < f x
  weight : 0 ≤ᵐ[ν] ρ
  finite : ∀ n, Integrable (dissipation ρ U G n) ν
  tested : ∀ n, (∫ y, dissipation ρ U G n y ∂ν) + (∫ x, f x * smooth n (w x) ∂μ) ≤
    ∫ x, g x * smooth n (w x) ∂μ

theorem contraction {ρ U G : Y → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : WeakTests μ ν f g w ρ U G) : plus μ f ≤ plus μ g := by
  apply le_of_tendsto (convergence hf h.trace h.order)
  filter_upwards with n
  have h0 : 0 ≤ ∫ y, dissipation ρ U G n y ∂ν := by
    apply integral_nonneg_of_ae
    filter_upwards [h.weight] with y hy
    exact mul_nonneg (mul_nonneg hy (increasing n).deriv_nonneg) (sq_nonneg _)
  exact (le_add_of_nonneg_left h0).trans ((h.tested n).trans (forcing hg h.trace n))

end NonLocalLib.Kernel.SignTest
