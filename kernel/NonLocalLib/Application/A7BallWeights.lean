module

public import NonLocalLib.Application.A7BallFive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Weighted test functions on the ball
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

variable {f g : Space → ℝ}

theorem mem_one (hf : MemLp f 2 μ) : Integrable f μ := hf.integrable (by norm_num)

theorem weight_int (hf : Integrable f μ) (hg : Continuous g) :
    Integrable (fun x => g x*f x) μ := by
  obtain ⟨M,hM⟩ := bounded.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  exact hf.bdd_mul hg.aestronglyMeasurable (inside.mono fun x hx => hM x (subset_closure hx))

theorem weight_mem (hf : MemLp f 2 μ) (hg : Continuous g) :
    MemLp (fun x => g x*f x) 2 μ := by
  have hm : AEStronglyMeasurable (fun x => g x*f x) μ :=
    hg.aestronglyMeasurable.mul hf.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  simp_rw [mul_pow]
  exact weight_int hf.integrable_sq (hg.pow 2)

theorem int_one : (∫ _ : Space, (1:ℝ) ∂μ) = V := by
  rw [integral_const,smul_eq_mul,mul_one]
  rfl

theorem int_add (hf : Integrable f μ) {g h : Space → ℝ}
    (hg : Continuous g) (hh : Continuous h) :
    (∫ x, (g x+h x)*f x ∂μ) = (∫ x, g x*f x ∂μ) + ∫ x, h x*f x ∂μ := by
  simp_rw [add_mul]
  exact integral_add (weight_int hf hg) (weight_int hf hh)

theorem int_factor (f g : Space → ℝ) (a : ℝ) :
    (∫ x, (a*g x)*f x ∂μ) = a * ∫ x, g x*f x ∂μ := by
  simp_rw [mul_assoc]
  rw [integral_const_mul]

theorem zero_of_square (hf : MemLp f 2 μ) (h : (∫ x, f x^2 ∂μ) = 0) :
    f =ᵐ[μ] 0 := by
  have h₀ := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ => sq_nonneg _) hf.integrable_sq).mp h
  filter_upwards [h₀] with x hx
  exact sq_eq_zero_iff.mp hx

end NonLocalLib.Application.A7.Threshold
