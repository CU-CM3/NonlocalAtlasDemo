module

public import NonLocalLib.Application.B7FlowBalls
public import NonLocalLib.Application.C7Forms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · The measurable coefficient of (5.4) acting on the pair space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)
local notation "X" => Lp ℝ 2 (volume : Measure E)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))


structure Coefficient (E : Type*) [MeasurableSpace E] where
  w : ℝ → E × E → ℝ
  meas : Measurable (Function.uncurry w)
  symm : ∀ t z, w t (Prod.swap z) = w t z
  lower : ∀ t z, 1/2 ≤ w t z
  upper : ∀ t z, w t z ≤ 1

namespace Coefficient

variable (b : Coefficient E)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem slice (t : ℝ) : Measurable (b.w t) :=
  b.meas.comp (measurable_const.prodMk measurable_id)

theorem mem (t : ℝ) (u : Y) : MemLp (fun z => b.w t z * u z) 2 ν := by
  apply (Lp.memLp u).mono ((b.slice t).stronglyMeasurable.mul
    (Lp.stronglyMeasurable u)).aestronglyMeasurable
  filter_upwards with z
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (show 0 ≤ b.w t z by linarith only [b.lower t z])]
  exact mul_le_of_le_one_left (norm_nonneg _) (b.upper t z)

def product (t : ℝ) (u : Y) := (b.mem t u).toLp _

theorem product_ae (t : ℝ) (u : Y) : ∀ᵐ z ∂ν, b.product t u z = b.w t z * u z :=
  (b.mem t u).coeFn_toLp

theorem norm_le (t : ℝ) (u : Y) : ‖b.product t u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [b.product_ae t u] with z hz
  rw [hz,norm_mul,Real.norm_of_nonneg (show 0 ≤ b.w t z by linarith only [b.lower t z])]
  exact mul_le_of_le_one_left (norm_nonneg _) (b.upper t z)

def mult (t : ℝ) : Y →L[ℝ] Y := by
  refine LinearMap.mkContinuous
    ({toFun := b.product t, map_add' := ?_, map_smul' := ?_} : Y →ₗ[ℝ] Y) 1
    (fun u => (b.norm_le t u).trans_eq (one_mul _).symm)
  · intro u v
    apply Lp.ext
    filter_upwards [b.product_ae t (u+v),b.product_ae t u,b.product_ae t v,Lp.coeFn_add u v,
      Lp.coeFn_add (b.product t u) (b.product t v)] with z h h₁ h₂ h₃ h₄
    rw [h,h₃,Pi.add_apply,mul_add,h₄,Pi.add_apply,h₁,h₂]
  · intro c u
    change b.product t (c • u) = c • b.product t u
    apply Lp.ext
    filter_upwards [b.product_ae t (c • u),b.product_ae t u,Lp.coeFn_smul c u,
      Lp.coeFn_smul c (b.product t u)] with z h h₁ h₂ h₃
    rw [h,h₂,Pi.smul_apply,h₃,Pi.smul_apply,h₁,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem mult_ae (t : ℝ) (u : Y) : ∀ᵐ z ∂ν, b.mult t u z = b.w t z * u z :=
  b.product_ae t u

end Coefficient

end NonLocalLib.Application.B7.Flow
