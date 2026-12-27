module

public import NonLocalLib.Application.B7FlowMultiplier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Measurable action and positive diagonal bound of the multiplier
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


namespace Coefficient
variable (b : Coefficient E)

theorem sq_dist (t : ℝ) (u v : Y) :
    dist (b.mult t u) v ^ 2 = ∫ z, (b.w t z * u z - v z)^2 ∂ν := by
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [b.mult_ae t u,Lp.coeFn_sub (b.mult t u) v] with z h₁ h₂
  rw [h₂,Pi.sub_apply,h₁,Real.inner_apply,sq]

theorem distances (u v : Y) : Measurable fun t => dist (b.mult t u) v := by
  have h : Measurable fun p : ℝ × (E × E) => (b.w p.1 p.2 * u p.2 - v p.2)^2 :=
    ((b.meas.mul ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)).sub
      ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)).pow_const 2
  have hi : StronglyMeasurable (fun t => ∫ z, (b.w t z * u z - v z)^2 ∂ν) :=
    h.stronglyMeasurable.integral_prod_right'
  have hd := hi.measurable.sqrt
  simpa only [← b.sq_dist,sqrt_sq dist_nonneg] using hd

theorem strong {g : ℝ → Y} (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun t => b.mult t (g t)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  exact acting_meas b.mult b.distances hg

theorem positive (t : ℝ) (u : Y) :
    (1/2:ℝ)*‖u‖^2 ≤ ⟪b.mult t u,u⟫ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def,← integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner u u).const_mul _) (L2.integrable_inner _ _)
  filter_upwards [b.mult_ae t u] with z hz
  rw [hz,Real.inner_apply,Real.inner_apply,mul_assoc]
  exact mul_le_mul_of_nonneg_right (b.lower t z) (mul_self_nonneg _)

theorem pair (t : ℝ) (u v : Y) {G : E × E → ℝ} (h : (fun z => ⟪u z,v z⟫) =ᵐ[ν] G) :
    ⟪b.mult t u,v⟫ = ∫ z, b.w t z * G z ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [b.mult_ae t u,h] with z hz he
  rw [hz,← he,Real.inner_apply,Real.inner_apply,mul_assoc]

#print axioms strong
end Coefficient

end NonLocalLib.Application.B7.Flow
