module

public import NonLocalLib.Application.E6ColumnWeight
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Scaling of the one-dimensional trace problem
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Column

open E5Harmonic
open scoped ContDiff ComplexConjugate

variable {σ τ a b : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2} {hτ : τ ∈ Ioo (0:ℝ) 2}
    {u v : ℝ → ℝ} {p q : Height}

def moment (σ : ℝ) (u v : ℝ → ℝ) :=
  ∫ y, y^(1-σ) * (u y * v y) ∂vertical

theorem scale_moment (σ : ℝ) (ha : 0 < a) (u v : ℝ → ℝ) :
    a^σ * moment σ (fun y => u (a⁻¹*y)) (fun y => v (a⁻¹*y)) = a^2 * moment σ u v := by
  let F := fun y : ℝ => y^(1-σ) * (u (a⁻¹*y)*v (a⁻¹*y))
  have he : a * (∫ y, F (a*y) ∂vertical) = ∫ y, F y ∂vertical := by
    simpa only [mul_zero,smul_eq_mul] using integral_comp_mul_left_Ioi' F 0 ha
  change a^σ * (∫ y, F y ∂vertical) = _
  rw [← he,← integral_const_mul,← integral_const_mul,moment,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have h : a^σ * a^(1-σ) = a := by rw [← Real.rpow_add ha,add_sub_cancel,Real.rpow_one]
  simp only [F,inv_mul_cancel_left₀ ha.ne',Real.mul_rpow ha.le (le_of_lt hy)]
  calc
    _ = (a^σ*a^(1-σ)) * a * (y^(1-σ) * (u y*v y)) := by ring
    _ = _ := by rw [h,sq]

def dilation (a : ℝ) (p : Height) : Height :=
  if ha : 0 < a then
    ⟨fun y => p.val (a*y),p.smooth.comp (contDiff_const.mul contDiff_id),
      p.compact.comp_homeomorph (Homeomorph.mulLeft₀ a ha.ne')⟩
  else p

theorem dilated (ha : 0 < a) (p : Height) : (dilation a p).val = fun y => p.val (a*y) := by
  simp only [dilation,dite_eq_left ha]

theorem change_height (ha : 0 < a) (p : Height) :
    deriv (dilation a p).val = fun y => a * deriv p.val (a*y) := by
  rw [dilated ha]
  funext y
  have hd : HasDerivAt (fun y : ℝ => a*y) a y := by
    simpa using (hasDerivAt_id' y).const_mul a
  exact ((p.diff _).comp y hd).deriv.trans (mul_comm _ _)

theorem multiply (σ c : ℝ) (u v : ℝ → ℝ) :
    moment σ (fun y => c*u y) (fun y => c*v y) = c^2 * moment σ u v := by
  unfold moment
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)

#print axioms scale_moment

end Column

end NonLocalLib.Application.E6Continue
