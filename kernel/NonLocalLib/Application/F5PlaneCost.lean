module

public import NonLocalLib.Application.F5PlanePolar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact homogeneity of the quadratic error
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}
local notation "vol" => (volume : Measure H)


def charge (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] (s : ℝ) :=
  ∫ z : H, localCost s 1 z

theorem charge_nonneg (s : ℝ) : 0 ≤ charge H s :=
  integral_nonneg (localCost_nonneg _ _)

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
theorem cost_smul (hr : 0 < r) (s : ℝ) (z : H) :
    localCost s r (r • z) = (r^2 * r^exponent H s) * localCost s 1 z := by
  have eq : r*‖z‖ < r ↔ ‖z‖ < 1 := mul_lt_iff_lt_one_right hr
  simp only [localCost,norm_smul,Real.norm_of_nonneg hr.le,eq]
  split
  · rw [Real.mul_rpow hr.le (norm_nonneg _)]
    ring
  rw [mul_zero]

theorem integral_cost (hr : 0 < r) (s : ℝ) :
    (∫ z : H, localCost s r z) = r^(1-s)*charge H s := by
  have h := (vol).integral_comp_smul_of_nonneg (localCost s r) r (hR:=hr.le)
  simp only [cost_smul hr,integral_const_mul,smul_eq_mul] at h
  calc
    _ = r^(Module.finrank ℝ H) * ((r^2*r^exponent H s) * charge H s) := by
      unfold charge
      rw [h,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    _ = _ := by
      rw [← mul_assoc,← Real.rpow_natCast,← Real.rpow_two,
        ← Real.rpow_add hr,← Real.rpow_add hr]
      unfold exponent
      congr 2
      ring

theorem cost_vanishes (hs : s < 1) :
    Tendsto (fun r => r^(1-s)*charge H s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (Real.continuous_rpow_const (by linarith : 0 ≤ 1-s)).tendsto (0:ℝ)
  simpa [Real.zero_rpow (by linarith : 1-s ≠ 0)] using
    (h.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))).mul_const (charge H s)

end NonLocalLib.Application.F5.Planar
