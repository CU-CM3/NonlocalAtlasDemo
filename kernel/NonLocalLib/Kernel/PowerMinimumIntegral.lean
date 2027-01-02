module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Topology
public import NonLocalLib.Kernel.PowerMinimumGap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The integral realization of the Lp cost
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {p x y ε C : ℝ}

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

abbrev Values (μ : Measure Y) (p : ℝ) := Lp ℝ (ENNReal.ofReal p) μ

theorem power_mem {E : Type*} [NormedAddCommGroup E] (hp : 0 < p)
    (f : Lp E (ENNReal.ofReal p) μ) : Integrable (fun x => ‖f x‖^p) μ := by
  simpa only [ENNReal.toReal_ofReal hp.le] using (Lp.memLp f).integrable_norm_rpow
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

theorem power_eq {E : Type*} [NormedAddCommGroup E] (hp : 0 < p)
    (f : Lp E (ENNReal.ofReal p) μ) : (∫ x, ‖f x‖^p ∂μ) = ‖f‖^p := by
  rw [Lp.norm_def,(Lp.memLp f).eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp.le]
  have h : 0 ≤ ∫ x, ‖f x‖^p ∂μ := integral_nonneg fun _ => by positivity
  rw [ENNReal.toReal_ofReal (by positivity),Real.rpow_inv_rpow h hp.ne']

def center (u v : Values μ p) := (1/2:ℝ) • u + (1/2:ℝ) • v

theorem center_ae (u v : Values μ p) :
    ∀ᵐ t ∂μ, center u v t = (u t+v t)/2 := by
  filter_upwards [Lp.coeFn_add ((1/2:ℝ) • u) ((1/2:ℝ) • v),
    Lp.coeFn_smul (1/2:ℝ) u,Lp.coeFn_smul (1/2:ℝ) v] with t h₁ h₂ h₃
  rw [center,h₁,Pi.add_apply,h₂,h₃,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

end NonLocalLib.Kernel.PowerMinimum
