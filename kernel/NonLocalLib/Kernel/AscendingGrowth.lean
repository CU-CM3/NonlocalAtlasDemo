module

public import NonLocalLib.Kernel.BochnerPath
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Distance is nondecreasing for trajectories of monotone laws
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Ascending

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u v : ℝ → H} {T a b h : ℝ}

omit [CompleteSpace H] in
theorem expand (ha : a ≤ b) (hu : AbsolutelyContinuousOnInterval u a b)
    (hd : ∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt u (v t) t ∧ 0 ≤ ⟪u t,v t⟫) :
    ‖u a‖ ≤ ‖u b‖ := by
  have hc : AbsolutelyContinuousOnInterval (fun t => ‖u t‖) a b :=
    LipschitzWith.id.norm.comp_absolutelyContinuousOnInterval hu
  have hr : AbsolutelyContinuousOnInterval (fun t => ‖u t‖^2) a b := by
    simp only [sq]
    exact hc.mul hc
  have hδ : 0 ≤ ∫ t in a..b, deriv (fun s => ‖u s‖^2) t := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict ha
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hd] with t ht h
    rw [Pi.zero_apply,(ht h).1.norm_sq.deriv]
    exact mul_nonneg (by norm_num) (ht h).2
  rw [hr.integral_deriv_eq_sub] at hδ
  exact le_of_sq_le_sq (sub_nonneg.mp hδ) (norm_nonneg _)

def Ordered (S : Set ℝ) (u v : ℝ → H) :=
  ∀ x ∈ S, ∀ y ∈ S, 0 ≤ ⟪u x-u y,v x-v y⟫

end NonLocalLib.Kernel.Ascending
