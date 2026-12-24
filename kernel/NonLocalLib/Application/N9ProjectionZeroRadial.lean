module

public import NonLocalLib.Application.N9ProjectionScale
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# N9 · Radial integral for weak kernels

Du and Tian, arXiv:1805.08261v2 (2019), (3.9), Remark 6 and Figure 3.1, pp. 6–9.
https://arxiv.org/pdf/1805.08261v2

The profiles in the figure lie outside Assumption 5. We retain the actual
radial weight and the angular factors when testing the multiplier.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N9.LocalLimit.WeakKernels
open MeasureTheory Set Real Filter Topology NonLocalLib.Application.N9.FixedHorizon

variable {d : ℕ} {a β t : ℝ}


def powerProfile (d : ℕ) (β r : ℝ) := 1 / r ^ ((d : ℝ) + β)

lemma jacobian (hd : 1 ≤ d) (β : ℝ) :
    radial d (powerProfile d β) = (Ioo 0 1).indicator (fun r : ℝ => r ^ (-1-β)) := by
  funext r
  by_cases hr : r ∈ Ioo (0 : ℝ) 1
  · rw [radial, ite_eq_left hr, indicator_of_mem hr, powerProfile]
    rw [← Real.rpow_natCast, mul_one_div, ← Real.rpow_sub hr.1]
    rw [Nat.cast_sub hd, Nat.cast_one]
    congr 1
    ring
  · rw [radial, ite_eq_right hr, indicator_of_notMem hr]

def radialSine (a s : ℝ) := ∫ r in Icc (0:ℝ) 1, r ^ a * sin (s*r)

lemma sine_formula (hd : 1 ≤ d) (β s : ℝ) :
    sineTransform (radial d (powerProfile d β)) s = radialSine (-1-β) s := by
  have he : wave (radial d (powerProfile d β)) s =
      (Ioo 0 1).indicator (fun r : ℝ => r ^ (-1-β) * sin (s*r)) := by
    rw [jacobian hd]
    funext r
    by_cases hr : r ∈ Ioo (0 : ℝ) 1
    · simp only [wave, indicator_of_mem hr]
    · simp only [wave, indicator_of_notMem hr, zero_mul]
  rw [sineTransform, he, integral_indicator measurableSet_Ioo, radialSine]
  exact integral_Icc_eq_integral_Ioo.symm

lemma radial_continuous (ha : 0 ≤ a) : Continuous (radialSine a) := by
  have hr := continuous_rpow_const ha
  refine continuous_of_dominated
    (F := fun s r => r ^ a * sin (s*r))
    (fun s => (hr.mul (continuous_sin.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
    ?_ (hr.continuousOn.integrableOn_compact (isCompact_Icc (a := (0:ℝ)) (b := 1))) ?_
  · intro s
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr'
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg hr'.1 a)]
    exact mul_le_of_le_one_right (rpow_nonneg hr'.1 _) (abs_sin_le_one _)
  · exact Eventually.of_forall fun _ => by fun_prop

lemma radial_bound (ha : 0 ≤ a) (s : ℝ) :
    |radialSine a s| ≤ ∫ r in Icc (0:ℝ) 1, r ^ a := by
  have hr := continuous_rpow_const ha
  have hf : Continuous (fun r : ℝ => r^a * sin (s*r)) := hr.mul (by fun_prop)
  refine abs_integral_le_integral_abs.trans ?_
  exact setIntegral_mono_on (hf.abs.continuousOn.integrableOn_compact isCompact_Icc)
    (hr.continuousOn.integrableOn_compact isCompact_Icc)
    measurableSet_Icc (fun r hr' => by
      rw [abs_mul, abs_of_nonneg (rpow_nonneg hr'.1 a)]
      exact mul_le_of_le_one_right (rpow_nonneg hr'.1 _) (abs_sin_le_one _))

def symbol (d : ℕ) (a t : ℝ) :=
  integrateAngle d (fun φ => cos φ * radialSine a (t * cos φ))

lemma symbol_formula (hd : 1 ≤ d) (β t : ℝ) :
    gradient d (powerProfile d β) 1 t = symbol d (-1-β) t := by
  simp only [gradient,unitGrad,symbol,one_mul,div_one,sine_formula hd]

lemma symbol_continuous (d : ℕ) (ha : 0 ≤ a) : Continuous (symbol d a) := by
  have hr := radial_continuous ha
  let C := ∫ r in Icc (0:ℝ) 1, r ^ a
  have hc : Continuous (fun φ => |weight d φ * cos φ| * C) :=
    ((weight_continuous d).mul continuous_cos).abs.mul continuous_const
  have hf (t : ℝ) : Continuous (fun φ => weight d φ * (cos φ * radialSine a (t * cos φ))) :=
    (weight_continuous d).mul (continuous_cos.mul
      (hr.comp (continuous_const.mul continuous_cos)))
  refine continuous_const.mul (continuous_of_dominated
    (F := fun t φ => weight d φ * (cos φ * radialSine a (t * cos φ)))
    (fun t => (hf t).aestronglyMeasurable)
    ?_ (hc.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := π/2))) ?_)
  · intro t
    exact Eventually.of_forall fun φ => by
      rw [Real.norm_eq_abs, ← mul_assoc,abs_mul]
      exact mul_le_mul_of_nonneg_left (radial_bound ha _) (abs_nonneg _)
  · exact Eventually.of_forall fun _ =>
      continuous_const.mul (continuous_const.mul (hr.comp (continuous_id.mul continuous_const)))

#print axioms symbol_formula
#print axioms symbol_continuous

end NonLocalLib.Application.N9.LocalLimit.WeakKernels
