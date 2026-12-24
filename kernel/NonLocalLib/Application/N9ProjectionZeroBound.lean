module

public import NonLocalLib.Application.N9ProjectionZeroMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# N9 · Integrating the sine series bounds

Du and Tian, arXiv:1805.08261v2 (2019), (3.9), Remark 6 and Figure 3.1, pp. 6–9.
https://arxiv.org/pdf/1805.08261v2

An even positive number of sine terms gives a lower bound and an odd
number an upper bound on the first quadrant. Both are integrated
against the nonnegative radial and angular weights of equation (3.9).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N9.LocalLimit.WeakKernels
open MeasureTheory Set Real Filter Topology NonLocalLib.Application.N9.FixedHorizon

variable {d : ℕ} {a β t : ℝ}


def poly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (-1:ℝ)^i * x^(2*i+1) / Nat.factorial (2*i+1)

def coeff (a s : ℝ) (i : ℕ) : ℝ :=
  (-1:ℝ)^i * s^(2*i+1) / Nat.factorial (2*i+1) * (1 / (a+(2*i+1:ℕ)+1))

def polyMean (n : ℕ) (a s : ℝ) : ℝ := ∑ i ∈ Finset.range n, coeff a s i

def evaluated (n d : ℕ) (a t : ℝ) : ℝ :=
  angular d * ∑ i ∈ Finset.range n, coeff a t i * theta d i

lemma poly_continuous (n : ℕ) : Continuous (poly n) := by
  unfold poly
  fun_prop

lemma polyMean_continuous (n : ℕ) (a : ℝ) : Continuous (polyMean n a) := by
  unfold polyMean coeff
  fun_prop

lemma integrate_radial (ha : 0 ≤ a) (n : ℕ) (s : ℝ) :
    (∫ r in Icc (0:ℝ) 1, r^a * poly n (s*r)) = polyMean n a s := by
  simp only [poly, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl ?_
    intro i _
    let c := (-1:ℝ)^i * s^(2*i+1) / Nat.factorial (2*i+1)
    have he (r : ℝ) : r^a * ((-1:ℝ)^i * (s*r)^(2*i+1) / Nat.factorial (2*i+1)) =
        c * (r^a * r^(2*i+1)) := by
      unfold c
      rw [mul_pow]
      ring
    simp only [he,integral_const_mul,radial_moment ha]
    rfl
  · intro i _
    exact ((continuous_rpow_const ha).mul (by fun_prop)).continuousOn.integrableOn_compact
      isCompact_Icc

lemma integrate_poly (n d : ℕ) (a t : ℝ) :
    integrateAngle d (fun φ => cos φ * polyMean n a (t*cos φ)) = evaluated n d a t := by
  simp only [integrateAngle,polyMean,Finset.mul_sum]
  rw [integral_finsetSum]
  · refine congrArg (angular d * ·) (Finset.sum_congr rfl ?_)
    intro i _
    have he (φ : ℝ) : weight d φ * (cos φ * coeff a (t*cos φ) i) =
        coeff a t i * (weight d φ * cos φ^(2*i+2)) := by
      unfold coeff
      rw [mul_pow]
      ring
    simp only [he, integral_const_mul]
    rfl
  · intro i _
    exact integrable_angle (by unfold coeff; fun_prop) _

lemma ray_integrable (ha : 0 ≤ a) (f : ℝ → ℝ) (hf : Continuous f) (s : ℝ) :
    IntegrableOn (fun r : ℝ => r^a * f (s*r)) (Icc 0 1) volume :=
  ((continuous_rpow_const ha).mul
    (hf.comp (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact isCompact_Icc

lemma poly_zero (n : ℕ) : poly n 0 = 0 := by simp [poly]

lemma lower (ha : 0 ≤ a) (ht : 0 ≤ t) (d : ℕ) :
    evaluated 2 d a t ≤ symbol d a t := by
  rw [← integrate_poly, symbol]
  apply integrateAngle_mono
    (continuous_cos.mul ((polyMean_continuous 2 a).comp (continuous_const.mul continuous_cos)))
    (continuous_cos.mul ((radial_continuous ha).comp (continuous_const.mul continuous_cos)))
  intro φ hφ
  have hφ' := (angle_nonneg hφ).1
  apply mul_le_mul_of_nonneg_left _ hφ'
  dsimp only [Function.comp_apply,Pi.mul_apply]
  rw [← integrate_radial ha]
  apply setIntegral_mono_on (ray_integrable ha _ (poly_continuous 2) _)
    (ray_integrable ha _ continuous_sin _) measurableSet_Icc
  intro r hr
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hr.1 a)
  rcases (mul_nonneg (mul_nonneg ht hφ') hr.1).eq_or_lt with hz | hp
  · rw [← hz,poly_zero,sin_zero]
  · exact (sum_lt_sin_of_pos (n := 2) hp (by decide) (by decide)).le

lemma upper (ha : 0 ≤ a) (ht : 0 ≤ t) (d : ℕ) (n : ℕ) (hn : Odd n) :
    symbol d a t ≤ evaluated n d a t := by
  rw [← integrate_poly, symbol]
  apply integrateAngle_mono
    (continuous_cos.mul ((radial_continuous ha).comp (continuous_const.mul continuous_cos)))
    (continuous_cos.mul ((polyMean_continuous n a).comp (continuous_const.mul continuous_cos)))
  intro φ hφ
  have hφ' := (angle_nonneg hφ).1
  apply mul_le_mul_of_nonneg_left _ hφ'
  dsimp only [Function.comp_apply,Pi.mul_apply]
  rw [← integrate_radial ha]
  apply setIntegral_mono_on (ray_integrable ha _ continuous_sin _)
    (ray_integrable ha _ (poly_continuous n) _) measurableSet_Icc
  intro r hr
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hr.1 a)
  rcases (mul_nonneg (mul_nonneg ht hφ') hr.1).eq_or_lt with hz | hp
  · rw [← hz,poly_zero,sin_zero]
  · exact (sin_lt_sum_of_pos hp hn).le

#print axioms lower
#print axioms upper

end NonLocalLib.Application.N9.LocalLimit.WeakKernels
