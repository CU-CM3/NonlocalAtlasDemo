module

public import NonLocalLib.Application.C9DirichletGamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Bessel kernel is a probability density with the section 2 transform
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {Ω : Set (Space n)}


/-- δ^(s/2-1) times δ^(-n/2) gives the power in the defining integral. -/
def density (s t : ℝ) (x : X) := gammaWeight s t * gauss t x

def g (s : ℝ) (x : X) := ∫ t in Ioi (0:ℝ), density s t x

theorem density_pos (hs : 0 < s) (ht : 0 < t) (x : X) :
    0 ≤ density s t x := by
  apply mul_nonneg (gammaWeight_pos hs ht).le
  unfold gauss amplitude heat
  positivity

theorem density_meas (n : ℕ) (s : ℝ) :
    Measurable (Function.uncurry (density (n:=n) s)) := by
  unfold Function.uncurry density gammaWeight gauss amplitude heat
  fun_prop

theorem density_int (n : ℕ) (hs : 0 < s) :
    Integrable (Function.uncurry (density (n:=n) s))
      ((volume.restrict (Ioi 0)).prod volume) := by
  apply (integrable_prod_iff (density_meas n s).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact (gauss_int n ht).const_mul (gammaWeight s t)
  apply (gammaWeight_int hs).congr
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  simp only [Function.uncurry,Real.norm_of_nonneg (density_pos hs ht (n:=n) _)]
  simp only [density,
    integral_const_mul,gauss_one n ht,mul_one]

theorem g_pos (hs : 0 < s) (x : X) : 0 ≤ g s x :=
  setIntegral_nonneg measurableSet_Ioi (fun _ ht => density_pos hs ht x)

theorem g_int (n : ℕ) (hs : 0 < s) : Integrable (g (n:=n) s) :=
  (density_int n hs).integral_prod_right

theorem g_meas (n : ℕ) (s : ℝ) : Measurable (g (n:=n) s) :=
  (density_meas n s).stronglyMeasurable.integral_prod_left.measurable

theorem g_one (n : ℕ) (hs : 0 < s) :
    (∫ x : Space n, g s x) = 1 := by
  unfold g
  rw [← integral_integral_swap (density_int n hs),← gammaWeight_one hs]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [density,integral_const_mul,gauss_one n ht,mul_one]

theorem g_symbol (hs : 0 < s) (ξ : X) :
    𝓕 (toC (g s)) ξ = bessel s ξ := by
  have hi : Integrable (fun p : ℝ × X => phase ξ p.2 * (density s p.1 p.2 : ℂ))
      ((volume.restrict (Ioi 0)).prod volume) := by
    refine (density_int n hs).norm.mono'
      (((phaseContinuous ξ).measurable.comp measurable_snd).mul
        (Complex.continuous_ofReal.measurable.comp (density_meas n s))).aestronglyMeasurable ?_
    filter_upwards with p
    simp only [norm_mul,phaseNorm,one_mul,Complex.norm_real,Function.uncurry,le_refl]
  rw [← phaseIntegral,bessel,← laplace_mask hs]
  simp only [toC,g,← integral_complex_ofReal,← integral_const_mul]
  rw [← integral_integral_swap hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [density,Complex.ofReal_mul,← mul_assoc,mul_comm _ (gammaWeight s t : ℂ)]
  simp only [mul_assoc,integral_const_mul]
  congr 1
  exact (phaseIntegral ξ (toC (gauss t))).trans (gauss_symbol n ht ξ)

end NonLocalLib.Application.C9.Dirichlet
