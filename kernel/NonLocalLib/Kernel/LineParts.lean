module
public import NonLocalLib.Kernel.LinePrimitive
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integration by parts for an arbitrary integrable density on a line
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {μ ν : Measure ℝ} {w f g : ℝ → ℝ} {a b t : ℝ}

variable [SFinite μ]

theorem half_pair (hf : Integrable f μ) (hg : Integrable g volume) :
    Integrable (fun x => cumulative μ f x * g x) volume ∧
    (∫ x, cumulative μ f x * g x) = ∫ y, (f y * ∫ x in Ioi y, g x) ∂μ := by
  let K (y x : ℝ) := if y < x then f y * g x else 0
  have hk : Integrable (Function.uncurry K) (μ.prod volume) := by
    have h := (hf.mul_prod hg).indicator (measurableSet_lt measurable_fst measurable_snd)
    refine h.congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x.1 < x.2 <;> simp [Function.uncurry,K,Set.indicator,hx]
  have h1 (x : ℝ) : (∫ y, K y x ∂μ) = cumulative μ f x * g x := by
    rw [cumulative,← integral_indicator measurableSet_Iio,← integral_mul_const]
    congr 1
    ext y
    by_cases hy : y < x <;> simp [K,indicator,hy]
  have h2 (y : ℝ) : (∫ x, K y x) = f y * ∫ x in Ioi y, g x := by
    rw [← integral_indicator measurableSet_Ioi,← integral_const_mul]
    congr 1
    ext x
    by_cases hy : y < x <;> simp [K,indicator,hy]
  constructor
  · simp_rw [← h1]
    exact hk.integral_prod_right
  simp_rw [← h1,← h2]
  exact (integral_integral_swap hk).symm

theorem cumulative_integrable (hf : Integrable f μ) (a b : ℝ) :
    IntegrableOn (cumulative μ f) (Ioo a b) := by
  have hg : Integrable ((Ioo a b).indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const measure_Ioo_lt_top.ne)
  have hh := (half_pair hf hg).1
  rw [← integrable_indicator_iff measurableSet_Ioo]
  refine hh.congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioo a b <;> simp [indicator,hx]

theorem test_deriv {A : Set ℝ} (q : Test A) : deriv q.φ = q.d :=
  funext fun x => (q.deriv x).deriv

theorem parts (hf : Integrable f μ) (q : Test (Icc a b)) :
    (∫ x, cumulative μ f x * q.d x) = -(∫ y, f y * q.φ y ∂μ) := by
  have hi := q.continuous.integrable_of_hasCompactSupport (μ:=volume)
    ((test_deriv q) ▸ q.compact.deriv : HasCompactSupport q.d)
  rw [(half_pair hf hi).2,← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  have ht : Tendsto q.φ atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    exact (eventually_gt_atTop b).mono fun x hx => (q.zero (fun h => hx.not_ge h.2)).symm
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => q.deriv x) hi.integrableOn ht,
    zero_sub,mul_neg]

#print axioms half_pair
#print axioms cumulative_integrable
#print axioms test_deriv
#print axioms parts

end NonLocalLib.Kernel.Slicing
