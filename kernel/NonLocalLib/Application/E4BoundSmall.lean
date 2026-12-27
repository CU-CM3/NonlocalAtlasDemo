module

public import NonLocalLib.Application.E4BoundTruncate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · A support estimate with a prescribed radius and local energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


/-- Half the volume of the ball used for the anchored inequality. -/
def capacity (μ : Measure E) (R : ℝ) := unitVol μ * R^(dim E) / 2

def rowFactor (μ : Measure E) := 2 / (unitVol μ * 1)

omit [BorelSpace E] in
theorem capacity_pos (μ : Measure E) [μ.IsAddHaarMeasure] (hR : 0 < R) :
    0 < capacity μ R := by
  have := unit_pos μ
  unfold capacity
  positivity

omit [BorelSpace E] in
theorem rowFactor_pos (μ : Measure E) [μ.IsAddHaarMeasure] : 0 < rowFactor μ := by
  have := unit_pos μ
  unfold rowFactor
  positivity

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem contract_exc (hp : 0 < p) (v : E → ℝ) (t a : ℝ) (z : E × E) :
    density p a (excess t v) z ≤ density p a v z := by
  apply mul_le_mul_of_nonneg_left _ (rad_nn _ _)
  apply rpow_le_rpow (abs_nonneg _) _ hp.le
  unfold excess
  rw [abs_le]
  have he := neg_le_abs (v z.1-v z.2)
  have he' := le_abs_self (v z.1-v z.2)
  simp only [max_def]
  split_ifs <;> constructor <;> linarith [abs_nonneg (v z.1 - v z.2)]

theorem level_moment [IsFiniteMeasure (μ.restrict B)]
    (hp : 0 < p) (hs : 0 < σ) (hR : 0 < R)
    (hv : Measurable v) (hi : Integrable (pth p v) (μ.restrict B))
    (hJ : Integrable (density p (dim E+σ) v) ((μ.restrict B).prod (μ.restrict B)))
    (ht : 0 ≤ t) (hgap : ∀ x, v x ≠ 0 → closedBall x R ⊆ B)
    (hm : count (μ.restrict B) v t ≤ capacity μ R) :
    (∫ x in B, pth p (excess t v) x ∂μ) ≤
      R^σ * (rowFactor μ * ∫ z, density p (dim E+σ) v z ∂(μ.restrict B).prod (μ.restrict B)) := by
  let ν := μ.restrict B
  let J := density p (dim E+σ) v
  let A := upper v t
  let m := count ν v t
  have h₀ := capacity_pos μ hR
  have hn (z : E × E) : 0 ≤ J z := mul_nonneg (rad_nn _ _) (rpow_nonneg (abs_nonneg _) _)
  have hp' := rowFactor_pos μ
  rcases (count_nn ν v t).eq_or_lt with hz|hz
  · have he : ∀ᵐ x ∂ν, v x ≤ t := by
      rw [ae_iff]
      simpa only [not_le,A,upper] using ((measureReal_eq_zero_iff (measure_ne_top ν A)).mp hz.symm : ν A = 0)
    have hf : (pth p (excess t v)) =ᵐ[ν] 0 := by
      filter_upwards [he] with x hx
      simp [pth,exc_zero hx,Real.zero_rpow hp.ne']
    rw [integral_congr_ae hf]
    simp only [Pi.zero_apply,integral_zero]
    exact mul_nonneg (by positivity) (mul_nonneg hp'.le (integral_nonneg hn))
  let w : E → ℝ := A.indicator fun _ => 1
  let h := m / capacity μ R
  have hh : 0 < h := div_pos hz h₀
  have hw : Integrable w ν := (integrable_const _).indicator (upper_meas hv _)
  have hn' (x : E) : 0 ≤ w x := indicator_nonneg (fun _ _ => zero_le_one) _
  have he : 2 * (∫ y in B, w y ∂μ) = unitVol μ * R^(dim E) * h := by
    have h₁ : (∫ y, w y ∂ν) = m := by
      unfold w
      rw [integral_indicator (upper_meas hv _), setIntegral_const,smul_eq_mul,mul_one]
      rfl
    rw [h₁,show unitVol μ * R^(dim E) = 2*capacity μ R by unfold capacity;ring]
    unfold h
    field_simp
  have hz' (x : E) (hx : w x < h) : excess t v x = 0 := by
    by_contra ht'
    have he' : w x = 1 := indicator_of_mem (show x ∈ A from exc_lt ht') _
    exact (hx.trans_le ((div_le_one h₀).mpr hm)).ne he'
  rw [integral_prod _ hJ,← integral_const_mul,← integral_const_mul]
  apply integral_mono_ae (exc_int hp hv hi ht)
    ((hJ.integral_prod_left.const_mul _).const_mul _)
  filter_upwards [hJ.prod_right_ae] with x hx
  by_cases hx' : excess t v x = 0
  · rw [pth,hx',abs_zero,zero_rpow hp.ne']
    exact mul_nonneg (by positivity) (mul_nonneg hp'.le (integral_nonneg fun _ => hn _))
  exact row_small hs hR hh one_pos x hx' (hgap x (ht.trans_lt (exc_lt hx')).ne')
    hn' hz' hn (Eventually.of_forall fun y => by
      rw [one_mul]
      exact contract_exc hp v t _ (x,y)) hw hx he

end NonLocalLib.Application.E4.Bound
