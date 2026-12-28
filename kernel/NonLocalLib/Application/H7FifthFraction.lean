module

public import NonLocalLib.Application.H7FifthDenominator
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Integrability and derivative bounds for the complex Stieltjes integrand
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open Real Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
variable {α τ t s r p : ℝ} {x y z : ℂ} {μ : Measure ℝ}

def fraction (α : ℝ) (x : ℂ) (s : ℝ) : ℂ := ((s^(α-1):ℝ):ℂ)/(x+(s:ℂ))

def derivativeTerm (α : ℝ) (x : ℂ) (s : ℝ) := -fraction α x s / (x+(s:ℂ))

theorem fraction_meas (α : ℝ) (x : ℂ) : Measurable (fraction α x) :=
  (Complex.measurable_ofReal.comp (measurable_id.pow_const (α-1))).div
    (measurable_const.add Complex.measurable_ofReal)

theorem derivative_meas (α : ℝ) (x : ℂ) : Measurable (derivativeTerm α x) :=
  (fraction_meas α x).neg.div (measurable_const.add Complex.measurable_ofReal)

theorem fraction_bound (hc : 0 < p) (hs : 0 < s) (h : 1+s ≤ p*‖x+(s:ℂ)‖) (α : ℝ) :
    ‖fraction α x s‖ ≤ p*(s^(α-1)/(1+s)) := by
  have hn := denom_pos hc hs h
  rw [fraction,norm_div,Complex.norm_of_nonneg (Real.rpow_nonneg hs.le _),
    ← mul_div_assoc]
  apply (div_le_div_iff₀ hn (by linarith : 0 < 1+s)).mpr
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hs.le (α-1))

theorem derivative_bound (hc : 0 < p) (hs : 0 < s) (h : 1+s ≤ p*‖x+(s:ℂ)‖) (α : ℝ) :
    ‖derivativeTerm α x s‖ ≤ p^2*(s^(α-1)/(1+s)) := by
  have hn := denom_pos hc hs h
  have hm : 1/‖x+(s:ℂ)‖ ≤ p := (div_le_iff₀ hn).mpr (by linarith)
  rw [derivativeTerm,norm_div,norm_neg,div_eq_mul_one_div]
  exact (mul_le_mul (fraction_bound hc hs h α) hm (by positivity) (by positivity)).trans_eq
    (by ring)

theorem fraction_integrable (ha : 0 < α) (ha' : α < 1) (hx : x ∈ Complex.slitPlane) :
    Integrable (fraction α x) positiveLine := by
  obtain ⟨c,hc,D,hD,h⟩ := local_separation hx
  apply ((stieltjes_integrable_real ha ha' zero_lt_one).const_mul c).mono'
    (fraction_meas α x).aestronglyMeasurable
  exact positive_ae.mono fun s hs => fraction_bound hc hs (h x (mem_of_mem_nhds hD) s hs.le) _

theorem fraction_deriv (h : x+(s:ℂ) ≠ 0) (α : ℝ) :
    HasDerivAt (fun z => fraction α z s) (derivativeTerm α x s) x := by
  convert (hasDerivAt_const x ((s^(α-1):ℝ):ℂ)).div
    ((hasDerivAt_id' x).add_const (s:ℂ)) h using 1
  · rfl
  unfold derivativeTerm fraction
  field_simp
  ring

#print axioms fraction_integrable
#print axioms fraction_deriv

end NonLocalLib.Application.H7.Fifth
