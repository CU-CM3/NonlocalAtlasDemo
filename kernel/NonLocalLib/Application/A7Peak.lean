module

public import NonLocalLib.Application.A7FifthCriterion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Exact uniform error for a prescribed profile coefficient

The limiting multiplier is nonnegative. Its inverse transform has its
maximum modulus at the origin, so a wrong coefficient leaves a computable
error even when the data have both signs.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Fifth

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Kernel.Convolution
open Real Module
open scoped FourierTransform ComplexConjugate

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {J : X → ℝ} {a A t : ℝ}

theorem peak (a A : ℝ) (x : X) :
    ‖attractor a A x‖ ≤ ‖attractor a A (0:X)‖ := by
  let f := multiplier (X:=X) a (coefficientInCycles a A)
  have h0 : 𝓕⁻ f (0:X) = ((∫ ξ, ‖f ξ‖ : ℝ) : ℂ) := by
    rw [Real.fourierInv_eq]
    simp [f,multiplier,integral_complex_ofReal,-Complex.ofReal_exp]
  change ‖𝓕⁻ f x‖ ≤ ‖𝓕⁻ f 0‖
  rw [h0,Complex.norm_real,Real.norm_of_nonneg
    (integral_nonneg fun _ => norm_nonneg _),Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm _ _

theorem profile_distance {u : State X} {m : ℝ} (hp : Asymptotic J a A u m) (k : ℝ) :
    Tendsto (fun t => ⨆ x : X, ‖rescaled J a u t x - (k:ℂ) * attractor a A x‖) atTop
      (𝓝 (|m-k| * ‖attractor a A (0:X)‖)) := by
  let E (t : ℝ) (x : X) := ‖rescaled J a u t x - (k:ℂ) * attractor a A x‖
  let B := |m-k| * ‖attractor a A (0:X)‖
  have he (x : X) : ‖(m:ℂ) * attractor a A x - (k:ℂ) * attractor a A x‖ =
      |m-k| * ‖attractor a A x‖ := by
    rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hlim : Tendsto (fun t => E t 0) atTop (𝓝 B) := by
    unfold B
    rw [← he]
    exact ((hp.tendsto_at 0).sub_const _).norm
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hp (ε/2) (half_pos hε),
    hlim.eventually (lt_mem_nhds (show B - ε < B by linarith only [hε]))] with t ht ht'
  have hb (x : X) : E t x ≤ B + ε/2 := by
    have hl := ht x
    rw [dist_comm,dist_eq_norm] at hl
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((m:ℂ) * attractor a A x) _).trans ?_
    rw [he,add_comm B]
    exact add_le_add hl.le (mul_le_mul_of_nonneg_left (peak a A x) (abs_nonneg _))
  have hm : BddAbove (range (E t)) := ⟨B+ε/2,by rintro _ ⟨x,rfl⟩; exact hb x⟩
  change dist (⨆ x, E t x) B < ε
  rw [Real.dist_eq,abs_lt]
  constructor
  · linarith only [ht',le_ciSup hm (0:X)]
  linarith only [ciSup_le hb,hε]

end NonLocalLib.Application.A7.Fifth
