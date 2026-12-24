module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic errors of affine and diagonal estimators

No independence is required. A scalar diagonal optimum is defined even
when both the signal and the variance vanish. The affine formula separates
the error in centering from the error in the slope.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.LeastSquares
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}

def loss (μ : Measure Ω) (X Y : Ω → ℝ) (a b : ℝ) :=
  ∫ ω, (Y ω - (a + b * X ω))^2 ∂μ

theorem square (h : MemLp X 2 μ) (a : ℝ) :
    (∫ ω, (X ω - a)^2 ∂μ) = Var[X; μ] + (μ[X] - a)^2 := by
  have hm : MemLp (fun ω => X ω - a) 2 μ := h.sub (memLp_const a)
  have he := variance_eq_sub hm
  rw [variance_sub_const h.aestronglyMeasurable,
    integral_sub (h.integrable one_le_two) (integrable_const a)] at he
  simp only [Pi.pow_apply, integral_const, probReal_univ, one_smul] at he
  exact (eq_sub_iff_add_eq.mp he).symm

theorem formula (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (a b : ℝ) :
    loss μ X Y a b = Var[Y; μ] - 2*b*cov[X,Y;μ] + b^2*Var[X;μ] +
      (μ[Y] - b*μ[X] - a)^2 := by
  have hb : MemLp (fun ω => b * X ω) 2 μ := hx.const_mul b
  have h := square (hy.sub hb) a
  simp only [Pi.sub_apply] at h
  rw [variance_sub hy hb, covariance_comm, covariance_const_mul_left, variance_const_mul,
    integral_sub (hy.integrable one_le_two) (hb.integrable one_le_two), integral_const_mul] at h
  unfold loss
  simp_rw [add_comm a, ← sub_sub]
  rw [h]
  ring

theorem affine (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (hv : 0 < Var[X;μ]) (a b : ℝ) :
    let t := cov[X,Y;μ] / Var[X;μ]
    loss μ X Y a b = loss μ X Y (μ[Y] - t * μ[X]) t +
      (μ[Y] - b * μ[X] - a)^2 + Var[X;μ] * (b - t)^2 := by
  dsimp only
  rw [formula hx hy, formula hx hy]
  field_simp
  ring

/-- Risk in a single noisy coordinate. -/
theorem component (hx : MemLp X 2 μ) (h0 : μ[X] = 0) (u b : ℝ) :
    (∫ ω, (u - b * (u + X ω))^2 ∂μ) = u^2 * (1-b)^2 + Var[X;μ] * b^2 := by
  have hb : MemLp (fun ω => b * X ω) 2 μ := hx.const_mul b
  have h := square hb (u - b * u)
  rw [variance_const_mul, integral_const_mul, h0] at h
  calc
    _ = ∫ ω, (b * X ω - (u - b * u))^2 ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun _ => by ring
    _ = _ := by rw [h]; ring

def gain (u v : ℝ) := u^2 / (u^2 + v)

theorem excess (u v b : ℝ) (hv : 0 ≤ v) :
    u^2 * (1 - b)^2 + v * b^2 =
      u^2 * v / (u^2 + v) + (u^2 + v) * (b - gain u v)^2 := by
  by_cases hz : u^2 + v = 0
  · have hu : u^2 = 0 := by linarith [sq_nonneg u]
    have h : v = 0 := by linarith
    simp [gain, hu, h]
  · unfold gain
    field_simp
    ring

end NonLocalLib.Kernel.LeastSquares
