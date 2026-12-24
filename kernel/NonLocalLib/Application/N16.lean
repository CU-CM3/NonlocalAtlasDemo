module

public import NonLocalLib.Kernel.HalfLaplacian
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N16 · explicit data on the unit ball

The degree-zero Jacobi polynomial is one. At s = 1/2 the positive-part
power is the semicircle profile on each centered diameter. We evaluate
the principal value directly, including its normalization in (1.1).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology NonLocalLib.Kernel.HalfLaplacian
open scoped Real

namespace NonLocalLib.Application.N16

/-- Normalization C(n,s) in the integral definition. -/
def normalization (n : ℕ) (s : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * s) * s * Real.Gamma (s + (n : ℝ) / 2) /
    (π ^ ((n : ℝ) / 2) * Real.Gamma (1 - s))

/-- The multiplier in the polynomial-data formula. -/
def eigenvalue (n k : ℕ) (s : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * s) * Real.Gamma (1 + s + k) * Real.Gamma ((n : ℝ) / 2 + s + k) /
    (Nat.factorial k * Real.Gamma ((n : ℝ) / 2 + k))

theorem constants {n : ℕ} (hn : 0 < n) :
    normalization n (1 / 2) *
      ((n : ℝ) * (Real.sqrt π ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) * π / 2) =
    eigenvalue n 0 (1 / 2) := by
  have pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have half := half_pos pos
  have pp := Real.pi_pos
  have sqrt : 0 < Real.sqrt π := Real.sqrt_pos.mpr pp
  have gamma := Real.Gamma_pos_of_pos half
  have piPow := Real.rpow_pos_of_pos pp ((n : ℝ) / 2)
  have pow : Real.sqrt π ^ n = π ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul pp.le]
    congr 1
    ring
  rw [normalization, eigenvalue, pow, Real.Gamma_add_one half.ne',
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Nat.cast_zero, add_zero, add_zero, add_zero,
    Nat.factorial_zero, Nat.cast_one, one_mul, add_comm (1 : ℝ) (1 / 2),
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq,
    add_comm (1 / 2 : ℝ) ((n : ℝ) / 2)]
  field_simp
  rw [Real.sq_sqrt pp.le]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem area :
    (volume : Measure E).toSphere.real univ =
      (finrank ℝ E : ℝ) * (Real.sqrt π ^ finrank ℝ E /
        Real.Gamma ((finrank ℝ E : ℝ) / 2 + 1)) := by
  have pos : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr finrank_pos
  have hg := Real.Gamma_pos_of_pos (add_pos (half_pos pos) zero_lt_one)
  rw [Measure.toSphere_real_apply_univ, measureReal_def, InnerProductSpace.volume_ball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal
    (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hg.le)]

/-- Degree-zero input, with the exterior condition built into the weight. -/
def weight (s : ℝ) (x : E) : ℝ := (max (1 - ‖x‖ ^ 2) 0) ^ s

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] in
theorem weight_half : (weight (1 / 2) : E → ℝ) = profile := by
  ext x
  rw [weight, profile, NonLocalLib.Kernel.PrincipalValue.cap, ← Real.sqrt_eq_rpow]
  rcases le_total 0 (1 - ‖x‖ ^ 2) with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]

-- claim: N16-t6-1@1
/-- Theorem 6.1, p. 16. Prove the case s = 1/2 and k = 0 at every
interior point of every positive finite dimension. The limit uses spherical
exclusions in the full-space integral (1.1), including both exterior tails.
The gamma constants are evaluated in the paper's normalization. Other
orders and higher Jacobi polynomials remain open. -/
theorem degreeZero (x : E) (inside : ‖x‖ < 1) :
    Tendsto (fun ε => normalization (finrank ℝ E) (1 / 2) *
      ∫ y in {y : E | ε < ‖x - y‖},
        (weight (1 / 2) x - weight (1 / 2) y) / ‖x - y‖ ^ (finrank ℝ E + 1))
      (𝓝[>] 0) (𝓝 (eigenvalue (finrank ℝ E) 0 (1 / 2))) := by
  rw [weight_half]
  have lim := (principalValue volume inside).const_mul (normalization (finrank ℝ E) (1 / 2))
  rw [area, constants finrank_pos] at lim
  exact lim

#print axioms degreeZero

end NonLocalLib.Application.N16
