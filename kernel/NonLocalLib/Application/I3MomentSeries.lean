module

public import NonLocalLib.Application.I3MomentCharacteristic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recover the oscillatory test from bounded scalar moments
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I3.Moment
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace FourierTransform
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t : ℝ} {k : ℕ}
local notation "X" => Space n

variable {u g : Space n → ℝ} {w f : Space n → ℂ}
variable {x y v c : Space n} {Ω : Set (Space n)}

def piece (u g : X → ℝ) (k : ℕ) (y : X) :=
  (u y : ℂ) * ((↑(g y)*Complex.I)^k / (k.factorial:ℂ))

theorem piece_bound (h : ∀ y, u y ≠ 0 → |g y| ≤ B) (k : ℕ) (y : X) :
    ‖piece u g k y‖ ≤ |u y| * (B^k / (k.factorial:ℝ)) := by
  by_cases hz : u y = 0
  · simp [piece,hz]
  rw [piece,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_div,norm_pow,norm_mul,
    Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (h y hz) _) (by positivity)) (abs_nonneg _)

theorem piece_integral (k : ℕ) (h : (∫ y, u y * (g y)^k) = 0) :
    (∫ y, piece u g k y) = 0 := by
  have he (y : X) : piece u g k y =
      (↑(u y*(g y)^k):ℂ) * (Complex.I^k / (k.factorial:ℂ)) := by
    simp only [piece,Complex.ofReal_mul,Complex.ofReal_pow,mul_pow]
    ring
  simp_rw [he,integral_mul_const,integral_complex_ofReal,h,Complex.ofReal_zero,zero_mul]

theorem exponential_zero (hu : Integrable u) (hg : Measurable g)
    (hb : ∀ y, u y ≠ 0 → |g y| ≤ B)
    (h : ∀ k : ℕ, (∫ y, u y * (g y)^k) = 0) :
    (∫ y, (u y:ℂ) * Complex.exp (↑(g y)*Complex.I)) = 0 := by
  have he := NormedSpace.expSeries_div_hasSum_exp B
  let bound := fun k : ℕ => fun y => |u y| * (B^k / (k.factorial:ℝ))
  have hi : Integrable (fun y => ∑' k, bound k y) := by
    have hh (y : X) : ∑' k, bound k y = |u y| * NormedSpace.exp B :=
      (he.mul_left _).tsum_eq
    simp_rw [hh]
    exact hu.abs.mul_const _
  have hm (k : ℕ) : AEStronglyMeasurable (piece u g k) volume :=
    (hu.ofReal (𝕜:=ℂ)).1.mul (show Measurable (fun y =>
      ((↑(g y):ℂ) * Complex.I)^k / (k.factorial:ℂ)) by fun_prop).aestronglyMeasurable
  have hl (y : X) : HasSum (fun k => piece u g k y)
      ((u y:ℂ) * Complex.exp (↑(g y)*Complex.I)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp ((g y : ℂ)*Complex.I)).mul_left (u y:ℂ)
  have hs := hasSum_integral_of_dominated_convergence (f:=fun y =>
    (u y:ℂ) * Complex.exp (↑(g y)*Complex.I)) bound hm
    (fun k => ae_of_all _ (piece_bound hb k))
    (ae_of_all _ fun y => (he.mul_left |u y|).summable) hi (ae_of_all _ hl)
  simp_rw [fun k => piece_integral k (h k)] at hs
  exact hs.unique hasSum_zero

end NonLocalLib.Application.I3.Moment
