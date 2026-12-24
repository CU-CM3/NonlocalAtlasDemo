module

public import NonLocalLib.Application.N19High
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Vertical second derivatives integrated on the whole cylinder. -/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N19.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {b : HilbertBasis ℕ ℝ H}

open NonLocalLib.Kernel.Extension Real

variable {s k y β δ : ℝ} {e : ℕ → ℝ} {U : ℝ → H} {f : H}

def decay (δ k t : ℝ) := t^(δ-1) * exp (-k*t)
def moment (δ k : ℝ) := ∫ t in Ioi 0, decay δ k t

lemma converges (hd : 0 < δ) (hk : 0 < k) : IntegrableOn (decay δ k) (Ioi 0) := by
  unfold decay
  simpa only [Real.rpow_one] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < δ-1) one_pos hk

lemma high (hs : s ∈ Ioo (0:ℝ) 1) (he : ∀ n, 0 < e n) (hu : Resolves b e s f U)
    (gap : ∀ n, k^2 ≤ e n) (hy : 0 < y) (param : δ = β - 2 * (1 - 2 * s) - 1) :
    ‖y^β * ‖deriv (deriv U) y‖^2‖ ≤ highConstant s ^ 2 * ‖f‖^2 * decay δ k y := by
  rw [Real.norm_of_nonneg (by positivity)]
  have a := (parseval b (deriv (deriv U) y)).mul_left (y^β)
  have d := ((parseval b f).mul_left (highConstant s ^ 2)).mul_right (decay δ k y)
  rw [← a.tsum_eq,← d.tsum_eq]
  apply a.summable.tsum_le_tsum _ d.summable
  intro n
  rw [(second hs he hu hy).2,mul_pow,← mul_assoc]
  have h := pow_le_pow_left₀ (abs_nonneg _) (envelope hs (he n) (gap n) hy) 2
  rw [sq_abs] at h
  apply (mul_le_mul_of_nonneg_left h
    (show 0 ≤ y^β * (⟪b n,f⟫ / (e n)^s)^2 by positivity)).trans_eq
  have power : y ^ β * (y ^ (2*s-2)) ^ 2 = y ^ (δ-1) := by
    rw [← Real.rpow_mul_natCast hy.le,← Real.rpow_add hy,param]
    norm_num
    congr 1
    ring
  have ex : exp (-k*y) = exp (-k*y/2)^2 := by
    rw [sq,← exp_add,add_halves]
  have p := Real.rpow_pos_of_pos (he n) s
  rw [decay,← power,ex]
  field_simp

lemma verticalGlobal [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [CompleteSpace H] (hs : s ∈ Ioo (0:ℝ) 1) (he : ∀ n, 0 < e n)
    (hu : Resolves b e s f U) (hk : 0 < k) (gap : ∀ n, k^2 ≤ e n)
    (hd : 0 < δ) (param : δ = β - 2 * (1 - 2 * s) - 1) :
    IntegrableOn (fun y => y^β * ‖deriv (deriv U) y‖^2) (Ioi 0) ∧
    (∫ y in Ioi 0, y^β * ‖deriv (deriv U) y‖^2) ≤
      highConstant s ^ 2 * moment δ k * ‖f‖^2 := by
  have j := (converges hd hk).const_mul (highConstant s ^ 2 * ‖f‖^2)
  have meas : Measurable (fun y => y^β * ‖deriv (deriv U) y‖^2) := by
    have d := measurable_deriv (deriv U)
    fun_prop
  have bound : ∀ᵐ y ∂volume.restrict (Ioi 0),
      ‖y^β * ‖deriv (deriv U) y‖^2‖ ≤ highConstant s ^ 2 * ‖f‖^2 * decay δ k y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact high hs he hu gap hy param
  refine ⟨j.mono' meas.aestronglyMeasurable bound,?_⟩
  apply (le_abs_self _).trans
  apply (norm_integral_le_of_norm_le j bound).trans_eq
  rw [integral_const_mul,moment]
  ring

end NonLocalLib.Application.N19.Spectral
