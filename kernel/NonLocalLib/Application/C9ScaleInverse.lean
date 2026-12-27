module

public import NonLocalLib.Application.C9ScaleForward
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The complementary fractional exponent recovers the input
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Scale
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


theorem bessel_cancel (s : ℝ) (ξ : X) :
    bessel (2-s) ξ * bessel s ξ = (base ξ : ℂ) := by
  have h : 0 < 1+freqSq ξ := by unfold freqSq; positivity
  rw [bessel,bessel,← Complex.ofReal_mul,mask,mask,← Real.rpow_add h,
    show -((2-s)/2) + -(s/2) = -1 by ring,Real.rpow_neg_one,base]

theorem ratio_cancel (s : ℝ) (ξ : X) :
    ratio (1-s/2) ξ * ratio (s/2) ξ = (↑(1-base ξ) : ℂ) := by
  have hx : base ξ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
  rw [ratio,ratio,← Complex.ofReal_mul,← Real.rpow_add' (sub_nonneg.mpr hx) (by linarith :
    1-s/2+s/2 ≠ 0),sub_add_cancel,Real.rpow_one]

theorem recovery (s : ℝ) {ξ : X} (hξ : ξ ≠ 0) :
    bessel (2-s) ξ * bessel s ξ +
      (∑ j : Fin n, ratio (1-s/2) ξ * (rieszM j ξ * entry s j ξ)) = 1 := by
  have e (j : Fin n) : ratio (1-s/2) ξ * (rieszM j ξ * entry s j ξ) =
      ratio (1-s/2) ξ * ratio (s/2) ξ * (unitCoord ξ j : ℂ)^2 := by
    rw [forward_symbol,rieszM]
    linear_combination -ratio (1-s/2) ξ * ratio (s/2) ξ * (unitCoord ξ j : ℂ)^2 * Complex.I_sq
  simp_rw [e]
  rw [← Finset.mul_sum,sumUnit _ hξ,mul_one,bessel_cancel,ratio_cancel,Complex.ofReal_sub,Complex.ofReal_one]
  ring

def inverseD (s : ℝ) (j : Fin n) := powerOp n (1-s/2) ∘L R j

theorem inverse_ae (hl : s < 1) (j : Fin n) (U : Field n) :
    ∀ᵐ ξ, trans n (inverseD s j U) ξ =
      ratio (1-s/2) ξ * (rieszM j ξ * trans n U ξ) := by
  filter_upwards [(ratio_sym (show 0 ≤ 1-s/2 by linarith)).apply (R j U),(r_symbol j).apply U]
    with ξ h1 h2
  rw [inverseD,ContinuousLinearMap.comp_apply,powerOp,h1,R,h2]

theorem inverse [NeZero n] (hs : 0 < s) (hl : s < 1) (U : Field n) :
    J n (2-s) (J n s U) + ∑ j, inverseD s j (componentD s j U) = U := by
  apply trans_inj
  rw [map_add,map_sum]
  apply Lp.ext
  let F := fun j => inverseD s j (componentD s j U)
  filter_upwards [Lp.coeFn_add (trans n (J n (2-s) (J n s U))) (∑ j, trans n (F j)),
    Lp.coeFn_fun_finsetSum Finset.univ (fun j => trans n (F j)),
    (bessel_symbol (show 0 ≤ 2-s by linarith)).apply (J n s U),
    (bessel_symbol hs.le).apply U,ae_all_iff.mpr (fun j => inverse_ae hl j (componentD s j U)),
    ae_all_iff.mpr (fun j => (entry_symbol hs.le j).apply U),nonzero]
      with ξ hx hy h1 h2 h3 h4 hξ
  change (trans n (J n (2-s) (J n s U)) + ∑ j, trans n (F j)) ξ = _
  rw [hx,Pi.add_apply,hy,show J n (2-s) = act (bessel (2-s)) from rfl,h1]
  simp only [F,h3]
  simp only [componentD,h4,J,h2]
  have he := congrArg (fun z => z * trans n U ξ) (recovery s hξ)
  simp only [add_mul,Finset.sum_mul,mul_assoc,one_mul] at he
  exact he

end NonLocalLib.Application.C9.Scale
