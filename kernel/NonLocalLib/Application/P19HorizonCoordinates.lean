module

public import NonLocalLib.Application.P19HorizonSaturation
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equation (1.3) in physical coordinates and the change y = x + δξ
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Horizon
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open NonLocalLib.Kernel

variable {n : ℕ} {R δ A B K t : ℝ}
local notation "X" => Space n

variable {D : Set (Space n)} {u : Space n → Space n} {v : Space n → ℝ}
variable {ξ h : Space n} {J f : ℝ → ℝ}


def strain (u : X → X) (x y : X) := ⟪u y-u x,direction (y-x)⟫ / ‖y-x‖

/-- Per-bond potential (1.4)-(1.5) after cancelling the unit-length factor. -/
def pairEnergy (δ : ℝ) (J f : ℝ → ℝ) (u : X → X) (x y : X) :=
  J (‖y-x‖ / δ) * f (‖y-x‖ * (strain u x y)^2) / δ

def omega (n : ℕ) := volume.real (ball (0:Space n) 1)

/-- Physical energy (1.2)-(1.3), with the volume of the radius-δ ball. -/
def PD (δ : ℝ) (J f : ℝ → ℝ) (U : Field D) :=
  ∫ x in D, (∫ y in ball x δ, pairEnergy δ J f (extension U) x y) / (δ^n * omega n)

theorem omega_pos (n : ℕ) : 0 < omega n :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

theorem scaled_pair (hd : 0 < δ) (J f : ℝ → ℝ) (u : X → X) (x ξ : X) :
    pairEnergy δ J f u x (x+δ • ξ) = J ‖ξ‖ * fee δ f u ξ x / δ := by
  have e : direction (δ • ξ) = direction ξ := by
    rw [direction,norm_smul,Real.norm_of_nonneg hd.le,smul_smul,mul_inv_rev,
      mul_assoc,inv_mul_cancel₀ hd.ne',mul_one]
    rfl
  have m (a b : ℝ) : b * (a/b)^2 = a^2 / b := by
    by_cases hb : b = 0
    · simp [hb]
    field_simp
  rw [pairEnergy,strain,add_sub_cancel_left,e,norm_smul,Real.norm_of_nonneg hd.le,
    mul_div_cancel_left₀ _ hd.ne',m]
  rfl

theorem scaled_ball (hd : 0 < δ) (g : X → ℝ) (x : X) :
    (∫ ξ in ball (0:X) 1, g (x+δ • ξ)) = (δ^n)⁻¹ * ∫ y in ball x δ, g y := by
  let b := (ball x δ).indicator g
  have ht := volume.integral_comp_smul_of_nonneg (fun y => b (x+y)) δ (hR:=hd.le)
  rw [integral_add_left_eq_self,smul_eq_mul,show Module.finrank ℝ X = n by simp [Space]] at ht
  have eq (ξ : X) : b (x+δ • ξ) = (ball (0:X) 1).indicator (fun z => g (x+δ • z)) ξ := by
    have he : x+δ • ξ ∈ ball x δ ↔ ξ ∈ ball (0:X) 1 := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le,
        mem_ball_zero_iff]
      simpa only [mul_one] using
        (show δ * ‖ξ‖ < δ * 1 ↔ ‖ξ‖ < 1 from mul_lt_mul_iff_right₀ hd)
    by_cases h : ξ ∈ ball (0:X) 1 <;> simp [b,indicator,he,h]
  simp_rw [eq] at ht
  unfold b at ht
  rwa [integral_indicator measurableSet_ball,integral_indicator measurableSet_ball] at ht

end NonLocalLib.Application.P19.Horizon
