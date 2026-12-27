module

public import NonLocalLib.Application.C9RotationIsotropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrable rotation formula for pairings of Riesz transforms
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Rotation
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


def R (j : Fin n) := act (rieszM j)

theorem r_symbol (j : Fin n) : Symbol (rieszM j) where
  nonneg := zero_le_one
  measurable := by unfold rieszM unitCoord; fun_prop
  le ξ := by simpa [rieszM] using unit_le ξ j
  symmetry ξ := by simp [rieszM,unitCoord,neg_div]

def overlap (U V : Field n) (ξ : X) := trans n U ξ * conj (trans n V ξ)

theorem overlap_int (U V : Field n) : Integrable (overlap U V) := by
  have h := L2.integrable_inner (𝕜:=ℂ) (trans n V) (trans n U)
  simp only [RCLike.inner_apply] at h
  exact h

theorem pairing {z : X → ℂ} (h : Symbol z) (U V : Field n) :
    (↑(∫ x, act z U x * V x) : ℂ) = ∫ ξ, z ξ * overlap U V ξ := by
  simp_rw [mul_comm (act z U _) (V _)]
  rw [← embedded_pair,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.apply U] with ξ hx
  rw [RCLike.inner_apply,hx,overlap,mul_assoc]

variable [NeZero n]

def coupled (v : X) (U V : Field n) (d ξ : X) :=
  (weight v d : ℂ) * (signM d ξ * overlap U V ξ)

theorem coupled_int (v : X) (U V : Field n) :
    Integrable (Function.uncurry (coupled v U V)) (volume.prod volume) := by
  have h : Measurable (Function.uncurry (coupled v U V)) := by
    have hu := (Lp.stronglyMeasurable (trans n U)).measurable
    have hv := (Lp.stronglyMeasurable (trans n V)).measurable
    have h1 := (weight_cont v).measurable
    have h2 := polarity_meas
    unfold Function.uncurry coupled signM overlap
    fun_prop
  apply ((weight_int v).norm.mul_prod (overlap_int U V).norm).mono' h.aestronglyMeasurable
  filter_upwards with p
  rw [Function.uncurry,coupled,norm_mul,Complex.norm_real,norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ((sign_symbol _).le _))
    (norm_nonneg _)

theorem rotate_pair (j : Fin n) (U V : Field n) :
    mass n * (∫ x, R j U x * V x) =
      ∫ d, weight (C9.axis j) d * (∫ x, hilbert d U x * V x) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,R,pairing (r_symbol _),← integral_complex_ofReal]
  have h (d : X) : (↑(weight (C9.axis j) d * ∫ x, hilbert d U x * V x) : ℂ) =
      ∫ ξ, coupled (C9.axis j) U V d ξ := by
    rw [Complex.ofReal_mul,hilbert,pairing (sign_symbol _),← integral_const_mul]
    rfl
  simp_rw [h]
  rw [integral_integral_swap (coupled_int _ _ _),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [coupled,← mul_assoc,integral_mul_const,direction_symbol]

end NonLocalLib.Application.C9.Rotation
