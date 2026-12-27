module

public import NonLocalLib.Application.N16GainConvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Energy and duality on the Fourier side
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}

open scoped SchwartzMap ContDiff

variable {n : ℕ}
local notation "X" => C9.Space n
variable {x y z v ξ ζ : C9.Space n}


variable {U V F G : C9.Space n → ℂ} {Ω : Set (C9.Space n)}

def pair (z w : ℂ) := (z * conj w).re

theorem pair_bound (z w : ℂ) : |pair z w| ≤ ‖z‖*‖w‖ := by
  unfold pair
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,RCLike.norm_conj]

theorem pair_meas (hu : Measurable U) (hv : Measurable V) :
    Measurable (fun x => pair (U x) (V x)) := by unfold pair; fun_prop

theorem pair_swap (z w : ℂ) : pair z w = pair w z := by
  simp [pair,Complex.mul_re]
  ring

theorem pair_comm (z w b : ℂ) : pair (b*z) w = pair z (conj b*w) := by
  simp only [pair,map_mul,starRingEnd_self_apply]
  ring_nf

theorem young {u v δ : ℝ} (hd : 0 < δ) :
    u*v ≤ δ⁻¹ * u^2 + δ * v^2 := by
  apply le_of_mul_le_mul_left _ hd
  rw [mul_add,← mul_assoc δ δ⁻¹,mul_inv_cancel₀ hd.ne',one_mul]
  nlinarith only [sq_nonneg (u - δ*v),sq_nonneg u,sq_nonneg (δ*v)]

def energy (s : ℝ) (U V : X → ℂ) := ∫ x, P s x * pair (U x) (V x)

def load (F V : X → ℂ) := ∫ x, pair (F x) (V x)

def total (a : ℝ) (U : X → ℂ) := ∫ x, mass a U x

theorem total_nn (a : ℝ) (U : X → ℂ) : 0 ≤ total a U := integral_nonneg (mass_nn a U)

theorem energy_int (hs : 0 ≤ s) (hu : Reg s U) (hv : Reg s V) :
    Integrable (fun x => P s x * pair (U x) (V x)) := by
  apply (hu.finite.add hv.finite).mono' ((P_meas s).mul
    (pair_meas hu.meas hv.meas)).aestronglyMeasurable
  filter_upwards with x
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (P_nn _ _),Pi.add_apply]
  refine (mul_le_mul (P_control hs x) (pair_bound _ _) (abs_nonneg _) (sq_nonneg _)).trans ?_
  simp only [mass]
  have h := young (u := W s x * ‖U x‖) (v := W s x * ‖V x‖) one_pos
  rw [inv_one] at h
  linarith only [h]

theorem load_bound {δ : ℝ} (hd : 0 < δ) (hf : Reg (-a) F) (hv : Reg a V) :
    |load F V| ≤ δ⁻¹ * total (-a) F + δ * total a V := by
  unfold total load
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (hf.finite.const_mul _) (hv.finite.const_mul _)]
  refine le_trans abs_integral_le_integral_abs (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) ((hf.finite.const_mul _).add (hv.finite.const_mul _)) ?_)
  filter_upwards with x
  refine (pair_bound _ _).trans ?_
  have h : ‖F x‖*‖V x‖ = (W (-a) x * ‖F x‖) * (W a x * ‖V x‖) := by
    rw [mul_mul_mul_comm,← W_add,neg_add_cancel,W,rpow_zero,one_mul]
  rw [h]
  exact young hd

end NonLocalLib.Application.N16.Gain
