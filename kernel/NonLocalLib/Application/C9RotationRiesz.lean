module

public import NonLocalLib.Application.C9RotationPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Lp Riesz estimate in every positive dimension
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


theorem riesz_bound (n : ℕ) [NeZero n] (hr : 1 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : Fin n, Bounded (R j) r C := by
  obtain ⟨C,hC,h⟩ := hilbert_bound n hr
  refine ⟨C,hC,?_⟩
  intro j U hu
  apply by_pairing (conj_ex hr) (mul_nonneg hC.le (size_nn _ _))
  intro V hv
  let B := C * size r U * size (r/(r-1)) V
  let e := C9.axis j
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 j
  apply le_of_mul_le_mul_left _ (mass_pos n)
  rw [← abs_of_pos (mass_pos n),← abs_mul,rotate_pair,← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le ((weight_int e).abs.mul_const B) ?_) ?_
  · filter_upwards with d
    by_cases hd : d = 0
    · simp [hd,weight]
    rw [Real.norm_eq_abs,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    obtain ⟨hi,hb⟩ := h d hd U hu
    exact (pair_bound (conj_ex hr) hi hv).trans (mul_le_mul_of_nonneg_right hb (size_nn _ _))
  rw [integral_mul_const,mass_eq e he,abs_of_pos (mass_pos n)]

#print axioms riesz_bound

end NonLocalLib.Application.C9.Rotation
