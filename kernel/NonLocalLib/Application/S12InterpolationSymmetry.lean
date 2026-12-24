module

public import NonLocalLib.Application.S12InterpolationRemainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Symmetric bond measures and their polynomial moments

Weights are incorporated in the measure. A symmetric
gradient requires reflection through the origin, identity
second moment, and finite horizon. The fourth moment of
the normalized bond projection is recorded independently
for the comparison of the projected elastic operator.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

def unitEntry (i j : ι) := if i = j then (1:ℝ) else 0

def fourth (ν : Measure (ι → ℝ)) (i j k l : ι) :=
  ∫ s, (s i*s j / lengthSq s)*(s k*s l) ∂ν

def Angular (ν : Measure (ι → ℝ)) : Prop :=
  ∀ i j k l, fourth ν i j k l =
    (unitEntry i j*unitEntry k l + unitEntry i k*unitEntry j l +
      unitEntry i l*unitEntry j k)/(dim ι+2)

structure SymmetricBonds (ν : Measure (ι → ℝ)) (δ : ℝ) : Prop extends Moment ν where
  near : ∀ᵐ s ∂ν, ‖s‖ ≤ δ
  flip : ∀ f : ScalarMap ι, (∫ s, f (-s) ∂ν) = ∫ s, f s ∂ν
  covariance : ∀ i j, (∫ s, s i*s j ∂ν) = unitEntry i j

variable {δ A : ℝ}

omit [DecidableEq ι] in
theorem product_bound (s : ι → ℝ) (i j : ι) : |s i*s j| ≤ ‖s‖^2 := by
  rw [abs_mul,sq]
  exact mul_le_mul (coordinate_bound s i) (coordinate_bound s j)
    (abs_nonneg _) (norm_nonneg _)

omit [DecidableEq ι] in
theorem Moment.coordinate_int (m : Moment ν) (i j : ι) :
    Integrable (fun s => s i * s j) ν :=
  m.integrable (by fun_prop) (fun s => by rw [one_mul];exact product_bound s i j)
    (by norm_num : (0:ℝ) ≤ 1)

omit [DecidableEq ι] in
theorem Moment.fourth_int (m : Moment ν) (i j k l : ι) :
    Integrable (fun s => (s i*s j / lengthSq s)*(s k*s l)) ν := by
  apply m.integrable (A := 1) (by unfold lengthSq;fun_prop) _ zero_le_one
  intro s
  rw [one_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (bond_factor s i j)).trans
    (product_bound s k l)

theorem SymmetricBonds.remainder (m : SymmetricBonds ν δ) {f g : ScalarMap ι}
    (hf : Integrable f ν) (hg : Integrable g ν) (ha : 0 ≤ A)
    (b : ∀ s, |f s-g s| ≤ A*‖s‖^4) :
    |(∫ s, f s ∂ν) - ∫ s, g s ∂ν| ≤ dim ι*A*δ^2 := by
  have d : ∀ᵐ s ∂ν, ‖f s-g s‖ ≤ A*δ^2*lengthSq s := by
    filter_upwards [m.near] with s hs
    rw [Real.norm_eq_abs]
    refine (b s).trans ?_
    rw [show A*‖s‖^4 = A*‖s‖^2*‖s‖^2 by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hs 2) ha) (length_dom s) (sq_nonneg _) (by positivity)
  rw [← integral_sub hf hg,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (hf.sub hg).norm (m.finite.const_mul (A*δ^2)) d).trans_eq ?_)
  rw [integral_const_mul,m.unit]
  ring

#print axioms SymmetricBonds.remainder

end NonLocalLib.Application.S12.Interpolation
