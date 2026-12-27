module

public import NonLocalLib.Application.N16GainCone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Recovering the exact isotropic gain from directional bounds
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
theorem radial_le (ha : 0 < σ) (hb : σ < 1/2)
    (b : OrthonormalBasis (Fin n) ℝ X) (x : X) :
    P σ x ≤ ∑ i : Fin n, |⟪b i,x⟫|^(2*σ) := by
  unfold P
  have h (t : ℝ) : |t| ^ (2*σ) = (t^2) ^ σ := by
    rw [Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs]
  simp_rw [h]
  rw [Real.rpow_mul (norm_nonneg _),Real.rpow_two,← b.sum_sq_inner_right x]
  exact Real.rpow_sum_le_sum_rpow _ (fun _ _ => sq_nonneg _) ha (by linarith)

theorem P_add (hs : 0 ≤ s) (ha : 0 ≤ σ) (x : X) : P (s+σ) x = P σ x * P s x := by
  unfold P
  rw [add_comm s σ,mul_add,Real.rpow_add_of_nonneg (norm_nonneg _) (by positivity)
    (by positivity)]

theorem radial_reg (hs : 0 < s) (ha : 0 < σ) (hb : σ < 1/2)
    (hu : Reg s U) (h : ∀ v, Direction s σ v U) : Reg (s+σ) U := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hi := integrable_finsetSum Finset.univ
    (f := fun i => fun x => |⟪b i,x⟫|^(2*σ) * (P s x * ‖U x‖^2))
    (fun i _ => h (b i))
  refine ⟨hu.meas, ((hu.plain hs.le).add hi).mono'
    (mass_meas _ hu.meas).aestronglyMeasurable ?_⟩
  filter_upwards with x
  rw [Real.norm_of_nonneg (mass_nn _ _ _), Pi.add_apply,← Finset.sum_mul,
    mass,mul_pow]
  refine (mul_le_mul_of_nonneg_right (W_control _ _) (sq_nonneg _)).trans ?_
  rw [add_mul,one_mul,P_add hs.le ha.le,mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (radial_le ha hb b x)
    (mul_nonneg (P_nn _ _) (sq_nonneg _)))

#print axioms radial_reg

end NonLocalLib.Application.N16.Gain
