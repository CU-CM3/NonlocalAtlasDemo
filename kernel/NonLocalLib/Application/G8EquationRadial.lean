module

public import NonLocalLib.Application.G8EquationFlux
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An inverse-distance drift bound for the singular radial weight
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.WeightedEq
open MeasureTheory Filter Topology Set Metric
open Module Interior Balls Balls.Variational
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [FiniteDimensional ℝ E]
variable {γ ρ W : E → ℝ} {ι : Type*} [Fintype ι] {p₀ : ι → E}
local notation "J" => LinearIsometryEquiv.symm (InnerProductSpace.toDual ℝ E)

def model (z : E) (a b : ℝ) (x : E) := 1 + b^a * ‖x-z‖^(-a)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem model_eq (hb : 0 < b) (a : ℝ) (x z : E) :
    model z a b x = 1 + (b/dist x z)^a := by
  rw [model,dist_eq_norm,Real.div_rpow hb.le (norm_nonneg _),
    Real.rpow_neg (norm_nonneg _),div_eq_mul_inv]

omit [FiniteDimensional ℝ E] in
theorem derivative (a b : ℝ) (hx : x ≠ z) :
    HasFDerivAt (model z a b)
      (b^a • ((-a * ‖x-z‖^(-a - 2)) • innerSL ℝ (x-z))) x :=
  ((Barrier.power_diff (-a) hx).const_mul (b^a)).const_add 1

theorem model_bound (ha : 0 ≤ a) (hb : 0 < b) (hx : x ≠ z) :
    ‖drift (model z a b) x‖ ≤ a / ‖x-z‖ := by
  have hr := norm_sub_pos_iff.mpr hx
  have ht : 0 < model z a b x := by unfold model; positivity
  have he : J (innerSL ℝ (x-z)) = x-z :=
    (InnerProductSpace.toDual ℝ E).symm_apply_apply _
  have hp : ‖x-z‖^(-a-2) = ‖x-z‖^(-a) / ‖x-z‖^2 := by
    simpa using Real.rpow_sub_natCast hr.ne' (-a) 2
  rw [drift,(derivative a b hx).fderiv,map_smul,map_smul,he,
    norm_smul,norm_smul,norm_smul,norm_neg,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity),norm_mul,norm_neg,Real.norm_of_nonneg ha,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),hp]
  field_simp
  unfold model
  nlinarith

end NonLocalLib.Application.G8.WeightedEq
