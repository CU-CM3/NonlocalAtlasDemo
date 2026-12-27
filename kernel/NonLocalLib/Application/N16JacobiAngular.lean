module

public import NonLocalLib.Application.N16JacobiFormula
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Represent angular moments by a radial integral outside the unit ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel Module

variable {s t a b c d w p q r R δ ε : ℝ} {i j k m n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {x y z u v : E}

local notation "S" => sphere (0 : E) 1
local notation "σ" => Measure.toSphere (volume : Measure E)

def moment (i : ℕ) (x : E) := ∫ ω : S, ⟪x,ω.val⟫^(2*i) ∂σ

def direction (i : ℕ) (x h : E) := (⟪x,h⟫/‖h‖)^(2*i)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem direction_le (i : ℕ) (x h : E) : |direction i x h| ≤ ‖x‖^(2*i) := by
  rw [direction,abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rcases eq_or_ne h 0 with rfl|hn
  · simp
  rw [abs_div,abs_norm]
  exact (div_le_iff₀ (norm_pos_iff.mpr hn)).mpr (abs_real_inner_le_norm _ _)

theorem radial_moment (i : ℕ) (x : E) :
    moment i x = ∫ h, Angular.cut (direction i x) 1 h := by
  have hm : Measurable (direction i x) :=
    (((continuous_const.inner continuous_id).measurable.div measurable_norm).pow_const _)
  have hi := Angular.integrable_cut volume one_pos hm (direction_le i x)
  rw [moment,Angular.integral_cut volume one_pos _ hi]
  apply integral_congr_ae
  filter_upwards with ω
  have hω := mem_sphere_zero_iff_norm.mp ω.property
  have he : EqOn (fun t : ℝ => direction i x (t • ω.val)/t^2)
      (fun t => ⟪x,ω.val⟫^(2*i)*t^(-2:ℝ)) (Ioi 1) := by
    intro t ht
    have hp := one_pos.trans (mem_Ioi.mp ht)
    dsimp only [direction]
    rw [norm_smul,hω,mul_one,Real.norm_of_nonneg hp.le,real_inner_smul_right,
      mul_div_cancel_left₀ _ hp.ne',Real.rpow_neg hp.le,Real.rpow_two,div_eq_mul_inv]
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num

end NonLocalLib.Application.N16.Jacobi
