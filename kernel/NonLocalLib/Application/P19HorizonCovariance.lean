module

public import NonLocalLib.Application.P19HorizonProjection
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform positivity on the unit sphere with an absolutely continuous bond measure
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


variable {μ : Measure (Space n)} [IsFiniteMeasure μ]

def covariance (μ : Measure X) (y : X) := ∫ ξ, ⟪y,ξ⟫^2 ∂μ

def UnitMass (μ : Measure X) := ∀ᵐ ξ ∂μ, ‖ξ‖ ≤ 1

omit [IsFiniteMeasure μ] in
theorem cov_bound (h : UnitMass μ) (y : X) :
    ∀ᵐ ξ ∂μ, ‖⟪y,ξ⟫^2‖ ≤ ‖y‖^2 := by
  filter_upwards [h] with ξ hx
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hx)) _

theorem cov_int (h : UnitMass μ) (y : X) : Integrable (fun ξ => ⟪y,ξ⟫^2) μ :=
  (integrable_const _).mono' (by fun_prop) (cov_bound h y)

theorem cov_cont (h : UnitMass μ) : ContinuousOn (covariance μ) (sphere 0 1) := by
  refine continuousOn_of_dominated (F:=fun y ξ : X => ⟪y,ξ⟫^2) (fun _ _ => by fun_prop)
    ?_ (integrable_const (1:ℝ)) (ae_of_all _ fun _ => by fun_prop)
  intro y hy
  simpa only [mem_sphere_zero_iff_norm.mp hy,one_pow] using cov_bound h y

omit [IsFiniteMeasure μ] in
theorem nonzero_pair (h : μ ≪ volume) {y : X} (hy : y ≠ 0) :
    ∀ᵐ ξ ∂μ, ⟪y,ξ⟫ ≠ 0 := by
  let T := innerSL ℝ y
  have hk : LinearMap.ker T.toLinearMap ≠ ⊤ := by
    intro he
    have hu : y ∈ LinearMap.ker T.toLinearMap := by rw [he];trivial
    have hn : ⟪y,y⟫ = 0 := hu
    exact (norm_pos_iff.mpr hy).ne' (by
      rw [real_inner_self_eq_norm_sq] at hn
      exact sq_eq_zero_iff.mp hn)
  rw [ae_iff]
  simp only [not_not]
  exact h (Measure.addHaar_submodule volume _ hk)

theorem cov_pos (h : UnitMass μ) (ha : μ ≪ volume) (hm : μ ≠ 0) {y : X} (hy : y ≠ 0) :
    0 < covariance μ y := by
  let f := fun ξ => ⟪y,ξ⟫^2
  have he : Function.support f =ᵐ[μ] univ := by
    filter_upwards [nonzero_pair ha hy] with ξ hx
    simp [f,Function.mem_support,hx]
  rw [covariance,integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun _ => sq_nonneg _) (cov_int h y),measure_congr he]
  exact Measure.measure_univ_pos.mpr hm

end NonLocalLib.Application.P19.Horizon
