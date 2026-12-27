module

public import NonLocalLib.Application.N16JacobiAngular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rotational invariance and homogeneity of the even moments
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

theorem moment_invariant (i : ℕ) (T : E ≃ₗᵢ[ℝ] E) (x : E) :
    moment i (T x) = moment i x := by
  have hm : MeasurableEmbedding T := T.toHomeomorph.measurableEmbedding
  rw [radial_moment,radial_moment,← T.measurePreserving.integral_comp hm]
  apply integral_congr_ae
  filter_upwards with h
  simp only [Angular.cut,direction,T.norm_map,T.inner_map_map]

theorem moment_radial (i : ℕ) (h : ‖x‖ = ‖y‖) : moment i x = moment i y := by
  have he := Submodule.reflection_sub h
  exact (moment_invariant i _ x).symm.trans (congrArg (moment i) he)

theorem moment_power (i : ℕ) (hu : ‖u‖ = 1) (x : E) :
    moment i x = moment i u * (‖x‖^2)^i := by
  have h : ‖x‖ = ‖‖x‖ • u‖ := by
    rw [norm_smul,hu,mul_one,Real.norm_of_nonneg (norm_nonneg _)]
  rw [moment_radial i h,moment,moment,mul_comm _ ((‖x‖^2)^i),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  rw [real_inner_smul_left,mul_pow,pow_mul ‖x‖ 2 i]

omit [Nontrivial E] in
theorem moment_0 (u : E) : moment 0 u = (σ).real univ := by simp [moment]

theorem direction_exists (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ∃ u : E, ‖u‖ = 1 := by
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  exact ⟨‖x‖⁻¹ • x,by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

end NonLocalLib.Application.N16.Jacobi
