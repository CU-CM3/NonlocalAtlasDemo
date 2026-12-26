module

public import NonLocalLib.Application.E5HarmonicHeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Compact vertical profiles approximating the harmonic mode

Only countably many profiles are used, so their exceptional sets of
horizontal frequencies can be discarded simultaneously.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Harmonic
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


open E6Continue E6Continue.Spectral E6TimePairing Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}

namespace Height

def bump : ContDiffBump (0:ℝ) := ⟨1,2,zero_lt_one,one_lt_two⟩

def mesh (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem mesh_limit : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def sample (a : ℚ) (n : ℕ) : Height where
  val y := Real.exp (-(a:ℝ) * y) * bump (mesh n * y)
  smooth := (contDiff_const.mul contDiff_id).exp.mul
    (bump.contDiff.comp (contDiff_const.mul contDiff_id))
  compact := (bump.hasCompactSupport.comp_homeomorph
    (Homeomorph.mulLeft₀ _ (mesh_pos n).ne')).mul_left

theorem sample_zero (a : ℚ) (n : ℕ) : (sample a n).val 0 = 1 := by
  simp only [sample,mul_zero,Real.exp_zero,one_mul]
  exact bump.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by simp [bump]))

theorem derivative (a : ℚ) (n : ℕ) (y : ℝ) :
    deriv (sample a n).val y = Real.exp (-(a:ℝ)*y) *
      (-(a:ℝ)*bump (mesh n*y) + deriv bump (mesh n*y) * mesh n) := by
  have hd : ContDiff ℝ 1 (bump : ℝ → ℝ) := bump.contDiff
  have he := (hd.differentiable (by norm_num) (mesh n*y)).hasDerivAt
  have h₁ := ((hasDerivAt_id' y).const_mul (-(a:ℝ))).exp
  have h₂ := he.comp y ((hasDerivAt_id' y).const_mul (mesh n))
  have hx : deriv (sample a n).val y = _ := (h₁.mul h₂).deriv
  rw [hx]
  simp only [Function.comp_apply]
  ring

theorem choose (s : ℝ) : ∃ a : ℕ → ℚ, ∀ n, s < (a n:ℝ) ∧ (a n:ℝ) < s + mesh n := by
  choose a ha using fun n => exists_rat_btwn (lt_add_of_pos_right s (mesh_pos n))
  exact ⟨a,ha⟩

theorem bound : ∃ C > (0:ℝ), ∀ (n : ℕ) (a : ℚ) (s y : ℝ),
    s < (a:ℝ) → (a:ℝ) < s + mesh n → 0 < y →
    |(sample a n).residual s y| ≤ mesh n * C * Real.exp (-s*y) := by
  have hd : ContDiff ℝ 1 (bump : ℝ → ℝ) := bump.contDiff
  obtain ⟨C,hC⟩ := bump.hasCompactSupport.deriv.exists_bound_of_continuous
    (hd.continuous_deriv le_rfl)
  refine ⟨1+|C|,by positivity,?_⟩
  intro n a s y h₁ h₂ hy
  have hp := mesh_pos n
  have he : (sample a n).residual s y =
      ((s-a)*bump (mesh n*y) + deriv bump (mesh n*y) * mesh n) * Real.exp (-(a:ℝ)*y) := by
    rw [residual,derivative]
    simp only [sample]
    ring
  rw [he,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul _ (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h₁.le) hy.le)) (Real.exp_pos _).le (by positivity)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr h₁.le),abs_of_nonneg bump.nonneg,
    abs_of_pos hp,mul_add,mul_one,mul_comm (mesh n) |C|]
  apply add_le_add
  · exact (mul_le_of_le_one_right (by linarith only [h₁]) bump.le_one).trans (by linarith only [h₂])
  exact mul_le_mul_of_nonneg_right ((hC _).trans (le_abs_self _)) hp.le

end Height

end NonLocalLib.Application.E5Harmonic
