module

public import NonLocalLib.Application.E6ChamberIsometry
public import NonLocalLib.Application.E6ContinueTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong convergence of the homogeneous traces
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E5Harmonic E6Continue E6Continue.Spectral E5Physical Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P Q : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω

open Layer Column

theorem trace_control (W : Sobolev E hσ) {Z : Dir E hσ} {B : Sobolev E hσ} (hb : Boundary Z B) :
    Real.sqrt (Column.cost hσ) * ‖B - W‖ ≤
      ‖Z - extension E hσ W‖ := by
  let V := B - W
  let X := extension E hσ V
  have hp : ‖X‖^2 = Column.cost hσ * ‖V‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq V]
    exact extend_pair V V
  have hn : Real.sqrt (Column.cost hσ) * ‖V‖ = ‖X‖ := by
    apply (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt (cost_pos hσ).le,hp]
  rw [hn]
  by_cases he : ‖X‖ = 0
  · rw [he];exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg X) (Ne.symm he))
  rw [← sq,hp,← real_inner_self_eq_norm_sq V]
  apply le_trans _ (real_inner_le_norm _ _)
  rw [inner_sub_right X,half_space V hb,extend_pair V W,← mul_sub]
  exact le_of_eq (congrArg (Column.cost hσ * ·) (inner_sub_right V _ _))

theorem trace_converges {Z : ℕ → Dir E hσ} {B : ℕ → Sobolev E hσ}
    (hz : Tendsto Z atTop (𝓝 (extension E hσ W))) (hb : ∀ n, Boundary (Z n) (B n)) :
    Tendsto B atTop (𝓝 W) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hp := Real.sqrt_pos.mpr (cost_pos hσ)
  have he := (tendsto_iff_norm_sub_tendsto_zero.mp hz).div_const (Real.sqrt (Column.cost hσ))
  rw [zero_div] at he
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) he
  rw [le_div_iff₀ hp,mul_comm]
  exact trace_control W (hb n)

open E6MildTests E6Mild E6Conservation E12Energy E5Tests
theorem jumps_ae (hσ : σ ∈ Ioo (0:ℝ) 2) {f : ℕ → E → ℝ}
    (h : ∀ᵐ z ∂bond E σ, Tendsto (fun n => inc (f n) z) atTop (𝓝 (inc w z))) :
    ∀ᵐ z ∂(volume : Measure E).prod volume,
      Tendsto (fun n => inc (f n) z) atTop (𝓝 (inc w z)) := by
  let D := fun z : E × E => ENNReal.ofReal (coefficient E σ * radial (exponent E σ) (z.1-z.2))
  have hd : Measurable D := by unfold D radial; fun_prop
  filter_upwards [(ae_withDensity_iff hd).mp h] with z hz
  by_cases h₀ : z.1 = z.2
  · simp [inc,h₀]
  apply hz
  exact (ENNReal.ofReal_pos.mpr (mul_pos (coefficient_pos hσ)
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h₀)) _))).ne'

end NonLocalLib.Application.E6Cylinder.Trajectories
