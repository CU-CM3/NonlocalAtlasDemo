module

public import NonLocalLib.Application.E5HarmonicSamples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Vanishing of the residual at one frequency

A rational slope approaching each positive frequency determines a
sequence from the common countable test family. Its pairing with every
L² profile converges to zero.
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

theorem residual_limit {a : ℕ → ℚ} (hs : 0 < s)
    (ha : ∀ n, s < (a n:ℝ) ∧ (a n:ℝ) < s + mesh n)
    {g : ℝ → ℂ} (hg : Integrable (fun y => ‖g y‖^2) vertical) (v : ℂ) :
    Tendsto (fun n => ∫ y, ((sample (a n) n).residual s y • v) * conj (g y) ∂vertical)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := bound
  let F := fun y : ℝ => Real.exp ((-s+-s)*y) + ‖g y‖^2
  have hi : Integrable F vertical :=
    (integrableOn_exp_mul_Ioi (show -s+-s < 0 by linarith) 0).add hg
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := ((mesh_limit.mul_const C).mul_const ‖v‖).mul_const (∫ y, F y ∂vertical)
  simp only [zero_mul] at ht
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro n
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) measurableSet_Ioi] with y hy
  rw [norm_mul,norm_smul,Real.norm_eq_abs,RCLike.norm_conj]
  have h := hb n (a n) s y (ha n).1 (ha n).2 hy
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (norm_nonneg _)) (norm_nonneg _)).trans
  rw [show mesh n*C*Real.exp (-s*y)*‖v‖*‖g y‖ =
    mesh n*C*‖v‖*(Real.exp (-s*y)*‖g y‖) by ring]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (mesh_pos n).le hC.le)
    (norm_nonneg _))
  unfold F
  rw [add_mul,Real.exp_add]
  nlinarith only [sq_nonneg (Real.exp (-s*y)-‖g y‖),sq_nonneg (Real.exp (-s*y)),
    sq_nonneg ‖g y‖]

end Height

end NonLocalLib.Application.E5Harmonic
