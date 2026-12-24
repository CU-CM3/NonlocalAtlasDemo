module

public import NonLocalLib.Application.T2Stencil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-!
# T2 · Joint vanishing-horizon estimate

The spatial error integrates against the first moment of the rate,
so a uniform bound on the total rates would be superfluous.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.T2.Upwind.Stencil
open Set MeasureTheory Filter Topology

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {δ B r : ℝ} {v d : X}

theorem small_spatial (M : Stencil μ δ) (hv : Tangent v d)
    (b : ∀ z ∈ Icc (0:ℝ) r, ‖shift z d - d‖ ≤ B) (hr : δ + M.dx ≤ r) :
    ‖M.op v - d‖ ≤ B := by
  have minor : ∀ᵐ h ∂μ, ‖M.inc v h - h • d‖ ≤ B*h := by
    filter_upwards [M.tags] with h ht
    have e : M.inc v h - h • d =
        M.q h • (shift (M.tag h) v-v - M.tag h • d) := by
      rw [smul_sub,smul_smul,ht.2.2.2.2,inc]
    rw [e,norm_smul,Real.norm_of_nonneg ht.2.2.1]
    apply (mul_le_mul_of_nonneg_left
      (translation_error hv b ⟨ht.1.le,ht.2.1.trans hr⟩) ht.2.2.1).trans
    rw [mul_left_comm,ht.2.2.2.2]
  have z : M.op v - d = ∫ h, M.inc v h - h • d ∂μ := by
    rw [integral_sub (M.inc_int v) (M.rate.first.smul_const d),integral_smul_const,
      M.rate.unit,one_smul,op]
  rw [z]
  apply (norm_integral_le_of_norm_le (M.rate.first.const_mul B) minor).trans
  rw [integral_const_mul,M.rate.unit,mul_one]

theorem small_step (hv : Tangent v d) (hB : 0 < B) :
    ∃ r : ℝ, 0 < r ∧ ∀ μ : Measure ℝ, ∀ [IsFiniteMeasure μ],
      ∀ δ, ∀ M : Stencil μ δ, δ ≤ r → M.dx ≤ r → M.dt ≤ r →
      ‖M.step v - shift M.dt v‖ ≤ M.dt * (2*B) := by
  obtain ⟨s,hs,b⟩ := small_move d hB
  refine ⟨s/2,half_pos hs,?_⟩
  intro ν _ a M h₁ h₂ h₃
  have p := M.small_spatial hv b (by linarith only [h₁,h₂])
  have j := translation_error hv b (show M.dt ∈ Icc 0 s from ⟨M.time.le,by linarith⟩)
  have e : M.step v - shift M.dt v =
      M.dt • (M.op v - d) - (shift M.dt v - v - M.dt • d) := by
    unfold step
    module
  rw [e]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg M.time.le]
  linarith only [mul_le_mul_of_nonneg_left p M.time.le,j]

end NonLocalLib.Application.T2.Upwind.Stencil
