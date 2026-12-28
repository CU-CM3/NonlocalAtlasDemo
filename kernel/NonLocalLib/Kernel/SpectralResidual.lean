module

public import NonLocalLib.Kernel.SpectralEigen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Arbitrary eigenvectors, including choices in degenerate eigenspaces -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.VariationalSpectrum
open Filter Topology Set Module NormedSpace

open scoped RealInnerProductSpace ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y Z : Type*} {k : ℕ} {a b : ℝ}
variable {F : ℕ → Form H Y} {G : Form H Z} {r : ℕ → ℝ}
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {U : Form H Y} {P : Y → W} {T : W →ₗ[ℝ] W}

theorem mode_of_eigen (hi : ∀ y z, ⟪U.lift y,U.lift z⟫ = ⟪P y,P z⟫)
    (hT : T.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪T x,x⟫)
    (ha : 0 ≤ a) (hE : ∀ y, U.cost y = ENNReal.ofReal (a * ⟪T (P y),P y⟫))
    (u : Y) (hu : ‖P u‖ = 1) (he : T (P u) = b • P u) : Mode U (a*b) u := by
  have h₁ : ⟪P u,P u⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
  apply mode_of_residual
  · have h : ‖U.lift u‖^2 = 1 := by rw [← real_inner_self_eq_norm_sq,hi,h₁]
    nlinarith [norm_nonneg (U.lift u)]
  · rw [hE,he,real_inner_smul_left,h₁,mul_one]
  · intro v
    refine ⟨_,hE v,fun t => ?_⟩
    have h := mul_nonneg ha (hp (P v - t • P u))
    have h₂ : ⟪T (P v),P u⟫ = b * ⟪P v,P u⟫ := by
      rw [hT (P v),he,real_inner_smul_right]
    rw [map_sub,map_smul,he,inner_sub_left,inner_sub_right,inner_sub_right] at h
    simp only [real_inner_smul_left,real_inner_smul_right,h₁,h₂,real_inner_comm (P v) (P u)] at h
    rw [hi]
    linarith only [h]

#print axioms mode_of_eigen
end NonLocalLib.Kernel.VariationalSpectrum
