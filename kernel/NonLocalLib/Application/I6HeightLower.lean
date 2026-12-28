module

public import NonLocalLib.Application.I6FifthSufficient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# I6 · A mode-wise lower bound for the height test

No conforming trial subspace can cancel the truncation loss for a single mode. The estimate holds at order one half and is independent of the spatial approximation.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel.Extension NonLocalLib.Kernel.Energy
open Cylinder Mesh Real


variable {s m k Y : ℝ}
    {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Base H F}
    [CompleteSpace H] [CompleteSpace E]
    {V : Submodule ℝ E} [V.HasOrthogonalProjection]

theorem discrete_mode (D : Slab B E (1/2) Y) (V : Submodule ℝ E)
    [V.HasOrthogonalProjection] (i : ℕ) :
    ⟪B.basis i, discrete D.J V (B.basis i)⟫ ≤ value (1/2) (B.e i) Y 0 := by
  let v := extension D.J V (B.basis i)
  have h := extension_weak D.J (B.basis i) v (extension_mem D.J V _)
  change ⟪v,v⟫ = _ at h
  rw [real_inner_self_eq_norm_sq] at h
  change ⟪B.basis i,D.J v⟫ ≤ _
  linarith only [D.upper i v,h]

theorem mode_tail (D : Slab B E (1/2) Y) (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    {i : ℕ} (hk : 0 < k) (he : k^2 = B.e i)
    {u : H} (hu : fractional B.basis B.e (1/2) (B.basis i) u) :
    exp (-(2*k*Y)) ≤ k * ‖u - discrete D.J V (B.basis i)‖ := by
  have hi : ‖B.basis i‖ = 1 := B.basis.orthonormal.norm_eq_one _
  have hf : (B.e i)^(1/2:ℝ) * ⟪B.basis i,u⟫ = ⟪B.basis i,B.basis i⟫ := congrFun hu.2 i
  rw [real_inner_self_eq_norm_sq,hi,one_pow,← Real.sqrt_eq_rpow,← he,Real.sqrt_sq hk.le] at hf
  have h₁ := half_gap_formula (B.e_pos i) he D.height
  have h₂ := mul_le_mul_of_nonneg_left (discrete_mode D V i) hk.le
  have h₃ := (le_abs_self _).trans (abs_real_inner_le_norm (B.basis i) (u-discrete D.J V (B.basis i)))
  rw [inner_sub_right,hi,one_mul] at h₃
  have hs : exp (-(2*k*Y)) ≤ 2 / (exp (2*k*Y)+1) := by
    have hl := Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two hk.le) D.height.le)
    rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by positivity)]
    linarith only [hl]
  linarith only [hf,h₁,h₂,hs,mul_le_mul_of_nonneg_left h₃ hk.le]

#print axioms mode_tail

end NonLocalLib.Application.I6.Graded.Fifth
