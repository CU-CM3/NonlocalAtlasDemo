module

public import NonLocalLib.Application.I6GradedRealization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deriving the piecewise constant estimate from element means
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open H7Continue Reference
variable {d N M : ℕ} {h C A ρ s Y γ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {H F E Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup Z]
    {B : Base H F} {U : Submodule ℝ F} {W : Submodule ℝ H}
    {T : Board d h C N ι σ}

namespace Coordinates
variable (P : Coordinates T B U W Z A ρ)


variable [W.HasOrthogonalProjection]

include P

theorem mean_sq (u : F) :
    ‖B.inc u - W.starProjection (B.inc u)‖^2 ≤
      2*A^2*Region.pc d*h^2*‖u‖^2 := by
  have ha := P.factor
  have hr := P.physical
  have hp := Region.pc_pos d
  apply remove_eps (c:=2*(1+A*Region.pc d*h^2))
  intro δ hd
  obtain ⟨f,h₁,h₂⟩ := P.dirichlet u δ hd
  have he := P.measure f (T.means f)
  have hz := he.trans (mul_le_mul_of_nonneg_left (T.global_mean f) (by positivity))
  have hm : ‖P.read f-P.constants (T.means f)‖^2 ≤ A*Region.pc d*h^2*(A*‖u‖^2+δ) := by
    apply hz.trans
    exact le_trans (le_of_eq (by ring : A * ρ * (Region.pc d*h^2*T.totalGrad f) =
      A*Region.pc d*h^2*(ρ*T.totalGrad f))) (mul_le_mul_of_nonneg_left h₂ (by positivity))
  apply (pow_le_pow_left₀ (norm_nonneg _) (Base.residual_le (B.inc u)
    (P.cellwise (T.means f))) 2).trans
  apply (aux_sq (v:=P.read f)).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ hm) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

theorem means : B.Means W (meanSize A d * h) := by
  have hh := T.positive
  have hp := Region.pc_pos d
  have hn : 0 ≤ meanSize A d * h := mul_nonneg (Real.sqrt_nonneg _) hh.le
  refine ⟨hn, fun u => ⟨_,W.starProjection_apply_mem (B.inc u),?_⟩⟩
  apply le_of_sq_le_sq _ (mul_nonneg hn (norm_nonneg _))
  rw [mul_pow,mul_pow,meanSize,Real.sq_sqrt (by positivity)]
  exact P.mean_sq u

#print axioms means

end Coordinates

end NonLocalLib.Application.I6.Graded
