module

public import NonLocalLib.Application.I6GradedSobolev
public import NonLocalLib.Application.I6GradedFinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From finite right-hand sides to the full Galerkin error
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}
variable {M k : ℕ} {γ : ℝ}
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {B : Base H F}

open NonLocalLib.Kernel.Energy
variable [CompleteSpace H] [CompleteSpace F] [CompleteSpace E]
    {U : Submodule ℝ F} [U.HasOrthogonalProjection] {V : Submodule ℝ E}
    [V.HasOrthogonalProjection] {L : ℝ} {D : Slab B E s Y}


structure Mesh (D : Slab B E s Y) (U : Submodule ℝ F) (V : Submodule ℝ E)
    (γ : ℝ) (M : ℕ) (L : ℝ) : Prop where
  height : 1 ≤ Y
  grade : 3 ≤ γ*(2*s)
  layers : 0 < M
  base : B.Ritz U (L / (M:ℝ))
  tensor : D.TensorSpace γ M U V

namespace Mesh
variable (G : Mesh D U V γ M L)

include G

omit [CompleteSpace E] [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] in
theorem exponent : 0 < γ := zero_lt_one.trans (grade_lower D.order G.grade)

theorem finite (S : Finset ℕ) (d : ℕ → ℝ) :
    ‖D.J.adjoint (B.load S d) - extension D.J V (B.load S d)‖^2 ≤
      2 * ∑ i ∈ S, (d i)^2 * fullCost s (B.e i) Y γ (L^2) M (test s (B.e i) Y γ M) := by
  let w (i : ℕ) := test s (B.e i) Y γ M
  have ht : ∀ i ∈ S, w i M = 0 := fun i _ => test_top G.layers _ _ _ _
  have hz := B.assembly_top (M:=M) (w:=Slab.scaled d w) (S:=S)
    (fun i hi => by simp only [Slab.scaled,ht i hi,mul_zero])
  have ha := G.tensor.contains hz
  have h := (projected V (D.J.adjoint (B.load S d))).best ha
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (D.finite_error G.base G.exponent G.layers d ht)

theorem error_sq {t C R : ℝ} {x : H} (hx : B.sob t x R) (hc : 0 ≤ C)
    (cost : ∀ i, fullCost s (B.e i) Y γ (L^2) M (test s (B.e i) Y γ M) ≤ C * (B.e i)^t) :
    ‖D.J.adjoint x - extension D.J V x‖^2 ≤ 2 * C * R^2 := by
  have lim := (((D.J.adjoint.continuous.tendsto _).comp (B.load_limit x)).sub
    (((extension D.J V).continuous.tendsto _).comp (B.load_limit x))).norm.pow 2
  apply le_of_tendsto lim (Eventually.of_forall _)
  intro S
  apply (G.finite S (B.coeff x)).trans
  rw [mul_assoc 2]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hx.2 S) hc)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact (mul_le_mul_of_nonneg_left (cost i) (sq_nonneg _)).trans_eq (by unfold Base.coeff; ring)

end Mesh

end NonLocalLib.Application.I6.Graded
