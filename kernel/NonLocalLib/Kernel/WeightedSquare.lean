module

public import NonLocalLib.Kernel.WeightedLength
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A weighted square on L² and its derivative

Almost-everywhere upper and lower bounds on a scalar coefficient give
a Lipschitz gradient and the supporting inequality for a quadratic
density. The measure need not be finite.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.WeightedSquare

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Weight (μ : Measure X) (w : X → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  measurable : AEStronglyMeasurable w μ
  bound : ∀ᵐ x ∂μ, w x ∈ Icc (0:ℝ) M

variable {w : X → ℝ} {M : ℝ} (a : Weight μ w M) (Y Z : Lp E 2 μ)

include a in
omit [InnerProductSpace ℝ E] in
theorem Weight.finite : Integrable (fun x => w x * ‖Y x‖^2) μ := by
  refine ((Lp.memLp Y).norm.integrable_sq.const_mul M).mono'
    (a.measurable.mul ((Lp.aestronglyMeasurable Y).norm.pow 2)) ?_
  filter_upwards [a.bound] with x hx
  simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx.1 (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)

include a in
theorem Weight.mem : MemLp (fun x => w x • Y x) 2 μ := by
  refine ((Lp.memLp Y).norm.const_mul M).mono'
    (a.measurable.smul (Lp.aestronglyMeasurable Y)) ?_
  filter_upwards [a.bound] with x hx
  rw [norm_smul,Real.norm_of_nonneg hx.1]
  exact mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _)

def Weight.gradient : Lp E 2 μ := (a.mem Y).toLp _

theorem Weight.gradient_ae : a.gradient Y =ᵐ[μ] fun x => w x • Y x :=
  (a.mem Y).coeFn_toLp

theorem Weight.lipschitz : LipschitzWith ⟨M,a.nonneg⟩ (a.gradient (E:=E)) := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (a.gradient u) (a.gradient v),Lp.coeFn_sub u v,
    a.gradient_ae u,a.gradient_ae v,a.bound] with x hx hy hu hv he
  simp only [hx,hy,Pi.sub_apply,hu,hv,← smul_sub,norm_smul,Real.norm_of_nonneg he.1]
  exact mul_le_mul_of_nonneg_right he.2 (norm_nonneg _)

def halfSquare (w : X → ℝ) (Y : Lp E 2 μ) := (∫ x, w x * ‖Y x‖^2 ∂μ) / 2

theorem Weight.supports :
    ⟪a.gradient Y,Z-Y⟫ ≤ halfSquare w Z - halfSquare w Y := by
  rw [L2.inner_def,halfSquare,halfSquare,← sub_div,
    ← integral_sub (a.finite Z) (a.finite Y),← integral_div]
  refine integral_mono_ae (L2.integrable_inner (𝕜:=ℝ) _ _)
    (((a.finite Z).sub (a.finite Y)).div_const 2) ?_
  filter_upwards [a.gradient_ae Y,Lp.coeFn_sub Z Y,a.bound] with x hx hy hw
  simp only [hx,hy,Pi.sub_apply,real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq]
  have hv := sq_nonneg ‖Y x-Z x‖
  rw [norm_sub_sq_real] at hv
  linarith only [mul_nonneg hw.1 hv]

theorem Weight.derivative : HasFDerivAt (halfSquare w) (innerSL ℝ (a.gradient Y)) Y :=
  WeightedDirection.derivative_of_support a.supports a.lipschitz.continuous.continuousAt

#print axioms Weight.lipschitz
#print axioms Weight.derivative

end NonLocalLib.Kernel.WeightedSquare
