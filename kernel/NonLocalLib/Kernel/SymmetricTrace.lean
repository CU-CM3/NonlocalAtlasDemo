module
public import NonLocalLib.Kernel.SliceFrame
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strain and its contraction in an orthonormal basis
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}

variable {ι : Type*} [Fintype ι]

/-- Symmetric part of a real operator. -/
def strain (L : E →L[ℝ] E) : E →L[ℝ] E :=
  (2:ℝ)⁻¹ • (L + ContinuousLinearMap.adjoint L)

omit [MeasurableSpace E] [BorelSpace E] in
theorem strain_value (L : E →L[ℝ] E) (x : E) :
    strain L x = (2:ℝ)⁻¹ • (L x + ContinuousLinearMap.adjoint L x) := rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem strain_pair (L : E →L[ℝ] E) (x y : E) : ⟪strain L x,y⟫ = ⟪x,strain L y⟫ := by
  simp only [strain_value,
    real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem strain_read (L : E →L[ℝ] E) (x : E) : ⟪strain L x,x⟫ = ⟪L x,x⟫ := by
  simp only [strain_value,
    real_inner_smul_left,inner_add_left,ContinuousLinearMap.adjoint_inner_left]
  rw [real_inner_comm _ x]
  ring

/-- The dilation and the squared Frobenius norm of the symmetric part. -/
def dilation (B : OrthonormalBasis ι ℝ E) (L : E →L[ℝ] E) :=
  ∑ i, ⟪strain L (B i),B i⟫

def strainSquare (B : OrthonormalBasis ι ℝ E) (L : E →L[ℝ] E) :=
  ∑ i, ‖strain L (B i)‖^2

def elasticShape (B : OrthonormalBasis ι ℝ E) (L : E →L[ℝ] E) :=
  dilation B L ^ 2 + 2 * strainSquare B L

omit [MeasurableSpace E] [BorelSpace E] in
theorem elastic_nonneg (B : OrthonormalBasis ι ℝ E) (L : E →L[ℝ] E) : 0 ≤ elasticShape B L := by
  unfold elasticShape strainSquare
  positivity

omit [MeasurableSpace E] [BorelSpace E] in
theorem strain_split (B : OrthonormalBasis ι ℝ E) (L : E →L[ℝ] E) (z : E) :
    ⟪L z,z⟫ = ∑ i, ⟪strain L (B i),z⟫ * ⟪B i,z⟫ := by
  rw [← strain_read L,← B.sum_inner_mul_inner (strain L z) z]
  apply Finset.sum_congr rfl
  intro i _
  rw [strain_pair L z,real_inner_comm (strain L (B i)) z]

#print axioms strain_value
#print axioms strain_pair
#print axioms strain_read
#print axioms elastic_nonneg
#print axioms strain_split

end NonLocalLib.Kernel.Slicing
