module
public import NonLocalLib.Kernel.ElasticMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilinear isotropic contraction of longitudinal readings
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Contraction of the two symmetric strains with unit Lamé coefficients. -/
def elasticPair (B : OrthonormalBasis ι ℝ E) (L M : E →L[ℝ] E) :=
  dilation B L * dilation B M + 2 * ∑ i, ⟪strain L (B i),strain M (B i)⟫

theorem elastic_polarization (B : OrthonormalBasis ι ℝ E) (L M : E →L[ℝ] E) :
    elasticShape B (L+M) = elasticShape B L + elasticShape B M + 2 * elasticPair B L M := by
  have add : strain (L+M) = strain L + strain M := by
    unfold strain
    rw [map_add,add_add_add_comm,smul_add]
  have addap (x : E) : (strain L+strain M) x = strain L x + strain M x := rfl
  have hd : dilation B (L+M) = dilation B L + dilation B M := by
    simp only [dilation,add,addap,inner_add_left,Finset.sum_add_distrib]
  have hs : strainSquare B (L+M) = strainSquare B L + strainSquare B M +
      2 * ∑ i, ⟪strain L (B i),strain M (B i)⟫ := by
    unfold strainSquare
    rw [add,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [addap,norm_add_sq_real]
    ring
  unfold elasticShape elasticPair
  rw [hd,hs]
  ring

#print axioms elastic_polarization

end NonLocalLib.Kernel.Slicing
