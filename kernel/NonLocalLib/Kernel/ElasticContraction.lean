module
public import NonLocalLib.Kernel.SymmetricTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the three index pairings in the fourth moment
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

def pairing4 (x y u v : E) :=
  ⟪x,y⟫ * ⟪u,v⟫ + ⟪x,u⟫ * ⟪y,v⟫ + ⟪y,u⟫ * ⟪x,v⟫

omit [MeasurableSpace E] [BorelSpace E] in
theorem row_contract (B : OrthonormalBasis ι ℝ E) (L : E →L[ℝ] E) (i : ι) :
    (∑ j, pairing4 (strain L (B i)) (B i) (strain L (B j)) (B j)) =
      ⟪strain L (B i),B i⟫ * dilation B L + 2 * ‖strain L (B i)‖^2 := by
  have diag : (∑ j, ⟪strain L (B i),strain L (B j)⟫ * ⟪B i,B j⟫) =
      ‖strain L (B i)‖^2 := by
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,B.orthonormal.1 i,one_pow,mul_one]
    · intro j _ h
      rw [B.orthonormal.inner_eq_zero h.symm,mul_zero]
    simp
  have cross : (∑ j, ⟪B i,strain L (B j)⟫ * ⟪strain L (B i),B j⟫) =
      ‖strain L (B i)‖^2 := by
    rw [← B.sum_sq_inner_left]
    apply Finset.sum_congr rfl
    intro j _
    rw [← strain_pair,sq]
  unfold pairing4
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,diag,cross,dilation]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem trace_contract (B : OrthonormalBasis ι ℝ E) (L : E →L[ℝ] E) :
    (∑ i, ∑ j, pairing4 (strain L (B i)) (B i) (strain L (B j)) (B j)) =
      elasticShape B L := by
  simp_rw [row_contract]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,elasticShape,strainSquare,
    dilation,sq]

#print axioms row_contract
#print axioms trace_contract

end NonLocalLib.Kernel.Slicing
