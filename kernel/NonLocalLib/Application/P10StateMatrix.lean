module

public import NonLocalLib.Application.P10StateComponents
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform force bounds, strong reconstruction and duality for matrices
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {V U Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {V' U' Z' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup U'] [NormedSpace ℝ U'] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']

variable {I : Type*} [Fintype I]
    {R : Bridge U V Z} {T : Bridge U' V' Z'} {D : Pairing R T}


def Consistent.matrix (A : I → I → Consistent R) : Consistent (R.vector I) where
  micro n := mat (fun i j => (A i j).micro n)
  regular := mat (fun i j => (A i j).regular)
  uniform := by
    choose c hc using fun i j => (A i j).uniform
    have hp (i j) := (norm_nonneg _).trans (hc i j 0)
    have ht (i) : 0 ≤ ∑ j, c i j := Finset.sum_nonneg fun j _ => hp i j
    refine ⟨∑ i, ∑ j, c i j,fun n =>
      ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => ht i) ?_⟩
    intro v
    apply (pi_norm_le_iff_of_nonneg
      (mul_nonneg (Finset.sum_nonneg fun i _ => ht i) (norm_nonneg _))).mpr
    intro i
    rw [mat_apply]
    apply (norm_sum_le _ _).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i => ∑ j, c i j)
        (fun j _ => ht j) (Finset.mem_univ i)) (norm_nonneg _))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => (((A i j).micro n).le_of_opNorm_le
      (hc i j n) _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (hp i j))
  strong u := by
    apply tendsto_pi_nhds.mpr
    intro i
    have h := tendsto_finsetSum Finset.univ (fun j _ => (A i j).strong (u j))
    simp only [Finset.sum_const_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [Pi.sub_apply,mat_apply,Finset.sum_sub_distrib]
    change _ = (∑ j, (A i j).micro n (R.sample n (u j))) -
      R.sample n (mat (fun i j => (A i j).regular) u i)
    rw [mat_apply,map_sum]

theorem Consistent.matrix_limit [CompleteSpace Z] (A : I → I → Consistent R) :
    (matrix A).effective = mat (fun i j => (A i j).effective) := by
  symm
  apply (matrix A).effective_unique
  intro u
  funext i
  change mat _ (component I R.embed u) i =
    R.embed (mat (fun i j => (A i j).regular) u i)
  simp only [mat_apply,component_apply,map_sum,compatible]

def Entry.matrix (A : I → I → Entry D) : Entry (D.vector I) where
  direct := Consistent.matrix fun i j => (A i j).direct
  dual := Consistent.matrix fun i j => (A j i).dual
  adjoint n v z := by
    change dots I D.bulk (mat (fun i j => (A i j).direct.micro n) v) z =
      dots I D.bulk v (mat (fun i j => (A j i).dual.micro n) z)
    simp only [dots_apply,mat_apply,map_sum,clm_sum,Entry.adjoint]
    rw [Finset.sum_comm]

end NonLocalLib.Application.P10.Periodic.State
