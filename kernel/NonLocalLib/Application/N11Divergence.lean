module
public import NonLocalLib.Application.N11FluxSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N11 · The sign and factor of the inward boundary kernel
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical.Normal
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing
open scoped ContDiff
variable {d : ℕ} {x y : Space d} {t : ℝ}

def dir (i : Fin d) : Space d := EuclideanSpace.single i 1

theorem dir_norm (i : Fin d) : ‖dir i‖ = 1 := by
  rw [dir,EuclideanSpace.single,PiLp.norm_single,norm_one]

theorem coord (i : Fin d) (v : Space d) : ⟪dir i,v⟫ = v i := by
  rw [dir,EuclideanSpace.inner_single_left,map_one,one_mul]

theorem contraction (v w : Space d) :
    ∑ i, ⟪v,dir i⟫ * ⟪dir i,w⟫ = ⟪v,w⟫ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (dir i) v,coord,coord,Real.inner_apply]

theorem sum_factor (t : ℝ) (hn : x ≠ y) :
    (∑ i : Fin d, factor (dir i) t x y) = t := by
  have hs : ∑ i : Fin d, ⟪dir i,x-y⟫^2 = ‖x-y‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← contraction]
    apply Finset.sum_congr rfl
    intro i _
    rw [sq,real_inner_comm (x-y)]
  have hp := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))
  unfold factor
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,hs,mul_div_cancel_right₀ _ hp,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem divergence (t : ℝ) (b : ContDiffBump x) (hy : b.rOut < dist y x) :
    (∑ i : Fin d, slope (dir i) t b y) = t * (dist x y ^ ((d:ℝ)+t))⁻¹ := by
  simp_rw [explicit (dir_norm _) t b hy]
  rw [← Finset.sum_mul,sum_factor t (dist_pos.mp (b.rOut_pos.trans hy)).symm,kernel_eq]

#print axioms dir_norm
#print axioms coord
#print axioms contraction
#print axioms sum_factor
#print axioms divergence

end NonLocalLib.Application.N11.Critical.Normal
