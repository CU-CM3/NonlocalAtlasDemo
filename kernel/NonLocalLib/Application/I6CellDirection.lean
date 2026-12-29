module
public import NonLocalLib.Application.I6CellSegments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · from a ball inside a cell to estimates for each partial derivative
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth.Inverse
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
open H7Continue Reference
variable {d N M : ℕ} {h C A ρ s Y γ K L R : ℝ}
  {ι σ : Type*} [Fintype ι] [DecidableEq ι] {T : Board d h C N ι σ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {B : Base (Lp ℝ 2 (baseVol T)) F}

open NonLocalLib.Kernel.PolynomialSample Metric
variable {k l : ℕ} {f w : Plane d → ℝ} {g q : Plane d → Plane d}

variable {z : Plane d} {r : ℝ}

theorem paired_rays (g : Plane d → Plane d) (z v x : Plane d) (r : ℝ) :
    (r * ⟪g x,v⟫)^2 ≤
      2 * (ray g (z + r • v) x ^ 2 + ray g (z - r • v) x ^ 2) := by
  have he : r * ⟪g x,v⟫ = ray g (z + r • v) x - ray g (z - r • v) x := by
    simp only [ray,inner_sub_right,inner_add_right,real_inner_smul_right]
    ring
  rw [he]
  nlinarith only [sq_nonneg (ray g (z + r • v) x + ray g (z - r • v) x)]

theorem OnLines.direction (hf : OnLines k f g) (K : Reference.Region d)
    (hr : 0 ≤ r) (hz : closedBall z r ⊆ K.cell) {v : Plane d} (hv : ‖v‖ = 1) :
    (∫ x in K.cell, (r * ⟪g x,v⟫)^2) ≤ 4 * rayCost d k * ∫ x in K.cell, f x ^ 2 := by
  have hp : z + r • v ∈ K.cell := hz (by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,hv,mul_one,
      Real.norm_of_nonneg hr])
  have hm : z - r • v ∈ K.cell := hz (by
    rw [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,
      norm_smul,hv,mul_one,Real.norm_of_nonneg hr])
  have hi (w : Plane d) : Integrable (fun x => ray g w x ^ 2) (volume.restrict K.cell) :=
    ((ray_cont hf.gradient w).pow 2).continuousOn.integrableOn_compact K.compact
  have hi' : Integrable (fun x => (r * ⟪g x,v⟫)^2) (volume.restrict K.cell) :=
    ((continuous_const.mul (hf.gradient.inner continuous_const)).pow _).continuousOn.integrableOn_compact
      K.compact
  have hn : Integrable (fun x => ray g (z+r • v) x ^ 2 + ray g (z-r • v) x ^ 2)
      (volume.restrict K.cell) := (hi _).add (hi _)
  have hu : Integrable (fun x => 2 * (ray g (z+r • v) x ^ 2 + ray g (z-r • v) x ^ 2))
      (volume.restrict K.cell) := hn.const_mul 2
  apply (integral_mono hi' hu (fun x => paired_rays g z v x r)).trans
  rw [integral_const_mul,integral_add (hi _) (hi _)]
  exact (mul_le_mul_of_nonneg_left (add_le_add (hf.ray_bound K hp) (hf.ray_bound K hm))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

#print axioms paired_rays
#print axioms OnLines.direction

end NonLocalLib.Application.I6.Graded.Fifth.Inverse
