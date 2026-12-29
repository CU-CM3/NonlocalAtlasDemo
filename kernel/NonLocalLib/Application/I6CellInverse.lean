module
public import NonLocalLib.Application.I6CellDirection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · local L² inverse inequality for both cell types of (5.5)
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

def cellCost (d k : ℕ) : ℝ := (d:ℝ) * (4 * rayCost d k)

theorem cell_nonneg (d k : ℕ) : 0 ≤ cellCost d k :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (ray_nonneg _ _))

theorem axis_sq (x : Plane d) (r : ℝ) :
    r^2 * ‖x‖^2 = ∑ i, (r * ⟪x,frame d i⟫)^2 := by
  simp_rw [mul_pow,← Finset.mul_sum]
  congr 1
  simpa only [Real.norm_eq_abs,sq_abs,real_inner_comm x] using
    ((frame d).sum_sq_norm_inner_right x).symm

/-- On a convex cell containing a closed ball of radius r, the estimate
depends on the dimension and polynomial degree only. No shape-specific
inverse bound or regularity of the continuous PDE is assumed. -/
theorem OnLines.inverse (hf : OnLines k f g) (K : Reference.Region d)
    {r : ℝ} (hr : 0 ≤ r) {z : Plane d} (hz : closedBall z r ⊆ K.cell) :
    r^2 * (∫ x in K.cell, ‖g x‖^2) ≤ cellCost d k * ∫ x in K.cell, f x ^ 2 := by
  have hi (i : Fin d) : Integrable (fun x => (r * ⟪g x,frame d i⟫)^2) (volume.restrict K.cell) :=
    ((continuous_const.mul (hf.gradient.inner continuous_const)).pow _).continuousOn.integrableOn_compact
      K.compact
  have hs (i : Fin d) := hf.direction K hr hz ((frame d).norm_eq_one i)
  rw [← integral_const_mul]
  simp_rw [axis_sq]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have hq := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] at hq
  exact hq

#print axioms cell_nonneg
#print axioms axis_sq
#print axioms OnLines.inverse

end NonLocalLib.Application.I6.Graded.Fifth.Inverse
