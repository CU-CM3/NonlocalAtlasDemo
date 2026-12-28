module

public import NonLocalLib.Application.I6FifthIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing a physical interpolation discrepancy over the grid
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

namespace Physical
variable (P : Physical T A ρ)
include P

theorem sum_sq {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (z : Lp G 2 (baseVol T)) (a : ℝ) (g : ι → Plane d → ℝ)
    (hc : ∀ i, Continuous (g i)) (nn : ∀ i x, 0 ≤ g i x)
    (bound : ∀ i, ∀ᵐ x ∂volume.restrict (piece T i), a * ‖z x‖^2 ≤ g i x) :
    a * ‖z‖^2 ≤ A * ρ * ∑ i, (T.K i).R.avg (g i) := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).mp (Lp.memLp z)
  rw [norm_sq_int,P.split hi,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hj : Integrable (fun x => a * ‖z x‖^2) (volume.restrict (piece T i)) := by
    rw [← baseVol_piece]
    exact (hi.const_mul a).integrableOn
  rw [← integral_const_mul]
  apply (integral_mono_ae hj ((hc i).continuousOn.integrableOn_compact (compact_piece T i))
    (bound i)).trans
  rw [← average_recover]
  exact mul_le_mul_of_nonneg_right (P.upper i) ((T.K i).R.avg_nonneg (nn i))

theorem grad_total (f : Field d) :
    ρ * T.totalGrad f ≤ A * ‖readField T f.cgrad‖^2 := by
  rw [read_sq]
  exact P.lower_sum (f.cgrad.norm.pow 2) (fun _ => sq_nonneg _)

theorem hessian_total (f : Field d) :
    ρ * T.mass f ≤ A * ∫ x in body T, ‖f.Hess x‖^2 :=
  P.lower_sum (f.smooth.norm.pow 2) (fun _ => sq_nonneg _)

#print axioms sum_sq
#print axioms grad_total
#print axioms hessian_total

end Physical

end NonLocalLib.Application.I6.Graded.Fifth
