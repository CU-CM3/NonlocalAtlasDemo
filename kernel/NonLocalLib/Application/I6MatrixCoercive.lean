module

public import NonLocalLib.Application.I6MatrixDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Second-order coercivity for variable matrices

Sum the mixed-minor calculation, with no diagonal restriction and without replacing the ellipticity ratio by a perturbation condition.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open Metric NonLocalLib.Kernel BoxFlux
open H7Continue Reference
open scoped NNReal ContDiff

variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
local notation "dx" => NonLocalLib.Kernel.BoxFlux.deriv

theorem triple_base {g : Fin d → Fin d → Fin d → Plane d → ℝ}
    (hg : ∀ i j k, Continuous (g i j k)) (T : Board d h C N ι σ) :
    (∫ x, ∑ i, ∑ j, ∑ k, g i j k x ∂baseVol T) =
    ∑ i, ∑ j, ∑ k, ∫ x, g i j k x ∂baseVol T := by
  rw [integral_finsetSum _ (fun i _ => onBase T (continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ => hg i j k))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => onBase T (continuous_finsetSum _ fun k _ => hg i j k))]
  exact Finset.sum_congr rfl fun j _ => sum_base T (hg i j)

namespace Form.Entries
variable {D : Form T B A} (M : D.Entries) {E : Axes d}
    {f : Field d} (p : E.Test f.u) (hx : E.region T)

include p hx in
theorem lower :
    mass T (traceD f.u)^2 ≤ A *
      ∑ i, ∑ j, ∑ k, ∫ x, M.rowCost f i j k x ∂baseVol T := by
  rw [← triple_base (M.row_cont p),← p.integrated_identity hx,← integral_const_mul]
  have hr : Continuous (fun x => ∑ i, ‖rowD f.u i x‖^2) := by
    simp_rw [← plane_sq]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (p.second i j).pow 2
  apply integral_mono_ae (onBase T hr) ((onBase T (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
      M.row_cont p i j k)).const_mul _)
  filter_upwards [D.elliptic,ae_restrict_mem (compact_body T).measurableSet] with x he hy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi := he (rowD f.u i x)
  rw [real_inner_comm,M.matchOn _ hy] at hi
  exact hi

include p in
theorem collect :
    (∑ i, ∑ j, ∑ k, ∫ x, M.diagCost f i j k x ∂baseVol T) =
      ∫ x, M.contraction f x * traceD f.u x ∂baseVol T := by
  rw [← triple_base (M.diagonal_cont p)]
  apply integral_congr_ae
  filter_upwards with x
  rw [traceD,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [contraction,Finset.sum_mul,mul_assoc,diagCost]

include p hx in
theorem coercive (ha : 1 ≤ A) :
    mass T (traceD f.u)^2 ≤ A * ((∫ x, M.contraction f x * traceD f.u x ∂baseVol T) +
       (d:ℝ)^3 * (2*M.l*mass T (traceD f.u)*‖readField T f.cgrad‖)) := by
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
      Finset.sum_le_sum (s:=Finset.univ) fun k _ => M.term p hx i j k
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,M.collect p] at hs
  refine (M.lower p hx).trans (mul_le_mul_of_nonneg_left (hs.trans_eq ?_) (zero_le_one.trans ha))
  ring

#print axioms coercive

end Form.Entries

end NonLocalLib.Application.I6.Graded.Fifth
