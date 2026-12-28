module

public import NonLocalLib.Application.I6FifthCollar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An interior approximation with an explicit boundary penalty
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
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
variable {τ : Measure (Plane d)}
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable {L δ : ℝ} (O : Ordinary T τ G)

namespace Ordinary

def penalty (δ : ℝ) (w : G) := δ * ‖O.trace w‖^2 + δ^2 * ‖w‖^2

theorem penalty_nonneg (hd : 0 < δ) (w : G) : 0 ≤ O.penalty δ w := by
  unfold penalty
  positivity

theorem trace_sq (f : Field d) :
    ‖O.trace (O.smooth (First.lift f))‖^2 = ∫ x, ‖f.u x‖^2 ∂τ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]
  apply integral_congr_ae
  filter_upwards [O.trace_smooth (First.lift f)] with x hx
  rw [hx]
  rfl

theorem weighted (R : Collar T τ L δ) (hL : 1 ≤ L) (hd : 0 < δ) (f : Field d) :
    (∫ x, mask R.cut δ x * ‖f.u x‖^2 ∂baseVol T) ≤
      2*L^4 * O.penalty δ (O.smooth (First.lift f)) := by
  apply (R.weighted hL hd f).trans
  rw [penalty,O.trace_sq,O.smooth_sq]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (integral_nonneg fun _ => sq_nonneg _)) (sq_nonneg _))) (by positivity)

end Ordinary

namespace Collar
variable (R : Collar T τ L δ)

theorem mask_int (f : Field d) :
    Integrable (fun x => mask R.cut δ x * ‖f.u x‖^2) (baseVol T) := by
  have hc : Continuous (mask R.cut δ) := ((continuous_const.sub R.cut.cont).pow 2).add
    (continuous_const.mul (R.cut.cgrad.norm.pow 2))
  exact (hc.mul (f.cont.norm.pow 2)).continuousOn.integrableOn_compact (compact_body T)

theorem read_cost (f : Field d) :
    δ^2 * ‖readField T (product R.cut f).cgrad‖^2 ≤ 2 *
      (δ^2 * ‖readField T f.cgrad‖^2 + ∫ x, mask R.cut δ x * ‖f.u x‖^2 ∂baseVol T) := by
  have hi (g : Field d) : Integrable (fun x => ‖g.grad x‖^2) (baseVol T) :=
    (g.cgrad.norm.pow 2).continuousOn.integrableOn_compact (compact_body T)
  rw [read_sq,read_sq]
  change δ^2 * (∫ x, ‖(product R.cut f).grad x‖^2 ∂baseVol T) ≤
    2 * (δ^2 * (∫ x, ‖f.grad x‖^2 ∂baseVol T) + _)
  rw [← integral_const_mul,← integral_const_mul (δ^2),
    ← integral_add ((hi f).const_mul _) (R.mask_int f),← integral_const_mul]
  exact integral_mono ((hi _).const_mul _) ((((hi f).const_mul _).add (R.mask_int f)).const_mul _)
    (fun x => product_cost R.cut f δ x (R.size x))

theorem read_size (f : Field d) :
    ‖readField T (product R.cut f).cont‖^2 ≤ ‖readField T f.cont‖^2 := by
  rw [norm_sq_int,norm_sq_int]
  apply integral_mono_ae (l2_sq _) (l2_sq _)
  filter_upwards [read_ae T (product R.cut f).cont,read_ae T f.cont] with x hx hy
  rw [hx,hy]
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖R.cut.u x * f.u x‖ ≤ ‖f.u x‖
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (R.size x)

theorem read_error (f : Field d) :
    ‖readField T f.cont - readField T (product R.cut f).cont‖^2 ≤
      ∫ x, mask R.cut δ x * ‖f.u x‖^2 ∂baseVol T := by
  rw [norm_sq_int]
  apply integral_mono_ae (l2_sq _) (R.mask_int f)
  filter_upwards [read_ae T (product R.cut f).cont,read_ae T f.cont,
    Lp.coeFn_sub (readField T f.cont) (readField T (product R.cut f).cont)] with x hx hy he
  rw [he,Pi.sub_apply,hx,hy]
  exact product_error R.cut f δ x

#print axioms read_error
#print axioms read_cost

end Collar

end NonLocalLib.Application.I6.Graded.Fifth
