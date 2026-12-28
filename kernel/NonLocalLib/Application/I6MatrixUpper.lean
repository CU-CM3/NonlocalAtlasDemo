module

public import NonLocalLib.Application.I6MatrixCoercive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Upper bound on the full matrix contraction

Test the contraction with itself. Only finitely many entries and the actual Lipschitz bound on the base enter.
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

theorem double_base {g : Fin d → Fin d → Plane d → ℝ}
    (hg : ∀ i j, Continuous (g i j)) (T : Board d h C N ι σ) :
    (∫ x, ∑ i, ∑ j, g i j x ∂baseVol T) = ∑ i, ∑ j, ∫ x, g i j x ∂baseVol T := by
  rw [integral_finsetSum _ (fun i _ => onBase T (continuous_finsetSum _ fun j _ => hg i j))]
  exact Finset.sum_congr rfl fun i _ => sum_base T (hg i)

theorem double_bound {g : Fin d → Fin d → ℝ} {b : ℝ} (h : ∀ i j, |g i j| ≤ b) :
    |∑ i, ∑ j, g i j| ≤ (d:ℝ)^2 * b := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h' := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (s:=Finset.univ) fun j _ => h i j)
  apply h'.trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

namespace Form.Entries
variable {D : Form T B A} (M : D.Entries) {E : Axes d}
    {f : Field d} (p : E.Test f.u) (hx : E.region T)

include p hx in
theorem upper : ‖readField T (M.contraction_cont p)‖ ≤
    (d:ℝ)^2*M.R₀*mass T (traceD f.u) := by
  let g := M.contraction f
  have hc : Continuous g := M.contraction_cont p
  have he (j k) : Continuous (fun x => M.a j k x * dx j (dx k f.u) x * g x) :=
    ((M.lip j k).continuous.mul (p.second j k)).mul hc
  have hh (j k) : |∫ x, M.a j k x * dx j (dx k f.u) x * g x ∂baseVol T| ≤
      M.R₀ * (mass T (traceD f.u)*mass T g) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((mixed_bound T (p.second j k) hc).trans
      (mul_le_mul_of_nonneg_right (p.entry hx j k) (mass_nn T _))) M.nn)
    rw [← integral_const_mul,← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae (onBase T (he j k)).norm
      ((onBase T ((p.second j k).mul hc).abs).const_mul _)
    filter_upwards [ae_restrict_mem (compact_body T).measurableSet] with x hx
    change ‖M.a j k x * dx j (dx k f.u) x * g x‖ ≤ M.R₀ * |dx j (dx k f.u) x * g x|
    rw [mul_assoc,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (M.bound _ _ x hx) (abs_nonneg _)
  have hu : mass T g ^ 2 ≤ (d:ℝ)^2 * (M.R₀ * (mass T (traceD f.u)*mass T g)) := by
    rw [mass_sq]
    apply (le_abs_self _).trans
    have heq (x) : g x ^ 2 = ∑ j, ∑ k, M.a j k x * dx j (dx k f.u) x * g x := by
      rw [pow_two,show g x * g x = M.contraction f x * g x from rfl]
      conv_lhs => lhs; unfold contraction
      simp only [Finset.sum_mul]
    simp_rw [heq]
    rw [double_base he T]
    exact double_bound hh
  rw [mass_read]
  rcases (mass_nn T g).eq_or_lt with h|h
  · change mass T g ≤ _
    rw [← h]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) M.nn) (mass_nn T _)
  apply (mul_le_mul_iff_left₀ h).mp
  change mass T g * mass T g ≤ _
  linarith only [hu]

#print axioms upper

end Form.Entries

end NonLocalLib.Application.I6.Graded.Fifth
