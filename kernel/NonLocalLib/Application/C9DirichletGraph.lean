module

public import NonLocalLib.Application.C9DirichletParseval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control of the L² parameter by the graph norm
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n


theorem lower_weight (hs : 0 ≤ s) (hl : s ≤ 1) (ξ : X) (z : ℂ) :
    ‖z‖^2 ≤ ‖bessel s ξ*z‖^2+order s ξ^2*‖bessel s ξ*z‖^2 := by
  have h : 0 ≤ freqSq ξ := sq_nonneg _
  have hh := Real.rpow_add_le_add_rpow zero_le_one h hs hl
  rw [one_rpow] at hh
  have hw : 1 ≤ (1+order s ξ ^ 2)*mask s ξ ^ 2 := by
    rw [order_sq,mask_sq,← div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr hh
  rw [← one_add_mul,bessel,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) hw

theorem graph_le (hs : 0 < s) (hl : s ≤ 1) (u : Field n) :
    ‖u‖^2 ≤ ‖J n s u‖^2+‖D n s u‖^2 := by
  have hi := energy hs (gradient hs.le u)
  have it (w : Spectrum n) : Integrable (fun ξ => ‖w ξ‖^2) :=
    (Lp.memLp _).integrable_norm_pow (by norm_num)
  rw [← trans_sq u,← trans_sq (J n s u),sq_real,sq_real,hi.2,
    ← integral_add (it _) hi.1]
  apply integral_mono_ae (it _) ((it _).add hi.1)
  filter_upwards [(bessel_symbol hs.le).apply u] with ξ hξ
  simp only [Pi.add_apply,J,hξ]
  exact lower_weight hs.le hl ξ _

end NonLocalLib.Application.C9.Dirichlet
