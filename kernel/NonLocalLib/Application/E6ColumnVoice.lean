module

public import NonLocalLib.Application.E6ColumnScale
public import NonLocalLib.Application.E6ColumnUnit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The scaled vertical mode at one horizontal frequency
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Column

open E5Harmonic
open scoped ContDiff ComplexConjugate

variable {σ τ a b : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2} {hτ : τ ∈ Ioo (0:ℝ) 2}
    {u v : ℝ → ℝ} {p q : Height}

theorem pairing (hσ : σ ∈ Ioo (0:ℝ) 2) (p q : Height) :
    inner ℂ (column hσ p) (column hσ q) =
      ((moment σ p.val q.val + moment σ (deriv p.val) (deriv q.val) : ℝ) : ℂ) := by
  simp only [column,WithLp.prod_inner_apply,same,moment,Complex.ofReal_add]

def voice (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) (a : ℝ) : Fiber :=
  Real.sqrt (a^σ) • column hσ (dilation a⁻¹ p)

theorem rescale (hσ : σ ∈ Ioo (0:ℝ) 2) (p q : Height) (ha : 0 < a) :
    inner ℂ (voice hσ p a) (voice hσ q a) =
      ((a^2 * moment σ p.val q.val + moment σ (deriv p.val) (deriv q.val) : ℝ) : ℂ) := by
  unfold voice
  rw [scalar,scalar,inner_smul_left,inner_smul_right,Complex.conj_ofReal,pairing,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← mul_assoc,Real.mul_self_sqrt (Real.rpow_nonneg ha.le _),
    change_height (inv_pos.mpr ha),change_height (inv_pos.mpr ha),dilated (inv_pos.mpr ha),
    dilated (inv_pos.mpr ha),multiply,mul_add,scale_moment _ ha,mul_left_comm,
    scale_moment _ ha,← mul_assoc,← mul_pow,inv_mul_cancel₀ ha.ne',one_pow,one_mul]

theorem square (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) (ha : 0 < a) :
    ‖voice hσ p a‖^2 = a^2 * moment σ p.val p.val + moment σ (deriv p.val) (deriv p.val) := by
  rw [← real_inner_self_eq_norm_sq,re_inner,rescale hσ p p ha,Complex.ofReal_re]

theorem unit_voice (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) (ha : 0 < a) :
    inner ℂ (unit hσ) (voice hσ p a) = ((Real.sqrt (a^σ) * (cost hσ * p.val 0) : ℝ) : ℂ) := by
  rw [voice,scalar,inner_smul_right,unit_pair,dilated (inv_pos.mpr ha)]
  simp only [mul_zero,Complex.ofReal_mul]

#print axioms rescale
#print axioms unit_voice

end Column

end NonLocalLib.Application.E6Continue
