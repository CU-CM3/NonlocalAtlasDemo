module

public import NonLocalLib.Application.C9ScaleIdentify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Bessel map gains a full fractional gradient in Lp
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Scale
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


def powerOp (n : ℕ) (a : ℝ) := act (ratio (n:=n) a)

theorem ratio_sym (ha : 0 ≤ a) : Symbol (ratio (n:=n) a) where
  nonneg := zero_le_one
  measurable := by unfold ratio base freqSq; fun_prop
  le ξ := by
    have hx : base ξ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
    rw [ratio,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx) _)]
    exact Real.rpow_le_one (sub_nonneg.mpr hx) (sub_le_self 1 (base_pos ξ).le) ha
  symmetry ξ := by simp [ratio,base,freqSq]

theorem power_bound (n : ℕ) [NeZero n] (ha : 0 ≤ a) (hl : a ≤ 1) (hr : 1 ≤ r) :
    Bounded (powerOp n a) r 2 := by
  intro U hu
  have e : powerOp n a U = residual a U := by
    apply trans_inj
    apply Lp.ext
    filter_upwards [(ratio_sym ha).apply U,residual_ae ha hl U] with x h h'
    exact h.trans h'.symm
  rw [e]
  exact residual_size ha hl hr hu

theorem unit_diff (ξ : X) : 1-base ξ = freqSq ξ/(1+freqSq ξ) := by
  have hp : 0 < 1+freqSq ξ := by unfold freqSq;positivity
  unfold base
  field_simp
  ring

theorem freq_half (ξ : X) (s : ℝ) : freqSq ξ ^ (s/2) = Dirichlet.order s ξ := by
  have hp : 0 ≤ 2*π*‖ξ‖ := by positivity
  rw [freqSq,← Real.rpow_natCast_mul hp,Dirichlet.order]
  norm_num
  rw [show 2*(s/2) = s by ring]

theorem forward_symbol (s : ℝ) (j : Fin n) (ξ : X) :
    entry s j ξ = - (rieszM j ξ * ratio (s/2) ξ) := by
  have hp : 0 < 1+freqSq ξ := by unfold freqSq;positivity
  rw [entry,ratio,unit_diff,Real.div_rpow (show 0 ≤ freqSq ξ from sq_nonneg _) hp.le,freq_half,bessel,mask,Real.rpow_neg hp.le,
    div_eq_mul_inv (Dirichlet.order s ξ),Complex.ofReal_mul,derivSymbol,rieszM,Dirichlet.order]
  ring

def componentD (s : ℝ) (j : Fin n) := act (entry s j)

theorem fwd (hs : 0 < s) (j : Fin n) (U : Field n) :
    componentD s j U = - R j (powerOp n (s/2) U) := by
  apply trans_inj
  rw [map_neg]
  apply Lp.ext
  filter_upwards [(entry_symbol hs.le j).apply U,(r_symbol j).apply (powerOp n (s/2) U),
    Lp.coeFn_neg (trans n (R j (powerOp n (s/2) U))),
    (ratio_sym (half_pos hs).le).apply U] with ξ h1 h2 h3 h4
  rw [componentD,h1,h3,Pi.neg_apply,R,h2,powerOp,h4,forward_symbol,neg_mul,mul_assoc]

end NonLocalLib.Application.C9.Scale
