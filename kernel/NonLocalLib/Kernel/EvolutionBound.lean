module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A weighted energy estimate for a time-dependent bilinear form

The multiplier exp(−2Lt) eliminates the lower-order loss in the
Gårding inequality, without assuming smallness of that loss or
regularity of the coefficients in time. The weighted Green identity
is supplied by the evolution space.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace NonLocalLib.Kernel.Evolution

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {m L M T : ℝ}

def weight (L t : ℝ) := Real.exp (-2 * L * t)

def tested (J : E →L[ℝ] H) (L : ℝ) (u : ℝ → E)
    (D : ℝ → (E →L[ℝ] ℝ)) (t : ℝ) :=
  weight L t * (2 * D t (u t) - 2 * L * ‖J (u t)‖ ^ 2)

def total {F : Type*} [NormedAddCommGroup F] (T : ℝ) (v : ℝ → F) :=
  ∫ t in Ioo 0 T, ‖v t‖ ^ 2

theorem pointwise (J : E →L[ℝ] H) (B : E →L[ℝ] (E →L[ℝ] ℝ))
    (hm : 0 < m) (hL : 0 ≤ L) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (coercive : ∀ x, m * ‖x‖ ^ 2 - L * ‖J x‖ ^ 2 ≤ B x x)
    {u : E} {D f : (E →L[ℝ] ℝ)} (weak : D + B u = f) :
    m * (weight L t * (2 * D u - 2 * L * ‖J u‖ ^ 2)) ≤
      ‖f‖ ^ 2 - weight L T * m ^ 2 * ‖u‖ ^ 2 := by
  have pos : 0 ≤ weight L t := (Real.exp_pos _).le
  have le : weight L t ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hL) ht.1.le)
  have rev : weight L T ≤ weight L t :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2.le
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hL))
  have pairing : D u + B u u ≤ ‖f‖ * ‖u‖ := by
    change (D + B u) u ≤ _
    rw [weak]
    exact (le_abs_self _).trans (f.le_opNorm u)
  have bound : m * (2 * D u - 2 * L * ‖J u‖ ^ 2) ≤ ‖f‖ ^ 2 - m ^ 2 * ‖u‖ ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left pairing hm.le,
      mul_le_mul_of_nonneg_left (coercive u) hm.le, sq_nonneg (‖f‖ - m * ‖u‖)]
  linarith only [mul_le_mul_of_nonneg_left bound pos,
    mul_le_mul_of_nonneg_right le (sq_nonneg ‖f‖),
    mul_le_mul_of_nonneg_right rev (mul_nonneg (sq_nonneg m) (sq_nonneg ‖u‖))]

theorem derivative (B : E →L[ℝ] (E →L[ℝ] ℝ))
    (bound : ‖B‖ ≤ M) {u : E} {D f : (E →L[ℝ] ℝ)} (weak : D + B u = f) :
    ‖D‖ ^ 2 ≤ 2 * ‖f‖ ^ 2 + 2 * M ^ 2 * ‖u‖ ^ 2 := by
  have h : ‖D‖ ≤ ‖f‖ + M * ‖u‖ := by
    calc
      ‖D‖ = ‖f - B u‖ := by rw [← weak, add_sub_cancel_right]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl
        ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))))
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖f‖ - M * ‖u‖)]

/-- Integrate the energy and the derivative bounds. D denotes the
dual-valued time derivative and x the initial trace in the pivot H. -/
theorem estimate (J : E →L[ℝ] H) (B : ℝ → E →L[ℝ] (E →L[ℝ] ℝ))
    (hm : 0 < m) (hL : 0 ≤ L)
    (bounded : ∀ t ∈ Ioo 0 T, ‖B t‖ ≤ M)
    (lower : ∀ t ∈ Ioo 0 T, ∀ v, m * ‖v‖ ^ 2 - L * ‖J v‖ ^ 2 ≤ B t v v)
    (u : ℝ → E) (D f : ℝ → (E →L[ℝ] ℝ)) (x : H)
    (hu : IntegrableOn (fun t => ‖u t‖ ^ 2) (Ioo 0 T))
    (hd : IntegrableOn (fun t => ‖D t‖ ^ 2) (Ioo 0 T))
    (hf : IntegrableOn (fun t => ‖f t‖ ^ 2) (Ioo 0 T))
    (ht : IntegrableOn (tested J L u D) (Ioo 0 T))
    (green : -‖x‖ ^ 2 ≤ ∫ t in Ioo 0 T, tested J L u D t)
    (weak : ∀ᵐ t ∂volume.restrict (Ioo 0 T), D t + B t (u t) = f t) :
    total T u + total T D ≤
      (1 + 2 * M ^ 2) * ((total T f + m * ‖x‖ ^ 2) / (weight L T * m ^ 2)) +
        2 * total T f := by
  have hc := mul_pos (show 0 < weight L T from Real.exp_pos _) (sq_pos_of_pos hm)
  have main : total T u ≤ (total T f + m * ‖x‖ ^ 2) / (weight L T * m ^ 2) := by
    have step : (∫ t in Ioo 0 T, m * tested J L u D t) ≤
        ∫ t in Ioo 0 T, ‖f t‖ ^ 2 - weight L T * m ^ 2 * ‖u t‖ ^ 2 := by
      apply integral_mono_ae (ht.integrable.const_mul _)
        (hf.integrable.sub (hu.integrable.const_mul _))
      filter_upwards [ae_restrict_mem measurableSet_Ioo, weak] with t ht' eq
      exact pointwise J (B t) hm hL ht' (lower t ht') eq
    rw [integral_const_mul, integral_sub hf.integrable (hu.integrable.const_mul _),
      integral_const_mul] at step
    rw [le_div_iff₀ hc]
    unfold total
    linarith only [step, mul_le_mul_of_nonneg_left green hm.le]
  have dual : total T D ≤ 2 * total T f + 2 * M ^ 2 * total T u := by
    have step : (∫ t in Ioo 0 T, ‖D t‖ ^ 2) ≤
        ∫ t in Ioo 0 T, 2 * ‖f t‖ ^ 2 + 2 * M ^ 2 * ‖u t‖ ^ 2 := by
      apply integral_mono_ae hd.integrable
        ((hf.integrable.const_mul _).add (hu.integrable.const_mul _))
      filter_upwards [ae_restrict_mem measurableSet_Ioo, weak] with t ht' eq
      exact derivative (B t) (bounded t ht') eq
    rw [integral_add (hf.integrable.const_mul _) (hu.integrable.const_mul _),
      integral_const_mul, integral_const_mul] at step
    exact step
  linarith only [dual, mul_le_mul_of_nonneg_left main
    (show 0 ≤ 1 + 2 * M ^ 2 from by positivity)]

end NonLocalLib.Kernel.Evolution
