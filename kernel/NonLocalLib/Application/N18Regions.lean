module

public import NonLocalLib.Application.N18Spatial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Norm estimates on the three integration ranges in (50)–(56). -/

@[expose] public section
noncomputable section
open MeasureTheory Set NonLocalLib.Kernel.Resolvent

namespace NonLocalLib.Application.N18Bounds.Spatial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T U P : E →L[ℝ] E} {f : E} {R : First T U P f} {S : Second T U P f}
  {h α β η F C : ℝ}

lemma low_integral {g : ℝ → E} {a B : ℝ} (hb : 0 < β) (ha : 0 < a)
    (bound : ∀ t ∈ Ioc 0 a, ‖g t‖ ≤ B) :
    ‖∫ t in (0:ℝ)..a, weighted β g t‖ ≤ a^(2*β)/(2*β) * B := by
  have it : IntervalIntegrable (fun t : ℝ => t^(2*β-1)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have u : ‖∫ t in (0:ℝ)..a, weighted β g t‖ ≤ ∫ t in (0:ℝ)..a, t^(2*β-1) * B := by
    apply intervalIntegral.norm_integral_le_of_norm_le ha.le _ (it.mul_const B)
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [weighted,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
    exact mul_le_mul_of_nonneg_left (bound t ht) (Real.rpow_nonneg ht.1.le _)
  rw [intervalIntegral.integral_mul_const,integral_rpow (Or.inl (by linarith)),
    sub_add_cancel,Real.zero_rpow (by positivity : 2*β ≠ 0),sub_zero] at u
  exact u

lemma power_factor {t : ℝ} (ht : 0 < t) (α β η D F : ℝ) :
    t^(2*β-1) * (t^2 * (t^(-1-α) * (D * (t^(-1-α+2*η) * F)))) =
      t^(-1+2*(β-α+η)) * (D * F) := by
  have hpow : t^(2*β-1) * t^2 * t^(-1-α) * t^(-1-α+2*η) = t^(-1+2*(β-α+η)) := by
    rw [← Real.rpow_two,← Real.rpow_add ht,← Real.rpow_add ht,← Real.rpow_add ht]
    congr 1
    ring
  rw [← hpow]
  ring

lemma Comparison.middle (D : Comparison R S h α η F C) (hh : 0 < h)
    (hc : 0 ≤ C) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    ‖weighted β R.difference t‖ ≤ t^(-1+2*(β-α+η)) * (C * scale h α * F) := by
  have pp := ht.1
  rw [weighted,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos ht.1 _),
    R.perturb ht,norm_smul,Real.norm_eq_abs,abs_of_pos (sq_pos_of_pos pp),
    ← power_factor ht.1]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((D.discrete t ht _).trans ?_) (sq_nonneg _)) (by positivity)
  exact mul_le_mul_of_nonneg_left ((D.elliptic _).trans
    (mul_le_mul_of_nonneg_left (D.regular t ht) (by unfold scale; positivity))) (by positivity)

lemma Comparison.range (D : Comparison R S h α η F C) (hh : 0 < h)
    (hc : 0 ≤ C) (ha : 0 < α) (hb : 0 < β) (hs : h ≤ 1) :
    ‖∫ t in h^(α/β)..(1:ℝ), weighted β R.difference t‖ ≤
      integralFactor h α β (β-α+η) * (C * scale h α * F) := by
  let k := -1+2*(β-α+η)
  have ht := Real.rpow_pos_of_pos hh (α/β)
  have he := Real.rpow_le_one hh.le hs (div_pos ha hb).le
  have it : IntervalIntegrable (fun t : ℝ => t^k) volume (h^(α/β)) 1 := by
    apply ContinuousOn.intervalIntegrable
    intro t p
    rw [uIcc_of_le he] at p
    exact (continuousAt_id.rpow_const (Or.inl (ht.trans_le p.1).ne')).continuousWithinAt
  rw [integralFactor,← intervalIntegral.integral_mul_const]
  apply intervalIntegral.norm_integral_le_of_norm_le he _ (it.mul_const _)
  exact Filter.Eventually.of_forall fun t h' => D.middle hh hc ⟨ht.trans h'.1,h'.2⟩

end NonLocalLib.Application.N18Bounds.Spatial
