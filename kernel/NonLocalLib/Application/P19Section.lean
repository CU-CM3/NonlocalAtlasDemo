module

public import NonLocalLib.Application.P19Slice
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Set NonLocalLib.Application.P19Slice
open scoped NNReal RealInnerProductSpace

/-!
# P19 · The one-dimensional upper bound with the boundary included

The zero extension on the entire line is used. Its finite jump set
must include the jumps created at any endpoints. Absolute continuity
is used on segments that avoid all those jumps.
-/

namespace NonLocalLib.Application.P19.Section

variable {h A B : ℝ} {f u : ℝ → ℝ}

-- claim: P19-t6-9@2
/-- Corrected Theorem 6.9. Absolute continuity off the jumps gives
the increment formula and square-integrability supplies all Fubini
and cost estimates. Restrict the integral to any section at the end. -/
theorem upper (D : Set ℝ) (J : Finset ℝ)
    (hh : 0 < h) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (mf : Measurable f) (hp : ∀ r : ℝ, 0 ≤ r → 0 ≤ f r)
    (ht : ∀ r : ℝ, 0 ≤ r → f r ≤ A*r) (hs : ∀ r : ℝ, 0 ≤ r → f r ≤ B)
    (mu : Measurable u) (hu : MemLp u 2 volume)
    (hd : MemLp (deriv u) 2 volume)
    (hac : ∀ a b : ℝ, a ≤ b → (∀ j ∈ J, j ∉ Icc a b) → AbsolutelyContinuousOnInterval u a b) :
    (∫ t in D, cost h f u t) ≤ A * (∫ t, deriv u t ^ 2) + J.card * B := by
  have hi (t : ℝ) : IntegrableOn (fun r => deriv u (t + r)) (Icc 0 h) := by
    have i := hd.comp_measurePreserving (measurePreserving_add_left volume t)
    exact (i.mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have hj (t : ℝ) : IntegrableOn (fun r => deriv u (t + r)^2) (Icc 0 h) :=
    (hd.integrable_sq.comp_add_left t).integrableOn
  have he (t : ℝ) (ht : ∀ j ∈ J, j ∉ Icc t (t+h)) :
      (∫ r in Icc 0 h, deriv u (t+r)) = u (t+h) - u t := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le hh.le,
      intervalIntegral.integral_comp_add_left (deriv u) t, add_zero]
    exact (hac _ _ (le_add_of_nonneg_right hh.le) ht).integral_deriv_eq_sub
  have hprod : Integrable (Function.uncurry (fun t r : ℝ => deriv u (t+r)^2))
      (volume.prod (volume.restrict (Icc 0 h))) := by
    apply (integrable_prod_iff' (((measurable_deriv u).comp
      (measurable_fst.add measurable_snd)).pow_const (2 : ℕ)).aestronglyMeasurable).mpr
    refine ⟨.of_forall fun r => hd.integrable_sq.comp_add_right r, ?_⟩
    change Integrable (fun r : ℝ => ∫ t, ‖deriv u (t+r)^2‖) _
    have eq (r : ℝ) : (∫ t, ‖deriv u (t+r)^2‖) = ∫ t, ‖deriv u t ^ 2‖ :=
      integral_add_right_eq_self (fun t => ‖deriv u t ^ 2‖) r
    simp_rw [eq]
    exact integrableOn_const measure_Icc_lt_top.ne
  have pos (t) : 0 ≤ h * ((u (t+h) - u t) / h)^2 := mul_nonneg hh.le (sq_nonneg _)
  have nonneg (t) : 0 ≤ cost h f u t := div_nonneg (hp _ (pos t)) hh.le
  have i : Integrable (cost h f u) := by
    have d := (hu.comp_measurePreserving (measurePreserving_add_right volume h)).sub hu
    have j := ((d.integrable_sq.div_const (h ^ 2)).const_mul h).const_mul A
    have m : Measurable (cost h f u) :=
      (mf.comp (measurable_const.mul ((((mu.comp (measurable_id.add_const h)).sub mu).div_const h).pow_const
        (2 : ℕ)))).div_const h
    apply (j.div_const h).mono' m.aestronglyMeasurable
    refine .of_forall fun t => ?_
    rw [Real.norm_of_nonneg (nonneg t)]
    have l := div_le_div_of_nonneg_right (ht _ (pos t)) hh.le
    rw [div_pow] at l
    unfold cost
    rw [div_pow]
    exact l
  refine (setIntegral_le_integral i (.of_forall nonneg)).trans ?_
  exact sliceUpper J hh ha hb ht hs hi hj he i hprod

#print axioms upper

end NonLocalLib.Application.P19.Section

end
