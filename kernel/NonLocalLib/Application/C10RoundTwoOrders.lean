module

public import NonLocalLib.Application.C10
public import NonLocalLib.Kernel.Increment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.Fractional NonLocalLib.Kernel.Increment
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.C10

variable {n : ℕ} [NeZero n] {s b : ℝ} {f : Space n → ℝ}

/-- A near-field kernel with effective order b + 1 − s, and a far-field one
of order b. Their integrals give a bound independent of f. -/
def lowerBoundKernel (n : ℕ) (s b : ℝ) (z : Space n) : ℝ :=
  majorant (Module.finrank ℝ (Space n)) 1 (b + 1 - s) 1 0 ‖z‖ +
  majorant (Module.finrank ℝ (Space n)) 1 b 0 1 ‖z‖

-- claim: C10-t3-32@1
/-- Theorem 3.32, from the L¹ translation estimate of order s to the
Gagliardo bound at every lower order. D must dominate the L¹ norm and
the translation constant. Deriving that estimate for BV of order s and
evaluating the dimensional constant in (3.37) remain separate. -/
theorem lowerOrder (hb : 0 < b) (hbs : b < s) (hs : s < 1)
    (hm : Measurable f) (hf : Integrable f) {D : ℝ}
    (hn : (∫ x, ‖f x‖) ≤ D)
    (ht : ∀ z : Space n, ‖z‖ ≤ 1 → (∫ x, ‖diff f z x‖) ≤ D * ‖z‖ ^ s) :
    Integrable (lowerBoundKernel n s b) ∧
    Integrable (jump b f) (volume.prod volume) ∧
    seminorm b f ≤ D * ∫ z, lowerBoundKernel n s b z := by
  have hi : Integrable (lowerBoundKernel n s b) :=
    (majorant_integrable (by linarith : 0 < b + 1 - s) (by linarith) 1 1 0).add
      (majorant_integrable hb (by linarith) 1 0 1)
  have hw (z : Space n) : 0 ≤ weight b z := Real.rpow_nonneg (norm_nonneg _) _
  have hj (x z : Space n) : 0 ≤ jump b f (x,z) := mul_nonneg (abs_nonneg _) (hw z)
  have hx (z : Space n) : Integrable (fun x => jump b f (x,z)) := by
    simpa only [jump, diff, Real.norm_eq_abs] using ((integrable_diff hf z).norm.mul_const (weight b z))
  have hJ : StronglyMeasurable (jump b f) := by
    have hu : Measurable (fun p : Space n × Space n => f (p.1 + p.2) - f p.1) :=
      (hm.comp (measurable_fst.add measurable_snd)).sub (hm.comp measurable_fst)
    have hv : Measurable (fun p : Space n × Space n => weight b p.2) :=
      (measurable_norm.comp measurable_snd).pow measurable_const
    unfold jump
    simp_rw [← Real.norm_eq_abs]
    exact (hu.norm.mul hv).stronglyMeasurable
  have bd (z : Space n) : (∫ x, jump b f (x,z)) ≤ D * lowerBoundKernel n s b z := by
    rw [show (∫ x, jump b f (x,z)) = (∫ x, ‖diff f z x‖) * weight b z by
      simp only [diff, jump, Real.norm_eq_abs, integral_mul_const]]
    by_cases h : ‖z‖ ≤ 1
    · refine (mul_le_mul_of_nonneg_right (ht z h) (hw z)).trans_eq ?_
      by_cases hz : z = 0
      · simp [hz, lowerBoundKernel, majorant, Real.zero_rpow (hb.trans hbs).ne']
      have hp := norm_pos_iff.mpr hz
      simp only [weight, lowerBoundKernel, majorant, ite_eq_left h, one_mul, zero_mul, add_zero,
        mul_assoc, ← Real.rpow_add hp]
      rw [mul_comm ‖z‖ (‖z‖ ^ _), ← Real.rpow_add_one hp.ne']
      ring_nf
    · refine (mul_le_mul_of_nonneg_right ((diff_bound hf z).trans
        (mul_le_mul_of_nonneg_left hn (by norm_num))) (hw z)).trans_eq ?_
      simp only [weight, lowerBoundKernel, majorant, ite_eq_right h]
      ring
  have hp : Integrable (jump b f) (volume.prod volume) := by
    apply (integrable_prod_iff' hJ.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hx, ?_⟩
    apply (hi.const_mul D).mono' hJ.norm.integral_prod_left'.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [Real.norm_of_nonneg (hj _ _)]
    exact bd z
  refine ⟨hi, hp, ?_⟩
  rw [seminorm, integral_prod_symm _ hp, ← integral_const_mul]
  exact integral_mono hp.integral_prod_right (hi.const_mul D) bd
#print axioms lowerOrder

-- claim: C10-t3-26@1
/-- Theorem 3.26, exclusion of an L¹ density once the stated atomic
derivative has been identified. Integrating that density on each Borel set
would recover the signed point masses. Testing a singleton contradicts this,
using positivity of the normalization. The fractional derivative formula
for the difference of the two singular translates remains an input. -/
theorem atomExcludesDensity (hs : 0 < s) (hs' : s < 1) {a b : ℝ} (hab : a ≠ b) :
    ¬ ∃ g : ℝ → ℝ, Integrable g ∧ ∀ E : Set ℝ, MeasurableSet E →
      (∫ x in E, g x) =
        ((Measure.dirac b).real E - (Measure.dirac a).real E) / normalization 1 (-s) := by
  have hc : 0 < normalization 1 (-s) := by
    unfold normalization
    exact div_pos (mul_pos (by positivity)
      (Real.Gamma_pos_of_pos (by norm_num; linarith))) (Real.Gamma_pos_of_pos (by linarith))
  rintro ⟨g, _, heq⟩
  have hu := heq {b} (measurableSet_singleton _)
  have hzero : (∫ x in ({b} : Set ℝ), g x) = 0 :=
    setIntegral_measure_zero _ (measure_singleton b)
  rw [hzero] at hu
  simp [Measure.real_def, hab] at hu
  exact hc.ne hu

#print axioms atomExcludesDensity

end NonLocalLib.Application.C10
