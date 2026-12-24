module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# P1 · Forces for bounded displacements and homogeneous plane cuts

Related models of the force integral and the homogeneous cut geometry.
No identification with a particular microelastic constitutive law is
made. These claims have only short excerpts in the Atlas.
-/

@[expose] public section

open MeasureTheory Set Function

noncomputable section

namespace NonLocalLib.Application.P1Cut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def force (f : E → E → E) (u : E → E) (x z : E) := f (u (x + z) - u x) z

-- claim: P1-result-1@1
/-- Integral force model. An integrable bound on the reference force
and an integrable Lipschitz modulus in relative displacement suffice
for force balance to be defined at every point of a bounded measurable
displacement field, including jumps. Derive uniform sensitivity to a
bounded perturbation. No fracture dynamics are imposed. -/
theorem jumps (μ : Measure E) (f : E → E → E) (C : E → ℝ)
    (hm : Measurable (uncurry f)) (h0 : Integrable (f 0) μ)
    (hc : Integrable C μ) (hp : ∀ z, 0 ≤ C z)
    (lip : ∀ a b z, ‖f a z - f b z‖ ≤ C z * ‖a - b‖)
    (u v : E → E) (hu : Measurable u) (hv : Measurable v)
    (B D : ℝ) (bu : ∀ x, ‖u x‖ ≤ B) (bv : ∀ x, ‖v x‖ ≤ B)
    (diff : ∀ x, ‖u x - v x‖ ≤ D) (x : E) :
    Integrable (force f u x) μ ∧ Integrable (force f v x) μ ∧
    ‖(∫ z, force f u x z ∂μ) - ∫ z, force f v x z ∂μ‖ ≤ (∫ z, C z ∂μ) * (2 * D) := by
  have hint (w : E → E) (hw : Measurable w) (bw : ∀ y, ‖w y‖ ≤ B) :
      Integrable (force f w x) μ := by
    have meas : Measurable (force f w x) :=
      hm.comp (((hw.comp (measurable_const.add measurable_id)).sub
        (measurable_const (a := w x))).prodMk measurable_id)
    refine (h0.norm.add (hc.mul_const (2 * B))).mono' meas.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    have hg := lip (w (x + z) - w x) 0 z
    rw [sub_zero] at hg
    have hb : ‖w (x + z) - w x‖ ≤ 2 * B := by
      linarith [norm_sub_le (w (x + z)) (w x), bw (x + z), bw x]
    have hs := hg.trans (mul_le_mul_of_nonneg_left hb (hp z))
    change ‖f (w (x + z) - w x) z‖ ≤ ‖f 0 z‖ + C z * (2 * B)
    linarith only [hs, norm_sub_norm_le (f (w (x + z) - w x) z) (f 0 z)]
  have hi := hint u hu bu
  have hj := hint v hv bv
  refine ⟨hi, hj, ?_⟩
  rw [← integral_sub hi hj, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hc.mul_const _) (ae_of_all _ fun z => ?_)
  apply (lip _ _ _).trans
  apply mul_le_mul_of_nonneg_left _ (hp z)
  rw [sub_sub_sub_comm]
  linarith [norm_sub_le (u (x + z) - v (x + z)) (u x - v x), diff (x + z), diff x]

#print axioms jumps

/-- A bond of normal advance h crosses the plane from depth s exactly
when 0 ≤ s < h. A nonpositive advance contributes no crossing depth. -/
def crossing (n : E →L[ℝ] ℝ) (f : E → E) (z : E) (s : ℝ) :=
  (Ico (0 : ℝ) (n z)).indicator (fun _ => f z) s

-- claim: P1-result-2@1
/-- Homogeneous plane model, with n the signed normal coordinate and f
the deformed force depending only on the reference bond z. Integrability
of the positive normal moment suffices to integrate all crossing bonds
over depth per unit area. The resulting traction weights each bond by
its positive normal advance. Edge effects in finite bodies are excluded. -/
theorem plane [CompleteSpace E] (μ : Measure E) [SFinite μ] (n : E →L[ℝ] ℝ) (f : E → E)
    (hf : Measurable f) (moment : Integrable (fun z => max (n z) 0 * ‖f z‖) μ) :
    Integrable (uncurry (crossing n f)) (μ.prod volume) ∧
      (∫ s : ℝ, ∫ z, crossing n f z s ∂μ) = ∫ z, max (n z) 0 • f z ∂μ := by
  let S := {p : E × ℝ | 0 ≤ p.2 ∧ p.2 < n p.1}
  have hs : MeasurableSet S := (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (n.continuous.measurable.comp measurable_fst))
  have heq : uncurry (crossing n f) = S.indicator (fun p => f p.1) := by
    funext p
    simp only [uncurry, crossing, indicator, S, mem_ofPred_eq, mem_Ico]
  have hm : Measurable (uncurry (crossing n f)) := by
    rw [heq]
    exact (hf.comp measurable_fst).indicator hs
  have hi : Integrable (uncurry (crossing n f)) (μ.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · apply ae_of_all
      intro z
      exact (integrable_indicator_iff measurableSet_Ico).mpr
        (integrableOn_const (C := f z) (μ := volume) (s := Ico (0 : ℝ) (n z))
          measure_Ico_lt_top.ne)
    · simpa only [uncurry, crossing, norm_indicator_eq_indicator_norm,
        integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ico, sub_zero] using moment
  refine ⟨hi, ?_⟩
  rw [← integral_integral_swap hi]
  simp only [crossing, integral_indicator measurableSet_Ico, setIntegral_const,
    Real.volume_real_Ico, sub_zero]

#print axioms plane

end NonLocalLib.Application.P1Cut
