module
public import NonLocalLib.Kernel.SegmentVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An interval bound using only line mass and total variation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.SliceLimit
variable {U S : Set ℝ} {w f g : ℝ → ℝ} {a b M : ℝ}

theorem section_envelope {v : ℝ → ℝ} (h : SpecialLine U S w f g) (hs : Icc a b ⊆ U)
    (hab : a < b) (hw : Integrable v volume) (heq : ∀ᵐ t ∂volume, t ∈ Icc a b → w t = v t)
    (hv : lineVariation S f g ≤ M) :
    ∀ᵐ t ∂volume, t ∈ Icc a b → ‖v t‖ ≤ 2*M + (b-a)⁻¹ * ∫ y, ‖v y‖ := by
  obtain ⟨l,he⟩ := h.oscillation hs hab
  have hq : (∫ y in Icc a b, ‖l‖ - M) ≤ ∫ y in Icc a b, ‖v y‖ := by
    refine integral_mono_ae (integrableOn_const measure_Icc_lt_top.ne) hw.norm.integrableOn ?_
    filter_upwards [ae_restrict_of_ae he,ae_restrict_of_ae heq,ae_restrict_mem measurableSet_Icc] with y hy hxy hy'
    rw [← hxy hy']
    have ho := (hy hy').trans hv
    rw [norm_sub_rev] at ho
    linarith [norm_le_norm_sub_add l (w y)]
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le hab.le] at hq
  have hc := (le_inv_mul_iff₀ (sub_pos.mpr hab)).mpr
    (hq.trans (setIntegral_le_integral hw.norm (Eventually.of_forall fun _ => norm_nonneg _)))
  filter_upwards [he,heq] with t ht hx ht'
  rw [← hx ht']
  linarith [(ht ht').trans hv,norm_le_norm_sub_add (w t) l]

#print axioms section_envelope

end NonLocalLib.Kernel.Slicing
