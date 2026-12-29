module
public import NonLocalLib.Kernel.PhaseSegment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Line estimate uniform over every step up to the phase scale
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PhaseField
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {w g v r f : ℝ → ℝ} {x h ε a b : ℝ}
variable {F G : ℝ → ℝ}

theorem truncated_line (hw : SpecialLine univ ∅ w g (fun _ => 0))
    (hv : SpecialLine univ ∅ v r (fun _ => 0)) (hh : 0 < h)
    (hg : Integrable (fun t => g t ^ 2))
    (hi : Integrable F) (hf : ∀ t, (r t)^2 ≤ F t)
    (hb : Integrable G) (hG : ∀ t, (1-v t)^2 * g t ^ 2 ≤ G t) (hF₀ : Measurable F)
    (hG₀ : Measurable G) (hv' : Integrable (fun t => v t ^ 2))
    (hs : h ≤ ε) (hI : Integrable (fun x => min ((w (x+h)-w x)^2/h) 1)) :
    (∫ x, min ((w (x+h)-w x)^2/h) 1) ≤
      8 * (∫ t, v t ^ 2) + 8 * ε ^ 2 * (∫ t, F t) + 4 * ε * (∫ t, G t) := by
  obtain ⟨h₁,h₂⟩ := bulk_fubini F hF₀ hi hh
  obtain ⟨h₃,h₄⟩ := bulk_fubini G hG₀ hb hh
  have hF : 0 ≤ ∫ t, F t := integral_nonneg fun t => (sq_nonneg _).trans (hf t)
  have hG' : 0 ≤ ∫ t, G t := integral_nonneg fun t =>
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans (hG t)
  have h₅ : Integrable (fun x => v x ^ 2 + h * meanBulk F h x) := hv'.add (h₁.const_mul h)
  refine (integral_mono_ae hI ((h₅.const_mul 8).add (h₃.const_mul 4))
    (truncated_increment hw hv hh hg hi hf hb hG)).trans ?_
  simp only [Pi.add_def]
  rw [integral_add (h₅.const_mul 8) (h₃.const_mul 4),integral_const_mul,integral_const_mul,
    integral_add hv' (h₁.const_mul h),integral_const_mul,h₂,h₄]
  nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hs 2) hF,
    mul_le_mul_of_nonneg_right hs hG']

#print axioms truncated_line

end NonLocalLib.Kernel.PhaseField
