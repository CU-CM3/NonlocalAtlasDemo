module
public import NonLocalLib.Kernel.PhaseRise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An elastic or damaged segment controls a truncated difference
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PhaseField
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {w g v r f : ℝ → ℝ} {x h ε a b : ℝ}
variable {F G : ℝ → ℝ}

/-- Here v is the defect (one minus the intact fraction). -/
theorem truncated_increment (hw : SpecialLine univ ∅ w g (fun _ => 0))
    (hv : SpecialLine univ ∅ v r (fun _ => 0)) (hh : 0 < h)
    (hg : Integrable (fun t => g t ^ 2))
    (hi : Integrable F) (hf : ∀ t, (r t)^2 ≤ F t)
    (hb : Integrable G) (hG : ∀ t, (1-v t)^2 * g t ^ 2 ≤ G t) :
    ∀ᵐ x : ℝ ∂volume,
      min ((w (x+h)-w x)^2/h) 1 ≤
        8*((v x)^2 + h*meanBulk F h x) + 4*meanBulk G h x := by
  obtain ⟨S,hS,hs⟩ := line_endpoints hw
  filter_upwards [hS,(measurePreserving_add_right volume h).quasiMeasurePreserving.ae hS,
    phase_rise hv hh hi hf] with x hx hx' hv'
  have hF' : 0 ≤ meanBulk F h x := integral_nonneg fun t => (sq_nonneg _).trans (hf t)
  have hG' : 0 ≤ meanBulk G h x := integral_nonneg fun t =>
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans (hG t)
  rcases le_total 1 (8*((v x)^2 + h*meanBulk F h x)) with h₁|h₁
  · exact (min_le_right _ _).trans (h₁.trans (le_add_of_nonneg_right (by positivity)))
  have hc : (∫ t in Ioc x (x+h), g t ^ 2) ≤ 4 * meanBulk G h x := by
    rw [meanBulk,← integral_const_mul]
    refine integral_mono_ae hg.integrableOn (hb.const_mul 4).integrableOn ?_
    filter_upwards [hv'] with t ht
    have ha : 1 ≤ 4 * (1-v t)^2 := by nlinarith only [h₁,ht,sq_nonneg (2*v t-1)]
    change (g t)^2 ≤ 4 * G t
    nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (g t)),hG t]
  have hxy : x < x+h := by linarith
  have hc' := line_cauchy hw.volume hg hxy
  rw [add_sub_cancel_left,← hs x hx (x+h) hx' hxy.le,mul_comm h] at hc'
  exact (min_le_left _ _).trans (((div_le_iff₀ hh).mpr hc').trans
    (hc.trans (le_add_of_nonneg_left (by positivity))))

#print axioms truncated_increment

end NonLocalLib.Kernel.PhaseField
