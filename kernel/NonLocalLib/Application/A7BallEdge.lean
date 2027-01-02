module

public import NonLocalLib.Application.A7BallGap
public import NonLocalLib.Application.A7Regular
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Essential height at the center of the ball
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

open ProfileFlow RayleighFlow

variable {a c : ℝ} {J : Space → ℝ}

theorem Realizes.edge_value (hJ : Realizes a c J) {s : ℝ} (hs : 0 < s)
    {f : Space → ℝ} (he : ∀ᵐ x ∂μ, f x = s*(q x-offset a)) :
    edge μ (excess J Ω) f = s*offset a := by
  have hc := hJ.pos
  have hv := vol_pos
  have ha := hJ.tuned.pos
  have hb := hJ.tuned.offset_pos
  have hu : s*offset a ∈ levels μ (excess J Ω) f := by
    refine ⟨by positivity,c*V*(a*offset a),by positivity,?_⟩
    filter_upwards [he,Threshold.inside] with x hx hy
    intro hz
    rw [hJ.excess_eq hy] at hz
    have hi := le_of_mul_le_mul_left hz (mul_pos hc hv)
    have hq : q x ≤ offset a := by
      apply le_of_mul_le_mul_left _ ha
      unfold D at hi
      linarith only [hi,sq_nonneg (q x)]
    rw [hx,abs_mul,abs_of_pos hs,abs_of_nonpos (sub_nonpos.mpr hq)]
    exact mul_le_mul_of_nonneg_left (by linarith [q_nonneg x]) hs.le
  refine le_antisymm (edge_le hu) (le_csInf ⟨_,hu⟩ ?_)
  rintro r ⟨_,δ,hδ,hr⟩
  let U := Ω ∩ {x | c*V*D a x < δ}
  have hopen : IsOpen U := opened.inter (isOpen_lt (by fun_prop) continuous_const)
  have ho : (0:Space) ∈ U := ⟨origin,by simp [D,q,hδ]⟩
  have hm : volume.restrict U ≤ μ := Measure.restrict_mono inter_subset_left le_rfl
  have hi : ∀ᵐ x ∂volume.restrict U, |s*(q x-offset a)| ≤ r := by
    filter_upwards [ae_mono hm he,ae_mono hm hr,ae_restrict_mem hopen.measurableSet] with x hx hy hz
    rw [← hx]
    exact hy ((hJ.excess_eq hz.1).trans_le hz.2.le)
  have hcont : Continuous (fun x => |s*(q x-offset a)|) := by fun_prop
  have hi' := everywhere_le hopen hcont.continuousOn hi 0 ho
  simpa [q,abs_mul,abs_of_pos hs,abs_of_pos hb] using hi'

end NonLocalLib.Application.A7.Threshold
