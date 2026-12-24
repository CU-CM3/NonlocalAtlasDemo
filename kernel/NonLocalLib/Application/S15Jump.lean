module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

/-!
# S15 · Subtracting the jump in §4.4

With forcing sign(x−π), the n = 0 term of the Green series has
one-sided values −1/C and 1/C. Compare any continuous approximation
with an approximation to the continuous remainder alone.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S15Jump
open Filter Set Topology

def jump (a C x : ℝ) := if x < a then -(1 / C) else if a < x then 1 / C else 0

-- claim: S15-result-7@1
/-- Continuous approximants to a continuous remainder plus the jump
have local uniform error at least 1/C. After adding back the exact jump,
the error is precisely that for the remainder alone. This explains a
mechanism in Figure 2, without certifying the Fourier plot, its observed
overshoot, or continuity of the remaining convolution series. -/
theorem splitting {a C E : ℝ} (r v : ℝ → ℝ) (hr : ContinuousAt r a)
    (hv : ContinuousAt v a)
    (hl : ∀ᶠ x in 𝓝[<] a, |v x - (r x + jump a C x)| ≤ E)
    (hright : ∀ᶠ x in 𝓝[>] a, |v x - (r x + jump a C x)| ≤ E) :
    1 / C ≤ E ∧ ∀ x, |v x + jump a C x - (r x + jump a C x)| = |v x - r x| := by
  have left : |v a - (r a + -(1 / C))| ≤ E := by
    apply le_of_tendsto (hv.continuousWithinAt.sub
      ((hr.continuousWithinAt (s := Iio a)).add continuousWithinAt_const)).abs
    filter_upwards [hl, self_mem_nhdsWithin] with x h hx
    simpa only [Pi.sub_apply, Pi.add_apply, jump, ite_eq_left (mem_Iio.mp hx)] using h
  have right : |v a - (r a + 1 / C)| ≤ E := by
    apply le_of_tendsto (hv.continuousWithinAt.sub
      ((hr.continuousWithinAt (s := Ioi a)).add continuousWithinAt_const)).abs
    filter_upwards [hright, self_mem_nhdsWithin] with x h hx
    simpa only [Pi.sub_apply, Pi.add_apply, jump, ite_eq_right (not_lt.mpr (mem_Ioi.mp hx).le), ite_eq_left (mem_Ioi.mp hx)] using h
  exact ⟨by linarith [(abs_le.mp left).2, (abs_le.mp right).1], fun x => by rw [add_sub_add_right_eq_sub]⟩

#print axioms splitting

end NonLocalLib.Application.S15Jump
