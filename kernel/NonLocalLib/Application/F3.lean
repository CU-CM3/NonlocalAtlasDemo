module

public import NonLocalLib.Kernel.ModifiedFrequency
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open Set NonLocalLib.Kernel.Frequency

namespace NonLocalLib.Application.F3

-- claim: F3-t3-1@1
/-- Theorem 3.1, the corrected logarithmic derivative (3.2). Construct a monotone
representative across all contacts with the power floor and prove agreement wherever
the maximum is differentiable. Assume continuity of H, the radial surface identities,
nonnegative flux D and the relative error bound e ≤ B D on the active region
including contact. The obstacle estimates producing these bounds in the appendix
and differentiability for the original solution remain to be justified. -/
theorem modifiedFrequency {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d R B C : ℝ} {H D e : ℝ → ℝ} {U V : ℝ → E}
    (hd : 0 ≤ d) (hB : 0 ≤ B) (hC : 2 * B ≤ C) (hR : C * R ≤ 1)
    (hm : ContinuousOn H (Ioo 0 R))
    (h : ∀ r ∈ Ioo 0 R, r ^ (d + 4) ≤ H r →
      RadialAt d H D e U V r ∧ 0 ≤ D r ∧ e r ≤ B * D r) :
    ∃ Φ : ℝ → ℝ, MonotoneOn Φ (Ioo 0 R) ∧
      ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (envelope d 4 H) r →
        Φ r = (r + C * r ^ 2) * deriv (fun t => Real.log (max (H t) (t ^ (d + 4)))) r := by
  refine ⟨truncated d 4 C H D, monotone_truncated hd (by norm_num) hB hC hR hm h, ?_⟩
  intro r hr hdiff
  exact truncated_eq hr.1 (fun hg => (h r hr hg).1) hdiff

#print axioms modifiedFrequency

end NonLocalLib.Application.F3
