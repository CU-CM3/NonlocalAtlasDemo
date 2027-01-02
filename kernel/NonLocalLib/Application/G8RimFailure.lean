module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8RimTail
public import NonLocalLib.Application.G8RimEscape
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · A boundary obstruction to Theorem 4.5 with uniform density
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Rim

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

open G7Sampling

def chance (C h : ℝ) (n : ℕ) := (sample μ n).real (passes n C h)

-- claim: G8-t4-5@2
/-- For the unit disk and the fixed linear test, at δ = h, the outer
probability of the proposed scale tends to zero for every sufficiently
small fixed h. The advertised probability bound instead tends to one. -/
theorem boundary_failure (C : ℝ) (hc : 0 ≤ C) :
    right ∈ Ω ∧ left ∈ Ω ∧ dist right left = 15/8 ∧
    (∀ x, closest x ≤ (15/8)/4 → γ x = 1 + (1/closest x)^2) ∧
    (∀ h x, Debias.Smooth line x h 2 0 0) ∧
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/128 ∧ ∀ h ∈ Ioo (0:ℝ) a,
      Tendsto (chance C h) atTop (𝓝 0) ∧
      ∀ c : ℝ, 0 < c → ∀ M : ℝ, Tendsto (requested c M h) atTop (𝓝 1) ∧
        ∀ᶠ n in atTop, chance C h n < requested c M h n := by
  obtain ⟨a,ha,ht,hg⟩ := gap hc
  refine ⟨labels.1,labels.2.1,labels.2.2,fun _ => formula,test_bounds,a,ha,ht,?_⟩
  intro h hh
  have he : Tendsto (chance C h) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (loss_zero hh.1)
      (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    cases n with
    | zero => omega
    | succ n => exact upper hh.1 (hh.2.le.trans ht) (hg h hh (n+1) hn)
  refine ⟨he,fun c hcp M => ?_⟩
  have hl := requested_one M hcp hh.1
  refine ⟨hl,?_⟩
  filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hl.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with n hn hm
  exact lt_trans hn hm

#print axioms boundary_failure

end NonLocalLib.Application.G8.Rim
