module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7Collapse
public import NonLocalLib.Application.G7Sixth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · A literal endpoint obstruction to (21) in arXiv:1711.10144v4
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

/- The statement on pp. 6–7 uses d < p. The one-dimensional example is not a
claim about the range p > d ≥ 2 used later in Theorem 7. -/

def Allowed : Prop :=
  ContDiff ℝ 2 Φ ∧ (∀ r, 0 ≤ Φ r) ∧ (∀ r ∈ Ioo (0:ℝ) 1, 1 ≤ Φ r) ∧
    (∀ r, 2 ≤ r → Φ r = 0) ∧
    (∀ r ∈ Icc (0:ℝ) 2, r*Φ r + 1/2*(r-1/2)^2 ≤ 1/2*Φ (1/2)) ∧
    Function.Injective loc ∧ Regime power

theorem allowed : Allowed :=
  ⟨smooth,phi_nonneg,fun _ hr => phi_one hr.2.le,supported,strict_peak,
    loc_injective,admissible⟩

def Fails (w : ℕ → ℝ) (x : Sequence) : Prop :=
  ∀ v : UnitAddCircle → ℝ, ContinuousAt v (loc false) → v (loc false) = 0 →
    ∀ᶠ n in atTop, ∀ u, equation (first n x) (w n) u →
      ∃ j, 1/4 < |free u j - v (first n x j)|

theorem failure {w : ℕ → ℝ} (H : Regime w) :
    ∀ᵐ x ∂iid, Fails w x := by
  filter_upwards [eventually_regular H] with x hx
  intro v hv hzero
  obtain ⟨δ,hδ,hv'⟩ := Metric.continuousAt_iff.mp hv (1/8) (by norm_num)
  filter_upwards [hx,(error_zero H).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8)),
    H.shrinks.eventually (gt_mem_nhds hδ)] with n hn he hh
  intro u hu
  obtain ⟨j,hj⟩ := hn.2.net (loc false)
  have hc := hv' (lt_of_le_of_lt hj hh)
  rw [hzero,Real.dist_eq,sub_zero] at hc
  have hb := abs_lt.mp (lt_of_le_of_lt (hn.2.close u hu j) he)
  refine ⟨j,lt_of_lt_of_le ?_ (le_abs_self _)⟩
  linarith [(abs_lt.mp hc).2]

-- claim: G7-t1@2
/-- In dimension one at p = 2, the free values converge uniformly to 1/2.
Every candidate continuous at the zero label fails a fixed uniform tolerance. -/
theorem endpoint_limit : Allowed ∧ ∀ w, Regime w →
    ∀ᵐ x ∂iid, UniformHalf w x ∧ Fails w x := by
  refine ⟨allowed,fun _ hw => ?_⟩
  filter_upwards [collapse hw,failure hw] with x hc hf
  exact ⟨hc,hf⟩

#print axioms endpoint_limit

end NonLocalLib.Application.G7.Endpoint
