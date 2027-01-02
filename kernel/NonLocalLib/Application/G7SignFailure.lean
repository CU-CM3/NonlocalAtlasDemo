module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7Sign
public import NonLocalLib.Application.G7TrigNorm
public import NonLocalLib.Application.G7PrintedMoment
public import NonLocalLib.Application.G7FluxExpansion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · The sign in (67) cannot be repaired by the stated remainder
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

def printed (h : ℝ) (n : ℕ) (r : ℝ) :=
  1/2 * moment4 * divergence4 * n * h^5 + r*n*h^6

-- claim: G7-t8@2
/-- With f = 1, d = 1, p = 4, the proposed right side for the iid
part is positive at all sufficiently small h, uniformly over bounded errors. -/
theorem incompatible :
    ContDiff ℝ 3 trig ∧ Function.Periodic trig 1 ∧ (∀ x : ℝ, trigCircle x = trig x) ∧
    (∀ x, |deriv trig x| ≤ 2*(2*π) ∧ |deriv (deriv trig) x| ≤ 2*(2*π)^2 ∧
      |deriv (deriv (deriv trig)) x| ≤ 2*(2*π)^3) ∧
    divergence4 = 3*(2*π)^4 ∧ 0 < moment4 ∧
    ∀ M : ℝ, 0 ≤ M → ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Ioo (0:ℝ) δ, ∀ n : ℕ, 0 < n →
      ∀ r : ℝ, |r| ≤ M → actual h n ≤ 0 ∧ 0 < printed h n r := by
  refine ⟨trig_smooth,trig_periodic,trig_lift,derivative_bounds,divergence_value,positive_moment,
    fun M hM => ?_⟩
  let a := 1/2 * moment4 * divergence4
  have ha : 0 < a := by
    have := positive_moment
    unfold a
    rw [divergence_value]
    positivity
  refine ⟨a/(M+1),by positivity,?_⟩
  rintro h ⟨hh,hδ⟩ n hn r hr
  have hb : 0 < a+r*h := by
    have h0 := (lt_div_iff₀ (by positivity : 0 < M+1)).mp hδ
    nlinarith [(abs_le.mp hr).1]
  refine ⟨negative_side h n,?_⟩
  have he : printed h n r = (a+r*h)*n*h^5 := by unfold printed a; ring
  rw [he]
  positivity

#print axioms incompatible

-- claim: G7-t8@2
/-- The proposed cubic Taylor bound in (69) fails for p = 3 and a = 0. -/
theorem no_cubic_bound (C δ : ℝ) (hc : 0 ≤ C) (hd : 0 < δ) :
    ∃ t ∈ Ioo (0:ℝ) δ, t ≤ 1 ∧ C*|t-0|^3 <
      |PowerFlux.psi 3 t-PowerFlux.psi 3 0-PowerFlux.dp 3 0*(t-0)| :=
  PowerFlux.no_cubic C δ hc hd

#print axioms no_cubic_bound

end NonLocalLib.Application.G7.Endpoint
