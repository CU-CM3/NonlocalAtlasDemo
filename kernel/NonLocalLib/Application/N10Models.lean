module

public import NonLocalLib.Kernel.FiniteDiffusion
public import NonLocalLib.Kernel.GraphGradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N10 · Finite comparison problems
-/

@[expose] public section
noncomputable section

open NonLocalLib.Kernel.GraphGradient NonLocalLib.Kernel.FiniteDiffusion
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.N10

variable {ι : Type*} [Fintype ι]

-- claim: N10-result-1@1
/-- Model for the organizing idea in the publisher abstract. On a finite
cloud with symmetric quadrature weights twice the squared bond coefficients,
a collocation system coincides with a variational energy problem. This
identification does not cover all the methods discussed in the survey. -/
theorem finiteCorrespondence (a : ι → ι → ℝ) (ha : ∀ i j, a j i = a i j)
    (u f : Image ι) :
    (∀ i, -diffusion (fun i j => 2 * a i j ^ 2) u i = f i) ↔
    ∀ v, ⟪grad a u, grad a v⟫ = ⟪f, v⟫ := by
  have h : ∀ i, (div a (grad a u)) i = diffusion (fun i j => 2 * a i j ^ 2) u i := by
    intro i
    rw [NonLocalLib.Kernel.GraphGradient.div_apply, diffusion]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [grad_apply, grad_apply, ha i j]
    ring
  have g : ∀ v, ⟪-div a (grad a u), v⟫ = ⟪grad a u, grad a v⟫ := by
    intro v
    rw [inner_neg_left, adjoint a ha, neg_neg]
  constructor
  · intro eq v
    have hc : -div a (grad a u) = f := by
      apply PiLp.ext
      intro i
      rw [PiLp.neg_apply, h, eq]
    rw [← g, hc]
  · intro eq i
    have hc : -div a (grad a u) = f := by
      apply sub_eq_zero.mp
      have r (v : Image ι) : ⟪-div a (grad a u) - f, v⟫ = 0 := by
        rw [inner_sub_left, g, eq, sub_self]
      exact inner_self_eq_zero.mp (r _)
    rw [← h, ← PiLp.neg_apply, hc]

#print axioms finiteCorrespondence

namespace Control

def cost (η z k u : ℝ) := (u-z)^2 + η*(k*u)^2
def state (η z k : ℝ) := z/(1 + η*k^2)

/-- Completion of squares gives the exact control cost gap in each mode. -/
theorem excess {η : ℝ} (he : 0 < η) (z k u : ℝ) :
    cost η z k u - cost η z k (state η z k) =
      (1 + η*k^2) * (u - state η z k)^2 := by
  have hp : 0 < 1 + η*k^2 := by positivity
  unfold state cost
  field_simp
  ring

#print axioms excess

-- claim: N10-result-7@1
/-- One-mode model for Figure 16.1. For a positive target and two positive
symbols a < b, the smaller symbol improves tracking. The control is smaller
exactly below the threshold ηab = 1. No numerical data, discontinuous finite
element solution or horizon comparison is inferred from this identity. -/
theorem tradeoff {a b z η : ℝ} (ha : 0 < a) (hab : a < b) (hz : 0 < z) (he : 0 < η) :
    (∀ k u, cost η z k (state η z k) ≤ cost η z k u) ∧
    |state η z a - z| < |state η z b - z| ∧
    (|a * state η z a| < |b * state η z b| ↔ η*a*b < 1) := by
  have hb := ha.trans hab
  have pa : 0 < 1 + η*a^2 := by positivity
  have pb : 0 < 1 + η*b^2 := by positivity
  have between (k : ℝ) : state η z k < z ∨ k = 0 := by
    by_cases hk : k = 0
    · exact .inr hk
    left
    apply (div_lt_iff₀ (show 0 < 1 + η*k^2 by positivity)).mpr
    nlinarith [mul_pos (mul_pos hz he) (sq_pos_of_ne_zero hk)]
  have sa := (between a).resolve_right ha.ne'
  have sb := (between b).resolve_right hb.ne'
  refine ⟨fun k u => sub_nonneg.mp ?_, ?_, ?_⟩
  · rw [excess he]
    positivity
  · rw [abs_of_neg (sub_neg.mpr sa), abs_of_neg (sub_neg.mpr sb)]
    have d : state η z b < state η z a :=
      div_lt_div_of_pos_left hz pa (add_lt_add_right (mul_lt_mul_of_pos_left
        (sq_lt_sq' (by linarith) hab) he) _)
    linarith
  · unfold state
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity), ← mul_div_assoc, ← mul_div_assoc,
      div_lt_div_iff₀ pa pb, ← sub_pos]
    have e : b*z*(1+η*a^2) - a*z*(1+η*b^2) = (b-a)*z*(1-η*a*b) := by ring
    rw [e, mul_pos_iff_of_pos_left (mul_pos (sub_pos.mpr hab) hz), sub_pos]

#print axioms tradeoff

end Control
end NonLocalLib.Application.N10
