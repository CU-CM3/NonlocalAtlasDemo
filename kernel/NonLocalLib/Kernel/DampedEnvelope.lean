module

public import NonLocalLib.Kernel.DampedComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonnegative comparison path

The envelope solves its own scalar equation, so it can be
combined with a comparison principle without differentiating a
representative of an L² function.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.DampedResponse

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open Real

variable {a b c d t : ℝ} {f w : ℝ → ℝ}

def barrier (a b c d t : ℝ) := exp (-a*t) * d + c * weight a b t

theorem initial (a b c d : ℝ) : barrier a b c d 0 = d := by
  simp [barrier,weight]

theorem nonneg (a b : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    0 ≤ barrier a b c d t := by
  have hi : 0 ≤ (∫ s in (0:ℝ)..t, exp ((a-b)*s)) :=
    intervalIntegral.integral_nonneg ht (fun _ _ => (exp_pos _).le)
  unfold barrier weight
  positivity

theorem derivative (a b c d t : ℝ) :
    HasDerivAt (barrier a b c d)
      (c * exp (-b*t) - a*barrier a b c d t) t := by
  have hc : Continuous (fun r : ℝ => exp ((a-b)*r)) := by fun_prop
  have hi := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (0:ℝ) t) (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt
  have he := ((hasDerivAt_id' t).const_mul (-a)).exp
  convert (he.mul_const d).add ((he.mul hi).const_mul c) using 1
  · rfl
  have eq : exp (-b*t) = exp (-a*t)*exp ((a-b)*t) := by
    rw [← exp_add]
    congr 1
    ring
  rw [eq]
  unfold barrier weight
  ring

theorem broad (hab : b ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    barrier a b c d t ≤ (d+c*t)*exp (-b*t) ∧
      ∀ δ : ℝ, 0 < δ → b+δ ≤ a → barrier a b c d t ≤ (d+c/δ)*exp (-b*t) := by
  let f := fun s : ℝ => c * exp (-b*s)
  have h : Problem a f (barrier a b c d) t := by
    refine ⟨ht,?_,?_,fun s _ => derivative a b c d s⟩
    · unfold f
      fun_prop
    · exact (continuous_iff_continuousAt.mpr
        (fun s => (derivative a b c d s).continuousAt)).continuousOn
  have he := h.uniform hc hab (by
    intro s _
    unfold f
    rw [abs_of_nonneg (by positivity : 0 ≤ c*exp (-b*s))])
  rw [initial,abs_of_nonneg hd,abs_of_nonneg (nonneg a b hc hd ht)] at he
  exact he

#print axioms derivative
#print axioms broad

end NonLocalLib.Kernel.DampedResponse
