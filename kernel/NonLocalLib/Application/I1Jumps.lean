module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# I1 · Effect of the squared-jump penalty in data set D

arXiv:1310.2558v2, (60). The n adjacent differences here occupy n+1
consecutive cells. The data term is left unspecified.
-/

@[expose] public section

open Finset

noncomputable section

namespace NonLocalLib.Application.I1Jumps

def jumps (n : ℕ) (θ : ℕ → ℝ) :=
  ∑ i ∈ range n, (θ (i+1) - θ i) ^ 2

/-- A ramp connecting values a and b over n successive faces. -/
def ramp (n : ℕ) (a b : ℝ) (i : ℕ) := a + (i : ℝ) * ((b - a) / n)

-- claim: I1-result-7@1
/-- Penalty model for (60) in data set D. The least possible cost of
a fixed change b−a spread over n jumps is β(b−a)²/n, attained by the
linear ramp. Thus a bound on this term alone has a mesh-dependent
effect on a discontinuity. The fitted profiles and the data misfit are
not recomputed, and no convergence order is claimed. -/
theorem leastPenalty (n : ℕ) (hn : 0 < n) (a b β : ℝ) (hp : 0 < β) :
    ramp n a b 0 = a ∧ ramp n a b n = b ∧
      β * jumps n (ramp n a b) = β * (b - a) ^ 2 / n ∧
      ∀ θ : ℕ → ℝ, θ 0 = a → θ n = b →
        β * (b - a) ^ 2 / n ≤ β * jumps n θ := by
  have hn' : 0 < (n : ℝ) := by positivity
  refine ⟨by simp [ramp], ?_, ?_, ?_⟩
  · unfold ramp
    field_simp
    ring
  · have hs (i : ℕ) : ramp n a b (i+1) - ramp n a b i = (b - a) / n := by
      simp only [ramp, Nat.cast_add, Nat.cast_one]
      ring
    simp only [jumps, hs, sum_const, card_range, nsmul_eq_mul]
    field_simp
  · intro θ ha hb
    have h := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1 : ℝ))
      (fun i => θ (i+1) - θ i)
    simp only [one_mul, one_pow, sum_range_sub, hb, ha, sum_const, card_range,
      nsmul_eq_mul, mul_one] at h
    rw [div_le_iff₀ hn']
    unfold jumps
    linarith only [mul_le_mul_of_nonneg_left h hp.le]

#print axioms leastPenalty

end NonLocalLib.Application.I1Jumps
