module

public import NonLocalLib.Kernel.EGHMomentGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E5 · Closing the smoothing estimate at initial exponent two

Section 6.1, arXiv:1001.2383v1, PDF pp. 24–25.
We allow geometric losses in the trace estimate.
-/

public section
namespace NonLocalLib.Application.E5Smoothing
open NonLocalLib.Kernel.MomentGrowth Filter Topology

-- archived version: E5-t2-4@2
/-- Superlinear case with N > 1, written in logarithms of positive
norms. Put B = N(m−1), s = N/(N−1), M = log ‖f‖₁, T = log t and
Lmax = log ‖u(t)‖∞. Derive the sharp time and mass powers by iterating
the trace estimate from q₀ = 2 and eliminating the L² norm. Inputs
are the log recurrence, convergence to the supremum and interpolation
with the conserved mass. This does not prove the trace inequality. -/
theorem from_two {N B s D T M C : ℝ} {L : ℕ → ℝ} {Lmax : ℝ}
    (hs : 1 < s) (hN : (s-1)*N = s) (hB : 0 < B) (hd : 0 ≤ D)
    (ht : Tendsto L atTop (𝓝 Lmax)) (interp : 2 * L 0 ≤ M + Lmax)
    (step : ∀ n, exponent (2+B) B s (n+1) * L (n+1) ≤
      s * (exponent (2+B) B s n * L n) + D * (s-1) * (n+1 : ℝ) + s * (C-T)) :
    Lmax ≤ (N*(C+D) - N*T + M) / (1+B) := by
  have h := terminal (A := 2+B) (B := B) (J := N*(C+D-T)) hs hd ht (by
    intro n
    rw [show (s-1)*(N*(C+D-T))-s*D = s*(C-T) by rw [← mul_assoc, hN]; ring]
    exact step n)
  rw [le_div_iff₀ (by linarith : 0 < 1+B)]
  linarith

#print axioms from_two

end NonLocalLib.Application.E5Smoothing
