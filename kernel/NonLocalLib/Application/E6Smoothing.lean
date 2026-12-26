module

public import NonLocalLib.Kernel.EGHMomentGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E6 · Smoothing from a higher moment

Section 8.2, arXiv:1104.0306v1, pp. 24–25.
-/

public section
namespace NonLocalLib.Application.E6Smoothing
open NonLocalLib.Kernel.MomentGrowth Filter Topology

-- archived version: E6-t8-2@2
/-- Write T = log t and L n for the log of the L^pₙ norm at step n.
Allow an exponential loss in n in the one-step Moser inequality.
The limit gives the initial exponent (σ p)/(σ p + N(m−1)) and time
exponent −N/(σ p + N(m−1)). The Nash estimate producing the
recurrence and convergence to the log supremum are assumptions here. -/
theorem smoothing {N σ p m s D T : ℝ} {L : ℕ → ℝ} {Lmax : ℝ}
    (_hN : 0 < N) (hσ : 0 < σ) (hs : 1 < s)
    (hsN : s * (2*N-σ) = 2*N) (hp : (1-m)*N/σ < p) (hd : 0 ≤ D)
    (ht : Tendsto L atTop (𝓝 Lmax)) :
    let B := (m-1)*N/σ
    let e := exponent (p+B) B s
    (∀ n, e (n+1) * L (n+1) ≤
      s * (e n * L n) + D * (s-1) * (n+1 : ℝ) - s*T/2) →
    Lmax ≤ (σ*p*L 0 + N*(2*D-T)) / (σ*p + N*(m-1)) := by
  intro B e step
  have hpos : 0 < σ*p + N*(m-1) := by
    rw [div_lt_iff₀ hσ] at hp
    linarith
  have coeff : (s-1)*(N/σ) = s/2 := by
    field_simp
    linarith
  have h := terminal (A := p+B) (B := B) (J := N/σ*(2*D-T)) hs hd ht (by
    intro n
    rw [show (s-1)*(N/σ*(2*D-T))-s*D = -(s*T/2) by rw [← mul_assoc, coeff]; ring,
      ← sub_eq_add_neg]
    exact step n)
  rw [le_div_iff₀ hpos]
  unfold B at h
  field_simp at h
  linarith

#print axioms smoothing

end NonLocalLib.Application.E6Smoothing
