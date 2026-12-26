module

public import NonLocalLib.Application.H10Offset
public import NonLocalLib.Kernel.MemoryStep
import Mathlib.Tactic.Linarith

/-!
# H10 · Testing the full Galerkin system

Liao, McLean and Zhang, arXiv:1803.09879v3, pp. 15–16.
The time row at level n+1 acts on increments i = 0, …, n. At the
first step the preceding coefficient is zero by Appendix A, p. 17.
The Galerkin solution and loads take values in a real inner product
space, with the form restricted to a linear trial and test space.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H10Continue
open Finset NonLocalLib.Kernel.MemoryStep
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : ℕ → ℕ → ℝ} {θ κ c : ℝ} {N : ℕ}

/-- Last history weight at a step ending at time level n+1. -/
def previous (A : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else A (n+1) (n-1)

/-- Linear interpolation at the offset time. -/
def offset (θ : ℝ) (v : ℕ → E) (n : ℕ) : E := (1-θ) • v (n+1) + θ • v n

/-- The discrete derivative (2.2). -/
def derivative (A : ℕ → ℕ → ℝ) (v : ℕ → E) (n : ℕ) : E :=
  ∑ i ∈ range (n+1), A (n+1) i • (v (i+1) - v i)

-- claim: H10-t4-2@1
/-- Theorem 4.2 for all time levels. The subspace X represents the
conforming Galerkin space in L². The function q represents its H¹
norm in (4.2). Only the lower bound of the form on the diagonal
is needed. Testing (4.4) at the interpolated state gives the
estimate, including rows with a zero final weight gap. -/
theorem galerkin (X : Submodule ℝ E) (v f : ℕ → E) (B : E → E → ℝ) (q : E → ℝ)
    (ha : ∀ n < N, ∀ i ≤ n, 0 < A (n+1) i)
    (hmon : ∀ n < N, ∀ i ≤ n, ∀ j < i, A (n+1) j ≤ A (n+1) i)
    (hθ : 0 ≤ θ)
    (hbound : ∀ n < N, θ ≤ (A (n+1) n - previous A n) / (2*A (n+1) n - previous A n))
    (hv : ∀ i ≤ N, v i ∈ X) (hc : 0 < c)
    (hB : ∀ w ∈ X, c * q w ^ 2 ≤ B w w)
    (eq : ∀ n < N, ∀ χ ∈ X, ⟪derivative A v n, χ⟫ + B (offset θ v n) χ =
      κ * ⟪offset θ v n, χ⟫ + ⟪f (n+1), χ⟫) :
    ∀ n < N, difference (A (n+1)) (fun i => ‖v i‖^2) (n+1) ≤
      2*κ*‖offset θ v n‖^2 + 2*‖offset θ v n‖*‖f (n+1)‖ := by
  intro n hn
  let w := offset θ v n
  have hw : w ∈ X := X.add_mem (X.smul_mem _ (hv _ hn)) (X.smul_mem _ (hv n hn.le))
  have hx := eq n hn w hw
  change ⟪derivative A v n, w⟫ + B w w = κ * ⟪w, w⟫ + ⟪f (n+1), w⟫ at hx
  simp only [derivative, sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq] at hx
  have hb : 0 ≤ previous A n := by
    unfold previous
    split
    · exact le_rfl
    · exact (ha n hn (n-1) (by omega)).le
  have hm (i : ℕ) (hi : i < n) : A (n+1) i ≤ previous A n := by
    rw [previous, ite_eq_right (by omega)]
    rcases (show i ≤ n-1 by omega).eq_or_lt with hi' | hi'
    · rw [hi']
    · exact hmon n hn _ (by omega) _ hi'
  have hl := ha n hn n le_rfl
  have hba : previous A n ≤ A (n+1) n := by
    unfold previous
    split
    · exact hl.le
    · exact hmon n hn n le_rfl _ (by omega)
  have ho := (le_div_iff₀ (show 0 < 2*A (n+1) n - previous A n by linarith)).mp
    (hbound n hn)
  apply H10Offset.energy v (f (n+1)) (B := B w w - κ * ‖w‖^2)
    (fun i hi => (ha n hn i hi.le).le) (fun i hi => hmon n hn i hi.le) hb hm hl hba hθ ho
  · change -κ * ‖w‖^2 ≤ B w w - κ * ‖w‖^2
    linarith [mul_nonneg hc.le (sq_nonneg (q w)), hB w hw]
  · change (∑ i ∈ range (n+1), A (n+1) i * ⟪v (i+1)-v i, w⟫) +
      (B w w - κ * ‖w‖^2) = ⟪f (n+1), w⟫
    linarith

#print axioms galerkin

end NonLocalLib.Application.H10Continue
