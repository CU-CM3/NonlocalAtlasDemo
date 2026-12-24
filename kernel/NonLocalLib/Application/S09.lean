module

public import NonLocalLib.Kernel.BarrierStep
import Mathlib.Tactic.Ring

public section

open MeasureTheory NonLocalLib.Kernel.Boundary

namespace NonLocalLib.Application.S09

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]

-- claim: S09-result-1@1
/-- Theorem 1, (3.12), pp. 14–16. Iterate the envelope for the weighted
backward Euler error and add the local time-discretization error at Mτ.
The positive jump measure includes αₙₗ and the negative of the paper's
diffusion operator. The mass q equals Qδ in the strip and one elsewhere.
Compact continuous extensions, the two strip bounds, the representation
by positive measures and the local time estimate are inputs. This concerns
the Neumann subproblem alone, excluding the explicit coupling algorithm. -/
theorem backwardEuler {κ : X → Measure X} {Ω : Set X} {φ q s u : X → ℝ}
    {U V : ℕ → X → ℝ} {M : ℕ} {δ A B c d D τ C : ℝ}
    (hδ : 0 < δ) (hA : 0 ≤ A) (hc : 0 < c) (hd : 0 < d)
    (hτ : 0 < τ) (hq : ∀ x ∈ Ω, 0 ≤ q x)
    (hφ : Continuous φ) (rowφ : Admissible κ Ω φ)
    (positive : ∀ x ∈ Ω, 0 ≤ φ x) (bounded : ∀ x, φ x ≤ D)
    (he : ∀ n < M, Continuous (U (n + 1) - V (n + 1)))
    (rowE : ∀ n < M, Admissible κ Ω (U (n + 1) - V (n + 1)))
    (barrier : ∀ x ∈ Ω, c + d * strip δ (s x) * δ ^ (-5 / 2 : ℝ) ≤ -jump κ φ x)
    (initial : ∀ x ∈ Ω, U 0 x = V 0 x)
    (collar : ∀ n < M, ∀ x ∉ Ω, U (n + 1) x = V (n + 1) x)
    (truncation : ∀ n < M, ∀ x ∈ Ω,
      |q x * ((U (n + 1) - V (n + 1)) x - (U n - V n) x) +
        τ * jump κ (U (n + 1) - V (n + 1)) x| ≤
        τ * (A * δ ^ 2 + B * strip δ (s x) * δ ^ (-1 / 2 : ℝ)))
    (temporal : ∀ x ∈ Ω, |V M x - u x| ≤ C * τ)
    (x : X) (hx : x ∈ Ω) :
    |U M x - u x| ≤ max C (max (A / c) (B / d) * D) * (τ + δ ^ 2) := by
  let K := max (A / c) (B / d)
  have nonneg : 0 ≤ K * δ ^ 2 :=
    mul_nonneg ((div_nonneg hA hc.le).trans (le_max_left _ _)) (sq_nonneg _)
  have estimate (n : ℕ) (hn : n ≤ M) (y : X) (hy : y ∈ Ω) :
      |(U n - V n) y| ≤ (K * δ ^ 2) * (D - φ y) := by
    induction n generalizing y with
    | zero =>
      rw [Pi.sub_apply, initial y hy, sub_self, abs_zero]
      exact mul_nonneg nonneg (sub_nonneg.mpr (bounded y))
    | succ n ih =>
      have lt : n < M := hn
      exact profile_step hδ hA hc hd hτ hq hφ (he n lt) rowφ (rowE n lt)
        bounded barrier (ih lt.le) (fun z hz => sub_eq_zero.mpr (collar n lt z hz))
        (truncation n lt) y
  have spatial : |U M x - V M x| ≤ K * D * δ ^ 2 := by
    rw [mul_right_comm]
    exact (estimate M le_rfl x hx).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (positive x hx)) nonneg)
  calc
    _ ≤ |U M x - V M x| + |V M x - u x| := abs_sub_le _ _ _
    _ ≤ K * D * δ ^ 2 + C * τ := add_le_add spatial (temporal x hx)
    _ ≤ max C (K * D) * δ ^ 2 + max C (K * D) * τ :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ.le)
    _ = _ := by unfold K; ring

#print axioms backwardEuler

end NonLocalLib.Application.S09
