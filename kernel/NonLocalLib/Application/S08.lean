module

public import NonLocalLib.Kernel.BarrierStep

public section

open MeasureTheory NonLocalLib.Kernel.Boundary

namespace NonLocalLib.Application.S08

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]

-- claim: S08-result-2@2
/-- Theorem 4.5, (4.22), p. S834. Combine the two strip exponents with a
proved maximum argument for the positive jump operator to obtain a uniform
quadratic error bound. The bulk and tangential terms must have positive
row measures. Compact continuous extensions of the error e = uδ − u₀ and
the barrier φ, the strip estimates and vanishing collar error are inputs. -/
theorem mixedBoundary {κ : X → Measure X} {Ω : Set X} {φ e s : X → ℝ}
    {δ A B c d D : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) (hc : 0 < c) (hd : 0 < d)
    (hφ : Continuous φ) (he : Continuous e) (rowφ : Admissible κ Ω φ)
    (rowE : Admissible κ Ω e) (positive : ∀ x ∈ Ω, 0 ≤ φ x) (bounded : ∀ x, φ x ≤ D)
    (barrier : ∀ x ∈ Ω, c + d * strip δ (s x) * δ ^ (-5 / 2 : ℝ) ≤ -jump κ φ x)
    (collar : ∀ x ∉ Ω, e x = 0)
    (truncation : ∀ x ∈ Ω, |jump κ e x| ≤ A * δ ^ 2 + B * strip δ (s x) * δ ^ (-1 / 2 : ℝ))
    (x : X) (hx : x ∈ Ω) : |e x| ≤ (max (A / c) (B / d) * D) * δ ^ 2 := by
  have nonneg : 0 ≤ max (A / c) (B / d) * δ ^ 2 :=
    mul_nonneg ((div_nonneg hA hc.le).trans (le_max_left _ _)) (sq_nonneg _)
  have initial (y : X) (_hy : y ∈ Ω) : |(0 : ℝ)| ≤ (max (A / c) (B / d) * δ ^ 2) * (D - φ y) := by
    rw [abs_zero]
    exact mul_nonneg nonneg (sub_nonneg.mpr (bounded y))
  have estimate := profile_step (q := fun _ => 0) (old := fun _ => 0)
    hδ hA hc hd zero_lt_one (fun _ _ => le_rfl) hφ he rowφ rowE bounded barrier
    initial collar (by simpa only [zero_mul, zero_add, one_mul] using truncation) x
  rw [mul_right_comm]
  exact estimate.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (positive x hx)) nonneg)

#print axioms mixedBoundary

end NonLocalLib.Application.S08
