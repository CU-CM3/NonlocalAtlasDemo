module

public import NonLocalLib.Kernel.ShellFlux
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# De Pablo, Quirós, Rodríguez and Vázquez, Theorem 5.1, PDF pp. 15–16

The extension-space measure may include time. The cutoff image is bounded
by C/R² on a shell. W is the magnitude of the extended pressure, and u and f
are boundary traces at the two times. Estimates of height-integrated
extension norms are hypotheses.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5
open NonLocalLib.Kernel.Cutoff Real Filter MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {u f : X → ℝ} {W : Y → ℝ}
    {φ : ℕ → X → ℝ} {A : ℕ → Set Y} {R : ℕ → ℝ} {C K V N m : ℝ}

-- archived version: E5-t5-1@2
/-- The sublinear branch with m > (N−1)/N. Integrating the power estimate
on the shell directly gives the negative exponent N(1−m)−1. We use the
integrated weak cutoff estimate and the extension power bound as hypotheses.
The argument works at N = 1 without division by N−1. -/
theorem shellMass (hφ : Exhausts μ φ) (hu : Integrable u μ) (hf : Integrable f μ)
    (hN : 0 < N) (hm : 0 < m) (hm1 : m < 1) (hcrit : (N-1)/N < m)
    (hC : 0 ≤ C) (hR : Tendsto R atTop atTop) (hn : ∀ y, 0 ≤ W y)
    (hA : ∀ n, ν (A n) ≠ ⊤) (vol : ∀ n, ν.real (A n) ≤ V * R n ^ (N+1))
    (hi : ∀ n, IntegrableOn W (A n) ν)
    (hp : ∀ n, IntegrableOn (fun y => W y ^ (1/m)) (A n) ν)
    (growth : ∀ n, (∫ y in A n, W y ^ (1/m) ∂ν) ≤ K * R n)
    (test : ∀ n, |change μ φ u f n| ≤ C / R n ^ 2 * ∫ y in A n, W y ∂ν) :
    (∫ x, u x ∂μ) = ∫ x, f x ∂μ := by
  have he : N*(1-m)-1 < 0 := by
    rw [div_lt_iff₀ hN] at hcrit
    linarith
  apply power hφ hu hf hR (K := C * (K+V)) he
  filter_upwards [hR.eventually (eventually_gt_atTop 0)] with n hr
  refine (test n).trans ((mul_le_mul_of_nonneg_left
    (shell hm hm1 hr (hA n) (vol n) hn (hi n) (hp n) (growth n))
    (div_nonneg hC (sq_nonneg _))).trans (le_of_eq ?_))
  rw [show N*(1-m)-1 = (1+N*(1-m))-2 by ring, Real.rpow_sub hr,
    Real.rpow_two]
  ring
#print axioms shellMass

-- archived version: E5-t5-1@2
/-- The branch where the L¹ mass of the extension integrated up to height
2R is bounded by K R. In particular this finishes the m > 1 argument after
the boundedness and extension estimates on p. 16. -/
theorem linearGrowthMass (hφ : Exhausts μ φ) (hu : Integrable u μ) (hf : Integrable f μ)
    (hC : 0 ≤ C) (hR : Tendsto R atTop atTop)
    (growth : ∀ n, (∫ y in A n, W y ∂ν) ≤ K * R n)
    (test : ∀ n, |change μ φ u f n| ≤ C / R n ^ 2 * ∫ y in A n, W y ∂ν) :
    (∫ x, u x ∂μ) = ∫ x, f x ∂μ := by
  apply power hφ hu hf hR (K := C*K) (neg_neg_of_pos zero_lt_one : (-1:ℝ) < 0)
  filter_upwards [hR.eventually (eventually_gt_atTop 0)] with n hr
  refine (test n).trans ((mul_le_mul_of_nonneg_left (growth n)
    (div_nonneg hC (sq_nonneg _))).trans (le_of_eq ?_))
  rw [Real.rpow_neg hr.le, Real.rpow_one]
  field_simp
#print axioms linearGrowthMass

end NonLocalLib.Application.E5
