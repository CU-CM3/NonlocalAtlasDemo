module

public import NonLocalLib.Kernel.Cutoff
public import NonLocalLib.Kernel.Extinction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# E6 · Mass and extinction

De Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1,
PDF pp. 7, 12, 31–33.
-/

public section
namespace NonLocalLib.Application.E6Qualitative
open Filter Topology MeasureTheory Set Real NonLocalLib.Kernel.Cutoff NonLocalLib.Kernel.Extinction

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

-- claim: E6-t2-4@1
/-- Part (i) at the critical power. Balance the two exterior errors
in the final estimate on p. 33 using ε = R^(σ−2), let the outer
radius diverge for a fixed inner cutoff and then send the exterior
mass to zero. The integrated three-term test bound is required for
each inner radius. The PDE derivation of that bound is separate. -/
theorem critical_cutoff {u f : X → ℝ} {φ : ℕ → X → ℝ} {R b M : ℕ → ℝ}
    {α σ C : ℝ} (hα : 0 < α)
    (hφ : Exhausts μ φ) (hu : Integrable u μ) (hf : Integrable f μ)
    (hR : Tendsto R atTop atTop) (hM : Tendsto M atTop (𝓝 0))
    (test : ∀ k, ∀ᶠ n in atTop, ∀ ε : ℝ, 0 < ε →
      |change μ φ u f n| ≤ b k * R n ^ (-α) +
        C * M k * ε⁻¹ * R n ^ (σ-2) + C * M k * ε * R n ^ (2-σ)) :
    (∫ x, u x ∂μ) = ∫ x, f x ∂μ := by
  have hlim := (massLimit hφ hu hf).abs
  have hdec : Tendsto (fun n => R n ^ (-α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα).comp hR
  have bound (k : ℕ) : |(∫ x, u x ∂μ) - ∫ x, f x ∂μ| ≤ 2 * C * M k := by
    have h := (hdec.const_mul (b k)).add_const (2 * C * M k)
    rw [mul_zero, zero_add] at h
    refine le_of_tendsto_of_tendsto hlim h ?_
    filter_upwards [test k, hR.eventually (eventually_gt_atTop 0)] with n hn hr
    have hp := rpow_pos_of_pos hr (σ-2)
    refine (hn _ hp).trans_eq ?_
    rw [show 2-σ = -(σ-2) by ring, rpow_neg hr.le (σ-2),
      mul_assoc (C * M k) _ _, inv_mul_cancel₀ hp.ne', mul_one,
      mul_assoc (C * M k) _ _, mul_inv_cancel₀ hp.ne', mul_one]
    ring
  have h := hM.const_mul (2*C)
  rw [mul_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (ge_of_tendsto h (Eventually.of_forall bound)))

#print axioms critical_cutoff

-- claim: E6-t4-2@1
/-- Part (ii), bounded domain. Integrate the sublinear moment
dissipation to extinction with the explicit exponent q = (p+m−1)/p.
Use the separate smoothing bound to obtain the mass rate. The
bounded-domain energy and embedding estimates giving the derivative
inequality are assumed, as is smoothing. -/
theorem bounded_mass_extinction [IsFiniteMeasure μ]
    (u : ℝ → X → ℝ) {p m C T B γ : ℝ}
    (hp : 1 < p) (hm : 0 < m ∧ m < 1) (hC : 0 < C) (ht : 0 < T)
    (hi : ∀ t ≥ 0, Integrable (fun x => |u t x| ^ p) μ)
    (hu : Integrable (u T) μ) (hs : ∀ᵐ x ∂μ, |u T x| ≤ B * T ^ (-γ)) :
    let J := fun t => ∫ x, |u t x| ^ p ∂μ
    let q := (p+m-1)/p
    ContinuousOn J (Icc 0 T) →
    (∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt J d t ∧ d + C * J t ^ q ≤ 0) →
    |∫ x, u T x ∂μ| ≤ μ.real univ * (B * T ^ (-γ)) ∧
    (J 0 ^ (1-q) ≤ (1-q)*C*T → u T =ᵐ[μ] 0) := by
  intro J q hc hd
  constructor
  · have h := integral_mono_ae hu.abs (integrable_const (B * T ^ (-γ))) hs
    rw [integral_const, smul_eq_mul] at h
    exact (abs_integral_le_integral_abs).trans h
  · intro threshold
    have hq : q < 1 := (div_lt_one (by linarith : 0 < p)).mpr (by linarith [hm.2])
    have ineq (t : ℝ) (h : t ∈ Ioo 0 T) :
        HasDerivAt J (deriv J t) t ∧ deriv J t + C * J t ^ q ≤ 0 := by
      obtain ⟨d, h₁, h₂⟩ := hd t h
      rw [h₁.deriv]
      exact ⟨h₁,h₂⟩
    apply zero_of_moment (hi T ht.le)
    exact terminal (J := J) (d := deriv J) ht hC hq hc
      (fun t _ => integral_nonneg fun x => rpow_nonneg (abs_nonneg _) _)
      (fun t h => (ineq t h).1) (fun t h => (ineq t h).2) threshold

#print axioms bounded_mass_extinction

end NonLocalLib.Application.E6Qualitative
