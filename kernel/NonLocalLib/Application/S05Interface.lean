module

public import NonLocalLib.Application.S05Omega
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# S05 · The interface formula from the local flux derivative

Theorem for the transition operator in (2.14), Lemma 2.2 and Remark 2.3.
This is an estimate of the actual differential-integral operator,
with the local part differentiated before computing the effective coefficient.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S05.Reconstruction
open MeasureTheory Set Filter Topology NonLocalLib.Kernel.Directional

variable {μ : Measure ℝ} {δ x M : ℝ}

def force (μ : Measure ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  2 * (∫ s in Ioi x, v (x-s) - v x ∂μ) + deriv (omega μ * deriv v) x

lemma force_eq (h : Half μ δ) (hx : 0 < x) (ha : ∀ᵐ s ∂μ, s ≠ x)
    (v : ℝ → ℝ) (hv : ContDiff ℝ 3 v) :
    force μ v x = mixed (tail μ x) v x (deriv v x) (deriv (deriv v) x) := by
  have hv' : ContDiff ℝ 2 (deriv v) := ContDiff.deriv' (n := 2) (hv.of_le (by norm_num))
  have hd := hv'.differentiable (by norm_num)
  have p := ((omega_derivative h hx ha).mul (hd x).hasDerivAt).deriv
  unfold force mixed
  rw [p, omega_formula h hx]
  unfold tail
  ring

lemma quad_eq (v : ℝ → ℝ) (x : ℝ) : quad v x 1 = deriv (deriv v) x := by
  have e : iteratedDeriv 2 v = deriv (deriv v) := by
    rw [show (2:ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [← e, iteratedDeriv_eq_iteratedFDeriv]
  rfl

lemma affine (a b : ℝ) :
    deriv (fun s => a*s+b) = (fun _ => a) := by
  funext r
  have h := (((hasDerivAt_id' r).const_mul a).add_const b).deriv
  rwa [mul_one] at h

-- claim: S05-result-1@2
/-- Lemma 2.2, with the effective coefficient of (2.17). The derivative
of (2.3) produces the tail moment. For every interior transition point
without a kernel atom, affine fields cancel exactly and the local error
relative to the effective diffusion is at most Mδ/2. -/
theorem interface [SFinite μ] (h : Half μ δ) (hx : 0 < x) (hxδ : x ≤ δ) (ha : ∀ᵐ s ∂μ, s ≠ x)
    (v : ℝ → ℝ) (hv : ContDiff ℝ 3 v) (hM : 0 ≤ M)
    (bound : ∀ t, ‖iteratedFDeriv ℝ 3 v t‖ ≤ M) :
    weight μ x = omega μ x ∧ HasDerivAt (omega μ) (2 * ∫ s in Ioi x, s ∂μ) x ∧
    (∀ a b : ℝ, force μ (fun t => a*t+b) x = 0) ∧
    coefficient (tail μ x) x ∈ Icc (1/2) (3/2) ∧
    |force μ v x - coefficient (tail μ x) x * deriv (deriv v) x| ≤ M/2 * δ := by
  have support : ∀ᵐ s ∂tail μ x, s ∈ Icc x δ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae h.support] with s h1 h2
    exact ⟨le_of_lt h1, h2.2⟩
  have hi : Integrable (fun s => s^2) (tail μ x) := h.square.integrableOn
  have hm : (∫ s, s^2 ∂tail μ x) ≤ 1/2 :=
    (setIntegral_le_integral h.square (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq h.mass
  obtain ⟨aff,coeff,bnd⟩ := transition _ hx hxδ support hi hm v hv hM bound
  refine ⟨weight_eq h hx, omega_derivative h hx ha, ?_, coeff, ?_⟩
  · intro a b
    have cf : ContDiff ℝ 3 (fun t : ℝ => a*t+b) := (contDiff_const.mul contDiff_id).add contDiff_const
    rw [force_eq h hx ha _ cf, affine, deriv_const']
    exact aff a b
  · rw [force_eq h hx ha _ hv, ← quad_eq]
    exact bnd

#print axioms interface
end NonLocalLib.Application.S05.Reconstruction
