module

public import NonLocalLib.Kernel.BondHistory
public import NonLocalLib.Kernel.Interaction
public import NonLocalLib.Kernel.Quadrature
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Central bonds, reference stress and material points

The two arguments are relative displacement η and reference vector ξ.
Central laws preserve their scalar response under simultaneous isometries
and rotate their vector response. Linearization at a fixed reference
retains a potentially nonzero force at zero displacement.
-/

@[expose] public section

open Set MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace NonLocalLib.Kernel.BondModel

open BondHistory Interaction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def strain (η ξ : E) := (‖η + ξ‖ - ‖ξ‖) / ‖ξ‖

def central (f : ℝ → ℝ) (η ξ : E) := f (strain η ξ) • axis (η + ξ)

theorem strain_isometry (R : E ≃ₗᵢ[ℝ] F) (η ξ : E) :
    strain (R η) (R ξ) = strain η ξ := by
  rw [strain, strain, ← map_add, R.norm_map, R.norm_map]

theorem central_isometry (f : ℝ → ℝ) (R : E ≃ₗᵢ[ℝ] F) (η ξ : E) :
    central f (R η) (R ξ) = R (central f η ξ) := by
  rw [central, central, strain_isometry, axis, axis, ← map_add, R.norm_map,
    map_smul, map_smul]

theorem central_skew (f : ℝ → ℝ) (η ξ : E) : central f (-η) (-ξ) = -central f η ξ := by
  simp only [central, strain, axis, ← neg_add, norm_neg, smul_neg]

def affineForce (f : E → F) (C : E →L[ℝ] F) (η : E) := f 0 + C η

/-- If the derivative at each nearby point differs from the reference
derivative by at most K times distance, then the affine error is quadratic. -/
theorem affine_error {f : E → F} {D : E → E →L[ℝ] F} {K r : ℝ} {η : E}
    (hK : 0 ≤ K) (hη : ‖η‖ ≤ r)
    (hd : ∀ z, ‖z‖ ≤ r → HasFDerivAt f (D z) z)
    (hl : ∀ z, ‖z‖ ≤ r → ‖D z - D 0‖ ≤ K * ‖z‖) :
    ‖f η - affineForce f (D 0) η‖ ≤ K * ‖η‖ ^ 2 := by
  let S := Metric.closedBall (0 : E) ‖η‖
  have hs (z : E) : z ∈ S ↔ ‖z‖ ≤ ‖η‖ := by simp [S, Metric.mem_closedBall]
  have h₁ (z : E) (hz : z ∈ S) :
      HasFDerivWithinAt (fun w => f w - D 0 w) (D z - D 0) S z :=
    ((hd z (((hs z).mp hz).trans hη)).sub (D 0).hasFDerivAt).hasFDerivWithinAt
  have h₂ (z : E) (hz : z ∈ S) : ‖D z - D 0‖ ≤ K * ‖η‖ :=
    (hl z (((hs z).mp hz).trans hη)).trans (mul_le_mul_of_nonneg_left ((hs z).mp hz) hK)
  have h := (convex_closedBall (0 : E) ‖η‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    h₁ h₂ ((hs 0).mpr (by simp)) ((hs η).mpr le_rfl)
  rw [map_zero, sub_zero, sub_zero, sub_right_comm, ← sub_add_eq_sub_sub] at h
  simpa only [affineForce, pow_two, mul_assoc] using h

section Moments

variable {X : Type*} [MeasurableSpace X]

/-- The central-force stiffness moment in three dimensions. -/
def stiffness (μ : Measure X) (w : X → ℝ) (a : X → Fin 3 → ℝ) (i j k l : Fin 3) :=
  ∫ x, w x * a x i * a x j * a x k * a x l ∂μ

def delta (i j : Fin 3) : ℝ := if i = j then 1 else 0

def isotropic (lam μ₀ : ℝ) (i j k l : Fin 3) :=
  lam * delta i j * delta k l + μ₀ * (delta i k * delta j l + delta i l * delta j k)

theorem cauchy_symmetry (μ : Measure X) (w : X → ℝ) (a : X → Fin 3 → ℝ)
    (i j k l : Fin 3) : stiffness μ w a i j k l = stiffness μ w a i k j l := by
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem poisson_quarter (μ : Measure X) (w : X → ℝ) (a : X → Fin 3 → ℝ)
    {lam μ₀ : ℝ} (hμ : 0 < μ₀)
    (hiso : ∀ i j k l, stiffness μ w a i j k l = isotropic lam μ₀ i j k l) :
    lam = μ₀ ∧ lam / (2 * (lam + μ₀)) = 1 / 4 := by
  have h := cauchy_symmetry μ w a 0 0 1 1
  rw [hiso, hiso] at h
  simp [isotropic, delta] at h
  refine ⟨h, ?_⟩
  rw [h]
  field_simp
  ring

end Moments

section MaterialPoints

variable {X ι : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [CompleteSpace E]

def nodalMeasure (s : Finset ι) (p : ι → X) (V : ι → ℝ≥0) :=
  ∑ i ∈ s, (V i : ℝ≥0∞) • Measure.dirac (p i)

theorem nodal_net (s : Finset ι) (p : ι → X) (V : ι → ℝ≥0)
    (q : X → X → E) (x : X) :
    net (nodalMeasure s p V) q x = ∑ i ∈ s, (V i : ℝ) • q x (p i) := by
  have hi (i : ι) (_ : i ∈ s) :
      Integrable (q x) ((V i : ℝ≥0∞) • Measure.dirac (p i)) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.coe_ne_top
  rw [net, nodalMeasure, integral_finsetSum_measure hi]
  simp only [integral_smul_measure, integral_dirac, ENNReal.coe_toReal]

theorem nodal_perturbation (s : Finset ι) (p : ι → X) (V : ι → ℝ≥0)
    (q r : X → X → E) (x : X) {δ : ℝ}
    (h : ∀ i ∈ s, ‖q x (p i) - r x (p i)‖ ≤ δ) :
    ‖net (nodalMeasure s p V) q x - net (nodalMeasure s p V) r x‖ ≤
      (∑ i ∈ s, (V i : ℝ)) * δ := by
  rw [nodal_net, nodal_net]
  simpa only [Quadrature.variation, NNReal.abs_eq] using
    Quadrature.norm_perturbation s (fun i => (V i : ℝ)) (fun i => q x (p i))
      (fun i => r x (p i)) h

end MaterialPoints

end NonLocalLib.Kernel.BondModel
