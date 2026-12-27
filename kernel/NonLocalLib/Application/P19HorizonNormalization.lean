module

public import NonLocalLib.Application.P19HorizonCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identify the weighted double integral with the original potential energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Horizon
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open NonLocalLib.Kernel

variable {n : ℕ} {R δ A B K t : ℝ}
local notation "X" => Space n

variable {D : Set (Space n)} {u : Space n → Space n} {v : Space n → ℝ}
variable {ξ h : Space n} {J f : ℝ → ℝ}


variable {μ : Measure (Space n)} [IsFiniteMeasure μ]

variable [IsFiniteMeasure (volume.restrict D)]

theorem fee_prod (hd : 0 < δ) (hf : Cohesive f) (hm : Measurable u) :
    Integrable (Function.uncurry (fee δ f u)) (μ.prod (volume.restrict D)) := by
  obtain ⟨L,hL⟩ := hf.bound
  apply (integrable_const L).mono' (fee_meas hd hf hm).aestronglyMeasurable
  filter_upwards with z
  change ‖fee δ f u z.1 z.2‖ ≤ L
  rw [Real.norm_of_nonneg (fee_nn hd hf _ _ _)]
  exact hL _ (div_nonneg (sq_nonneg _) (mul_nonneg hd.le (norm_nonneg _)))

omit [IsFiniteMeasure (volume.restrict D)] in
theorem density_formula (hd : 0 < δ) (hJ : Influence n J) (f : ℝ → ℝ)
    (u : X → X) (x : X) :
    (∫ y in ball x δ, pairEnergy δ J f u x y) / (δ^n * omega n) =
    (∫ ξ, fee δ f u ξ x ∂bonds n J) / (δ * omega n) := by
  have h := scaled_ball hd (pairEnergy δ J f u x) x
  simp_rw [scaled_pair hd,integral_div] at h
  rw [bonds_formula hJ,div_mul_eq_div_div,div_mul_eq_div_div,div_eq_inv_mul (∫ y in ball x δ, pairEnergy δ J f u x y) (δ^n),← h]

theorem pd_formula (hD : MeasurableSet D) (hd : 0 < δ) (hf : Cohesive f)
    (hJ : Influence n J) (U : Field D) :
    PD δ J f U =
    (∫ ξ, bodyInt D (fee δ f (extension U)) ξ ∂bonds n J) / (δ * omega n) := by
  have := finite_bonds hJ
  have hi := fee_prod (D:=D) (μ:=bonds n J) hd hf (ext_meas hD U)
  unfold PD bodyInt
  simp_rw [density_formula hd hJ,integral_div]
  rw [integral_integral_swap hi]

end NonLocalLib.Application.P19.Horizon
