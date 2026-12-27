module

public import NonLocalLib.Application.P19HorizonLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrability of the cohesive energy with x restricted to D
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

def fee (δ : ℝ) (f : ℝ → ℝ) (u : X → X) (ξ x : X) := bondCost δ f u (ξ,x)

theorem fee_nn (hd : 0 < δ) (hf : Cohesive f) (u : X → X) (ξ x : X) :
    0 ≤ fee δ f u ξ x :=
  hf.law.nonneg (div_nonneg (sq_nonneg _) (mul_nonneg hd.le (norm_nonneg _)))

theorem fee_meas (hd : 0 < δ) (hf : Cohesive f) (hm : Measurable u) :
    Measurable (Function.uncurry (fee δ f u)) := by
  have mh : Monotone (fun x => f (max x 0)) :=
    fun _ _ hx => hf.mono (le_max_right _ _) (le_max_right _ _) (max_le_max hx le_rfl)
  let g := fun z : X × X => axialSq δ u z.1 z.2 / (δ * ‖z.1‖)
  have hg : Measurable g := (axial_meas hm δ).div (by fun_prop)
  have he : Function.uncurry (fee δ f u) = (fun x => f (max x 0)) ∘ g := by
    funext z
    have hz : 0 ≤ g z := div_nonneg (sq_nonneg _) (by positivity)
    rw [Function.comp_apply,max_eq_left hz]
    rfl
  exact he.symm ▸ mh.measurable.comp hg

theorem fee_int (hd : 0 < δ) (hf : Cohesive f) (hm : Measurable u) :
    (∀ ξ, IntegrableOn (fee δ f u ξ) D) ∧ Integrable (bodyInt D (fee δ f u)) μ := by
  obtain ⟨L,hL⟩ := hf.bound
  have hb (ξ x : X) : fee δ f u ξ x ≤ L :=
    hL _ (div_nonneg (sq_nonneg _) (mul_nonneg hd.le (norm_nonneg _)))
  have hj (ξ : X) : IntegrableOn (fee δ f u ξ) D := by
    apply (integrable_const L).mono'
    · exact ((fee_meas hd hf hm).comp
        (show Measurable (fun x : X => (ξ,x)) by fun_prop)).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (fee_nn hd hf _ _ _)]
    exact hb ξ x
  exact ⟨hj,angular_int (fee_meas hd hf hm) (fee_nn hd hf u) (fun ξ =>
    integral_mono (hj ξ) (integrable_const L) (hb ξ))⟩

end NonLocalLib.Application.P19.Horizon
