module

public import NonLocalLib.Application.P19HorizonIncrement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrate the directional bound against the bond measure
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

def whole (F : X → X → ℝ) (ξ : X) := ∫ x, F ξ x

def bodyInt (D : Set X) (F : X → X → ℝ) (ξ : X) := ∫ x in D, F ξ x

theorem angular_int {ν : Measure X} [SFinite ν] {F : X → X → ℝ}
    (hm : Measurable (Function.uncurry F)) (hnn : ∀ ξ x, 0 ≤ F ξ x)
    (h : ∀ ξ, (∫ x, F ξ x ∂ν) ≤ B) :
    Integrable (fun ξ => ∫ x, F ξ x ∂ν) μ := by
  apply (integrable_const B).mono' hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (integral_nonneg (hnn ξ))]
  exact h ξ

theorem whole_ax_int (hu : MemLp u 2 volume) (hm : Measurable u) (δ : ℝ) :
    Integrable (whole (axialSq δ u)) μ :=
  angular_int (axial_meas hm δ) (fun _ _ => sq_nonneg _) (axial_bound hu δ)

theorem body_ax_int (hu : MemLp u 2 volume) (hm : Measurable u) (δ : ℝ) (D : Set X) :
    Integrable (bodyInt D (axialSq δ u)) μ :=
  angular_int (axial_meas hm δ) (fun _ _ => sq_nonneg _) (fun ξ =>
    (setIntegral_le_integral (axial_int hu δ ξ) (ae_of_all _ fun _ => sq_nonneg _)).trans
      (axial_bound hu δ ξ))

theorem body_full (hu : MemLp u 2 volume) (hm : Measurable u) (δ : ℝ) (D : Set X) :
    Integrable (bodyInt D (fullSq δ u)) μ ∧
    (∫ ξ, bodyInt D (fullSq δ u) ξ ∂μ) ≤ μ.real univ * (4 * mass u) := by
  have h (ξ : X) : bodyInt D (fullSq δ u) ξ ≤ 4 * mass u :=
    (setIntegral_le_integral (full_bound hu δ ξ).1 (ae_of_all _ fun _ => sq_nonneg _)).trans
      (full_bound hu δ ξ).2
  have hi : Integrable (bodyInt D (fullSq δ u)) μ :=
    angular_int (full_meas hm δ) (fun _ _ => sq_nonneg _) h
  exact ⟨hi,(integral_mono hi (integrable_const _) h).trans_eq (integral_const _)⟩

theorem averaged (h : UnitMass μ) (hu : MemLp u 2 volume) (hm : Measurable u)
    (hB : 0 < B) (hc : Confined B u) (hd : 0 < δ)
    (hk : ∀ y, K * ‖y‖^2 ≤ covariance μ y) :
    K * mass u ≤ costFactor B δ * ∫ ξ, whole (axialSq δ u) ξ ∂μ := by
  have hh := cov_fubini h hu
  rw [mass,← integral_const_mul]
  refine (integral_mono ((mass_int hu).const_mul _) hh.1 (fun x => hk (u x))).trans ?_
  rw [hh.2,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _)
    ((whole_ax_int hu hm δ).const_mul _) ?_
  filter_upwards [h] with ξ hξ
  rcases eq_or_ne ξ 0 with h0 | h0
  · simp [h0,whole,axialSq,axial]
  exact projected hu hB hc hd (norm_pos_iff.mpr h0) hξ

end NonLocalLib.Application.P19.Horizon
