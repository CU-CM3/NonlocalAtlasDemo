module

public import NonLocalLib.Application.P19HorizonAngular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Return full-space coercivity to centers in the body by reversing each bond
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

def ZeroOff (D : Set X) (u : X → X) := ∀ x, x ∉ D → u x = 0

theorem reverse_bond (δ : ℝ) (u : X → X) (ξ x : X) :
    axialSq δ u (-ξ) (x+δ • ξ) = axialSq δ u ξ x := by
  simp only [axialSq,axial,jump,smul_neg,add_neg_cancel_right,norm_neg,inner_neg_right]
  rw [← neg_sub (u (x+δ • ξ)),inner_neg_left,neg_neg]

theorem split_bond (hz : ZeroOff D u) (δ : ℝ) (ξ x : X) :
    axialSq δ u ξ x ≤
    D.indicator (axialSq δ u ξ) x + D.indicator (axialSq δ u (-ξ)) (x+δ • ξ) := by
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx]
    exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => sq_nonneg _) _)
  rw [indicator_of_notMem hx,zero_add]
  by_cases hy : x+δ • ξ ∈ D
  · rw [indicator_of_mem hy,reverse_bond]
  simp [indicator_of_notMem hy,axialSq,axial,jump,hz _ hx,hz _ hy]

theorem region (hD : MeasurableSet D) (hu : MemLp u 2 volume) (hz : ZeroOff D u)
    (δ : ℝ) (ξ : X) :
    whole (axialSq δ u) ξ ≤ bodyInt D (axialSq δ u) ξ + bodyInt D (axialSq δ u) (-ξ) := by
  have h₁ := (axial_int hu δ ξ).indicator hD
  have h₂ := ((axial_int hu δ (-ξ)).indicator hD).comp_add_right (δ • ξ)
  refine (integral_mono (axial_int hu δ ξ) (h₁.add h₂) (split_bond hz δ ξ)).trans_eq ?_
  simp only [Pi.add_apply,integral_add h₁ h₂]
  rw [integral_add_right_eq_self (D.indicator (axialSq δ u (-ξ))),integral_indicator hD,
    integral_indicator hD]
  rfl

theorem returned (he : MeasurePreserving Neg.neg μ μ) (hD : MeasurableSet D)
    (hu : MemLp u 2 volume) (hm : Measurable u) (hz : ZeroOff D u) (δ : ℝ) :
    (∫ ξ, whole (axialSq δ u) ξ ∂μ) ≤ 2 * ∫ ξ, bodyInt D (axialSq δ u) ξ ∂μ := by
  have hi := body_ax_int (μ:=μ) hu hm δ D
  have hj : Integrable (fun ξ => bodyInt D (axialSq δ u) (-ξ)) μ :=
    he.integrable_comp_of_integrable hi
  refine (integral_mono (whole_ax_int hu hm δ) (hi.add hj) (region hD hu hz δ)).trans_eq ?_
  simp only [Pi.add_apply,integral_add hi hj]
  rw [he.integral_comp (MeasurableEquiv.neg X).measurableEmbedding (bodyInt D (axialSq δ u)),two_mul]

end NonLocalLib.Application.P19.Horizon
