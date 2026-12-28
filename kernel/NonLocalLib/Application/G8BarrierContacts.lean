module

public import NonLocalLib.Application.G8BarrierEquation
public import NonLocalLib.Application.G8VoidsBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching the finite quadratic form to the nonnegative graph energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Voids
variable {E ι : Type*} [MetricSpace E] [Fintype ι]
    {z : ℕ → E} {L : ι → E} {g : ι → ℝ} {η : ℝ → ℝ}
    {u : E → ℝ} {d n : ℕ} {r : ℝ} {w : E → ℝ≥0∞}
    {M ζ : ℝ≥0∞} {x y : E}

variable {D : Set E} {v γ : E → ℝ} {C : ℝ≥0∞} {K a A : ℝ}

def contact (η : ℝ → ℝ) (r : ℝ) (w : E → ℝ≥0∞) (x y : E) :=
  (w x).toReal * (ENNReal.ofReal (η (dist y x / r))).toReal

def matrix (z : ℕ → E) (L : ι → E) (n : ℕ)
    (η : ℝ → ℝ) (r : ℝ) (w : E → ℝ≥0∞) (i j : Fin n ⊕ ι) :=
  contact η r w (node z L n i) (node z L n j)

omit [Fintype ι] in
theorem contact_identity (hw : ∀ x, w x ≠ ⊤) (x y : E) :
    bond η r w u x y = ENNReal.ofReal (contact η r w x y * (u y-u x)^2) := by
  unfold contact
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (hw x),ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
  rfl

theorem total_identity (hw : ∀ x, w x ≠ ⊤) :
    total z L n η r w u = ENNReal.ofReal
      (qform (matrix z L n η r w) (u ∘ node z L n)) := by
  let e := fun i j => matrix z L n η r w i j *
    ((u ∘ node z L n) j - (u ∘ node z L n) i)^2
  have he (i j) : 0 ≤ e i j := by unfold e matrix contact; positivity
  have hrow (i) (_ : i ∈ Finset.univ) : 0 ≤ ∑ j, e i j :=
    Finset.sum_nonneg fun j _ => he i j
  change _ = ENNReal.ofReal (∑ i, ∑ j, e i j)
  rw [ENNReal.ofReal_sum_of_nonneg hrow,total]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => he i j)]
  apply Finset.sum_congr rfl
  intro j _
  exact contact_identity hw _ _

end NonLocalLib.Application.G8.Barrier
