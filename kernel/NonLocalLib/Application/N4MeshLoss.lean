module

public import NonLocalLib.Application.N4MeshCross
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A first-order translation bound for the contribution from a single cell
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s p L A B h C R r t ε : ℝ} {u v f g : E → ℝ} {Ω K : Set E} {x y z a : E}

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

namespace Grid

variable (M : Grid Ω R h)


omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem loss_int (hΩ : μ Ω ≠ ⊤) (L : ℝ) (z : E) (K : Set E) (hK : K ∈ M.cells) :
    Integrable (M.loss L z K) μ := by
  have hm : MeasurableSet (layer (interior K) z) :=
    isOpen_interior.measurableSet.diff (isOpen_interior.measurableSet.preimage
      (continuous_const.add continuous_id).measurable)
  exact (integrableOn_const (measure_ne_top_of_subset sdiff_subset
    (M.finite hΩ hK))).integrable_indicator hm

theorem loss_bound (hΩ : μ Ω ≠ ⊤) (hR : 0 ≤ R) (hh : h ≤ 1)
    (L : ℝ) (z : E) (K : Set E) (hK : K ∈ M.cells) :
    (∫ x, M.loss L z K x ∂μ) ≤
      (2*L^2*R*(finrank ℝ E:ℝ)*‖z‖)*μ.real (interior K) := by
  have hm : MeasurableSet (layer (interior K) z) :=
    isOpen_interior.measurableSet.diff (isOpen_interior.measurableSet.preimage
      (continuous_const.add continuous_id).measurable)
  unfold loss
  rw [integral_indicator_const _ hm,smul_eq_mul]
  have h1 := layer_measure μ (M.convex K hK).interior isOpen_interior.measurableSet
    (M.finite hΩ hK) (M.radius K hK) (M.ball K hK) z
  have hs : M.w K^2 ≤ R*M.r K := by
    have hw := M.width hK
    have hl := (M.fine _ hK).trans hh
    exact (show M.w K^2 ≤ M.w K by nlinarith only [hw,hl]).trans (M.regular K hK)
  calc
    _ = (2*L^2) * (M.w K^2*μ.real (layer (interior K) z)) := by ring
    _ ≤ (2*L^2) * (R*M.r K*μ.real (layer (interior K) z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs measureReal_nonneg) (by positivity)
    _ = (2*L^2*R) * (M.r K * μ.real (layer (interior K) z)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*L^2*R)).trans_eq (by ring)

end Grid

end NonLocalLib.Application.N4.Conforming
