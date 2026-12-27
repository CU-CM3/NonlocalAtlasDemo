module

public import NonLocalLib.Application.N4MeshLoss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the boundary layers without counting faces or assuming quasi-uniformity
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


def stepC (μ : Measure E) (Ω : Set E) (L R : ℝ) :=
  μ.real Ω * (L^2+2*L^2*R*(finrank ℝ E:ℝ))

theorem piece_bound (hΩ : μ Ω ≠ ⊤) (ho : IsOpen Ω) (hR : 0 ≤ R) (hh : h ≤ 1)
    (L : ℝ) (z : E) (hz : ‖z‖ ≤ 1) :
    Integrable (M.piece L z) μ ∧
      (∫ x, M.piece L z x ∂μ) ≤ stepC μ Ω L R*‖z‖^(1:ℝ) := by
  have hb : Integrable (Ω.indicator fun _ => (L*‖z‖)^2) μ :=
    (integrableOn_const hΩ).integrable_indicator ho.measurableSet
  have hi := M.loss_int hΩ L z
  have h := integrable_finsetSum M.cells hi
  refine ⟨hb.add h,?_⟩
  unfold piece
  rw [integral_add hb h,integral_indicator_const _ ho.measurableSet,
    smul_eq_mul,integral_finsetSum M.cells hi,rpow_one]
  have hs : (∑ K ∈ M.cells, ∫ x, M.loss L z K x ∂μ) ≤
      (2*L^2*R*(finrank ℝ E:ℝ)*‖z‖)*μ.real Ω := by
    refine (Finset.sum_le_sum (M.loss_bound hΩ hR hh L z)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (M.total hΩ) (by positivity)
  have hj := mul_le_mul_of_nonneg_left
    (show ‖z‖^2 ≤ ‖z‖ by nlinarith only [hz,norm_nonneg z])
    (mul_nonneg (measureReal_nonneg (μ := μ) (s := Ω)) (sq_nonneg L))
  unfold stepC
  linarith only [hs,hj]

theorem step_result (hΩ : μ Ω ≠ ⊤) (ho : IsOpen Ω) (hR : 0 ≤ R) (hh : h ∈ Icc (0:ℝ) 1)
    (hs : 0 < s) (hl : s < 1/2) (hf : Regular L B f) (ht : Test Ω f)
    (hsf : Sob μ s f) (hi : cthickening h (tsupport f) ⊆ Ω) :
    Solution μ s Ω (M.step f) ∧ size μ s (f-M.step f) ≤
      bound μ s 1 (μ.real Ω*L^2) (4*(μ.real Ω*L^2)+|2*stepC μ Ω L R|) h := by
  have ha := M.step_approx μ hf ht hh.1
  exact ha.admit ho hΩ ht hsf hi hh hs (by linarith)
    (pay_shift (ha.base ho hΩ ht hi).1 (M.piece_pays μ ht hf) (M.piece_bound hΩ ho hR hh.2 L))

#print axioms step_result

end Grid

end NonLocalLib.Application.N4.Conforming
