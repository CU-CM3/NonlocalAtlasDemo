module

public import NonLocalLib.Application.N4MeshConstant
public import NonLocalLib.Application.N4MeshCharge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint estimates on and across constant cells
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

namespace Grid

variable (M : Grid Ω R h)


def loss (L : ℝ) (z : E) (K : Set E) : E → ℝ :=
  (layer (interior K) z).indicator fun _ => 2*(L*M.w K)^2

def piece (L : ℝ) (z x : E) :=
  Ω.indicator (fun _ => (L*‖z‖)^2) x + ∑ K ∈ M.cells, M.loss L z K x

theorem loss_nn (L : ℝ) (z x : E) (K : Set E) : 0 ≤ M.loss L z K x :=
  indicator_nonneg (fun _ _ => by positivity) x

theorem piece_pays [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (ht : Test Ω f)
    (hf : Regular L B f) (z : E) :
    ∀ᵐ x ∂μ, Pays (f-M.step f) (M.piece L) z x := by
  filter_upwards [M.in_cells μ] with x hx
  have ha : 0 ≤ Ω.indicator (fun _ => (L*‖z‖)^2) x :=
    indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hb : 0 ≤ ∑ K ∈ M.cells, M.loss L z K x :=
    Finset.sum_nonneg fun K _ => M.loss_nn L z x K
  have hc : 0 ≤ M.piece L z x := add_nonneg ha hb
  refine ⟨hc,?_⟩
  by_cases h : x ∈ Ω
  · obtain ⟨K,hK,hi⟩ := hx h
    by_cases hy : z+x ∈ interior K
    · left
      unfold piece
      rw [indicator_of_mem h,Pi.sub_apply,Pi.sub_apply,M.step_value hK hi,M.step_value hK hy,
        sub_sub_sub_cancel_right,← sq_abs]
      have hl := hf.lip (z+x) x
      rw [dist_eq_norm,add_sub_cancel_right] at hl
      exact (pow_le_pow_left₀ (abs_nonneg _) hl 2).trans (le_add_of_nonneg_right hb)
    right
    have hsingle := Finset.single_le_sum (f := fun J => M.loss L z J x)
      (fun J _ => M.loss_nn L z x J) hK
    have hm : x ∈ layer (interior K) z := ⟨hi,hy⟩
    refine le_trans ?_ (hsingle.trans (le_add_of_nonneg_left ha))
    unfold loss
    rw [indicator_of_mem hm,Pi.sub_apply,← sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      (M.step_err hf hK hi) 2) (by norm_num)
  right
  simpa [ht.out h,(M.step_p0 f).1 x h] using hc

end Grid

end NonLocalLib.Application.N4.Conforming
