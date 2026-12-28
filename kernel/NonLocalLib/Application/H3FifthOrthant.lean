module

public import NonLocalLib.Application.H3
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Weak limits at moving thresholds in the renewal inverse
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open NonLocalLib.Kernel.InverseClock
namespace Renewal
variable [Fintype I] {z a : I → ℝ} {Y : ℝ → Ω → I → ℝ} {D : W → I → ℝ}


def above (z : I → ℝ) := {v : (I → ℝ) × ℝ | ∀ i, v.2*z i < v.1 i}

theorem above_open (z : I → ℝ) : IsOpen (above z) := by
  rw [above,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt
    (continuous_snd.mul continuous_const) ((continuous_apply i).comp continuous_fst)

theorem above_frontier {y : I → ℝ} (h : (y,1) ∈ frontier (above z)) :
    ¬ ∀ i, y i ≠ z i := by
  rw [(above_open z).frontier_eq] at h
  intro he
  apply h.2
  intro i
  have hc : closure (above z) ⊆ {v | v.2*z i ≤ v.1 i} := closure_minimal
    (fun _ hv => (hv i).le)
    (isClosed_le (continuous_snd.mul continuous_const) ((continuous_apply i).comp continuous_fst))
  have hi : 1*z i ≤ y i := hc h.1
  rw [one_mul] at hi ⊢
  exact lt_of_le_of_ne hi (he i).symm

omit [IsProbabilityMeasure P] in
theorem deterministic_tendsto {k : ℝ → ℝ} (hk : Tendsto k atTop (𝓝 1)) :
    TendstoInMeasure P (fun n _ => k n) atTop (fun _ => 1) := by
  apply tendstoInMeasure_iff_norm.mpr
  intro ε he
  apply tendsto_const_nhds.congr'
  filter_upwards [hk.eventually (Metric.ball_mem_nhds _ he)] with n hn
  rw [Real.dist_eq] at hn
  simp [not_le.mpr hn]

theorem above_limit {k : ℝ → ℝ} (hk : Tendsto k atTop (𝓝 1))
    (h : TendstoInDistribution Y atTop D (fun _ => P) Q)
    (ha : ∀ i, ∀ᵐ w ∂Q, D w i ≠ z i) :
    Tendsto (fun c => P {ω | ∀ i, k c*z i < Y c ω i}) atTop
      (𝓝 (Q {w | ∀ i, z i ≤ D w i})) := by
  have hp := h.prodMk_of_tendstoInMeasure_const Y (fun n _ => k n) D
    (deterministic_tendsto hk) (fun _ => aemeasurable_const)
  have hm := hp.aemeasurable_limit
  have hn : Q.map (fun w => (D w, (1:ℝ))) (frontier (above z)) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hm isClosed_frontier.measurableSet]
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_all_iff.mpr ha] with w hw
    exact fun hf => above_frontier hf hw
  have hh := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hp.tendsto hn
  change Tendsto (fun c => P.map (fun ω => (Y c ω,k c)) (above z)) atTop
    (𝓝 (Q.map (fun w => (D w,1)) (above z))) at hh
  rw [Measure.map_apply_of_aemeasurable hm (above_open z).measurableSet] at hh
  have he : Q ((fun w => (D w,1)) ⁻¹' above z) = Q {w | ∀ i, z i ≤ D w i} := by
    apply measure_congr
    filter_upwards [ae_all_iff.mpr ha] with w hw
    change (∀ i, 1*z i < D w i) ↔ ∀ i, z i ≤ D w i
    apply forall_congr'
    intro i
    rw [one_mul]
    exact ⟨fun h' => h'.le,fun h' => lt_of_le_of_ne h' (hw i).symm⟩
  rw [he] at hh
  apply hh.congr
  intro c
  exact Measure.map_apply_of_aemeasurable (hp.forall_aemeasurable c) (above_open z).measurableSet

#print axioms above_limit

end Renewal

end NonLocalLib.Application.H3Fifth
