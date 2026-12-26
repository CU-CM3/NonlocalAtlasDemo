module

public import NonLocalLib.Application.G8ContinueDyadic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearity, agreement at continuity points and continuity of averages
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {z : E} {r : ℝ}
open Real NonLocalLib.Kernel.Campanato
variable [Nontrivial E] {Ω : Set E} {u v γ : E → ℝ} {G H : E → E →L[ℝ] ℝ}
  {s a L R : ℝ}


theorem at_point (Z : Label μ Ω γ z a L R) (U : Weighted μ Ω γ u G)
    (ha : (finrank ℝ E : ℝ) < a+2) (hc : ContinuousAt u z) : trace μ u z = u z := by
  have ht := (to_trace Z U ha Z.positive le_rfl).1
  apply tendsto_nhds_unique ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds hδ),mem_nhdsWithin_of_mem_nhds (gt_mem_nhds Z.positive)] with r hr hδ' hR'
  have hr' := mem_Ioi.mp hr
  have hb := Z.subset (mem_Iio.mp hR').le
  let := finite μ z r
  have hi := (restrict_square U.value hb).integrable (by norm_num)
  have hw : IntegrableOn (fun x => u x - u z) (ball z r) μ :=
    hi.sub (integrable_const _)
  have h₁ := norm_integral_le_integral_norm (μ := μ.restrict (ball z r)) (fun x => u x - u z)
  have h₂ := h₁.trans (integrate_bound measurableSet_ball hw.norm (A := ε/2)
    (fun x hx => by rw [←dist_eq_norm]; exact (hd (lt_trans (mem_ball.mp hx) hδ')).le))
  rw [Real.dist_eq, ←shift hi hr',mean,abs_div,abs_of_pos (pos μ z hr')]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [div_le_iff₀ (pos μ z hr'),mul_comm]
  simpa only [Real.norm_eq_abs] using h₂

theorem trace_linear (Z : Label μ Ω γ z a L R) (U : Weighted μ Ω γ u G)
    (V : Weighted μ Ω γ v H) (ha : (finrank ℝ E : ℝ) < a+2) (b d : ℝ) :
    trace μ (fun x => b * u x + d * v x) z = b * trace μ u z + d * trace μ v z := by
  have ht := (to_trace Z U ha Z.positive le_rfl).1
  have hv := (to_trace Z V ha Z.positive le_rfl).1
  apply Tendsto.limUnder_eq
  apply ((ht.const_mul b).add (hv.const_mul d)).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds Z.positive)] with r hr
  have hb := Z.subset (mem_Iio.mp hr).le
  let := finite μ z r
  have hi := (restrict_square U.value hb).integrable (by norm_num)
  have hj := (restrict_square V.value hb).integrable (by norm_num)
  unfold mean
  rw [integral_add (hi.const_mul b) (hj.const_mul d),
    integral_const_mul,integral_const_mul]
  ring

theorem average_bound (h : MemLp u 2 (μ.restrict Ω)) (hb : ball z r ⊆ Ω) (hr : 0 < r) :
    |mean μ z r u| ≤ (√(unit μ))⁻¹ * (r ^ (- ((finrank ℝ E : ℝ) / 2)) * size μ Ω u) := by
  have hm := square_mean (restrict_square h hb) hr
  have hb' := hm.trans (setIntegral_mono_set h.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _) hb.eventuallySubset)
  have hp := unit_pos μ
  have hn : 0 ≤ ∫ x in Ω, u x^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  apply le_of_sq_le_sq _ (by unfold size; positivity)
  apply le_of_mul_le_mul_left _ (pos μ z hr)
  rw [sq_abs]
  apply hb'.trans_eq
  rw [volume_formula μ z hr, mul_pow, inv_pow, Real.sq_sqrt hp.le,
    mul_pow, size, Real.sq_sqrt hn, ← Real.rpow_mul_natCast hr.le,
    show - ((finrank ℝ E : ℝ)/2) * ↑(2:ℕ) = -(finrank ℝ E : ℝ) by push_cast; ring,
    Real.rpow_neg hr.le,Real.rpow_natCast]
  field_simp

theorem mean_difference (h : MemLp u 2 (μ.restrict Ω)) (k : MemLp v 2 (μ.restrict Ω))
    (hb : ball z r ⊆ Ω) (hr : 0 < r) :
    dist (mean μ z r u) (mean μ z r v) ≤ (√(unit μ))⁻¹ *
      (r ^ (- ((finrank ℝ E : ℝ) / 2)) * size μ Ω (u-v)) := by
  let := finite μ z r
  have hi := (restrict_square h hb).integrable (by norm_num)
  have hj := (restrict_square k hb).integrable (by norm_num)
  have ht := average_bound (h.sub k) hb hr
  rw [Real.dist_eq,mean,mean,← sub_div,← integral_sub hi hj]
  exact ht

end NonLocalLib.Application.G8.Balls
