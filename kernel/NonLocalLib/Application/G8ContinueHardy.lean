module

public import NonLocalLib.Application.G8ContinueUniform
public import NonLocalLib.Kernel.TimeScaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Hardy inequality on the full ball (G8, Theorem 2.6)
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


-- claim: G8-t2-6@1
/-- Theorem 2.6, equation (37), with the ball convention of (26).
Choose a fixed inward dilation with 8 s^(α+2−d) < 1. The gradient
controls the cost of the change of scale, and the trace estimate
controls the discrepancy of the two inner cutoffs. This avoids the
need to assign boundary values on each intermediate sphere.
The constant does not depend on the radius or the function. -/
theorem hardy_theorem (μ : Measure E) [μ.IsAddHaarMeasure] (ha : 0 ≤ a)
    (had : (finrank ℝ E : ℝ) < a+2) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ u G, Weighted μ (ball 0 R) (power a) u G →
      trace μ u 0 = 0 →
      MemLp (fun x => u x / ‖x‖ ^ ((a+2)/2)) 2 (μ.restrict (ball 0 R)) ∧
      (∫ x in ball 0 R, u x^2 / ‖x‖^(a+2) ∂μ) ≤ C * energy μ (ball 0 R) (power a) G := by
  obtain ⟨C,hC,H⟩ := uniform_mass μ ha had
  refine ⟨C,hC,?_⟩
  intro R hR u G U ht
  let m := μ.restrict (ball (0:E) R)
  let δ := fun h : ℝ => if h = 0 then R else |h|
  let F := fun h (x : E) => shell (a+2) (δ h) x * u x^2
  let g := fun x : E => u x^2 / ‖x‖^(a+2)
  let B := C * energy μ (ball (0:E) R) (power a) G
  have hb : 0 ≤ B := mul_nonneg hC.le U.energy_nonneg
  have hp (h) : 0 < δ h := by
    unfold δ
    split
    · exact hR
    · exact abs_pos.mpr (by assumption)
  have hd : Tendsto δ (𝓝[≠] 0) (𝓝 0) := by
    have q : Tendsto (fun h : ℝ => |h|) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero,id_eq] using (tendsto_id.mono_left
        (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ) (a := (0:ℝ)))).abs
    apply q.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (ite_eq_right (show h ≠ 0 from hh)).symm
  have hi (h) : Integrable (F h) m :=
    shell_integrable U.value (by linarith : 0 ≤ a+2) (hp h)
  have hg : ∀ᵐ x ∂m, Tendsto (fun h => F h x) (𝓝[≠] 0) (𝓝 (g x)) := by
    have hn : ∀ᵐ x ∂μ, x ≠ (0:E) := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hn] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hd.eventually (gt_mem_nhds (norm_pos_iff.mpr hx))] with h hh
    unfold F g shell
    rw [max_eq_right hh.le,div_eq_mul_inv,mul_comm]
  have hlim : ∀ᶠ h in 𝓝[≠] (0:ℝ), (∫ x, ‖F h x‖ ∂m) ≤ B := by
    filter_upwards [hd.eventually (gt_mem_nhds hR)] with h hh
    have hn (x) : ‖F h x‖ = F h x :=
      Real.norm_of_nonneg (mul_nonneg (shell_pos x _ (hp h)).le (sq_nonneg _))
    simp_rw [hn]
    exact H R hR u G U ht (δ h) (hp h) hh.le
  obtain ⟨hint,hbound⟩ := NonLocalLib.Kernel.TimeScaling.fatou hi hg hlim tendsto_const_nhds hb
  have hsq : (fun x : E => (u x / ‖x‖ ^ ((a+2)/2))^2) = g := by
    funext x
    unfold g
    rw [div_pow,←rpow_mul_natCast (norm_nonneg x),
      show (a+2)/2 * ↑(2:ℕ) = a+2 by push_cast;ring]
  have hden : Continuous (fun x : E => ‖x‖ ^ ((a+2)/2)) :=
    continuous_norm.rpow_const fun _ => Or.inr (by linarith)
  refine ⟨(memLp_two_iff_integrable_sq
    ((U.value.aemeasurable.div hden.aemeasurable).aestronglyMeasurable)).mpr ?_,?_⟩
  · rw [←hsq] at hint
    exact hint
  · have hn (x) : |g x| = g x := abs_of_nonneg (div_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (norm_nonneg _) _))
    simp_rw [hn] at hbound
    exact hbound

#print axioms hardy_theorem

end NonLocalLib.Application.G8.Balls
