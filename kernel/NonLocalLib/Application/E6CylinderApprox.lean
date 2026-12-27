module

public import NonLocalLib.Application.E6CylinderEquation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation of every bounded initial datum by elliptic steps
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

open E6Mild (Resolver)
open E6StepMoment NonLocalLib.Kernel ContractiveExtension ImplicitFlow
open E6Continue.Clock (mu mu_pos)
open E6EulerConvergence (Approx)
open E6EulerDefect (loss)

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {m h c B : ℝ} {f g : bounded ν} {J : Resolver ν}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] Base ν} {Z : ℝ → bounded ν → H} {hm : 0 < m}

theorem Scheme.defect (S : Scheme T hm c J Z) (f : bounded ν) (hB : 0 < B)
    (hf : Cap ν f.val B) {ε : ℝ} (hε : 0 < ε) :
    ∃ h > (0:ℝ), (∫ x, loss m (J h f).val f.val x ∂ν) ≤ (1 + 2 * size ν B)*ε := by
  obtain ⟨v,hv,P,hP⟩ := Metric.dense_iff.mp S.dense (state hm f) ε hε
  subst v
  let h := ε/(1+c*‖P‖^2)
  have hc := S.positive
  have hh : 0 < h := by unfold h; positivity
  have h₀ : h*(1+c*‖P‖^2) = ε := div_mul_cancel₀ _ (by positivity)
  refine ⟨h,hh,(S.loss_bound hh f P).trans ?_⟩
  rw [Metric.mem_ball,dist_eq_norm] at hv
  have h₁ := (norm_sub_le _ _).trans (add_le_add
    (bounded_data hB.le (S.bound h hh f B hB.le hf)) (bounded_data hB.le hf))
  have h₂ : 0 ≤ size ν B := (norm_nonneg _).trans (bounded_data hB.le hf)
  have h₃ := mul_le_mul h₁ hv.le (norm_nonneg _) (add_nonneg h₂ h₂)
  linarith only [hh,h₀,h₃]

theorem Scheme.approx (S : Scheme T hm c J Z) : Approx J := by
  intro f δ hδ
  obtain ⟨B,hB,hf⟩ := E6StepMoment.bound f
  choose r hr hd using fun n => S.defect f hB hf (E6Dissipation.ε_pos n)
  let u := fun n => (J (r n) f).val
  have ht : Tendsto (fun n => ∫ x, loss m (u n) f.val x ∂ν) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg (E6EulerDefect.nn hm (u n) f.val)) hd
    simpa only [mul_zero] using E6Dissipation.ε_lim.const_mul (1 + 2 * size ν B)
  obtain ⟨s,hs⟩ := E6EulerDense.subseq hm (fun n => (S.loss_pair (hr n) f).1) ht
  have hc : Tendsto (fun n => ∫ x, |u (s n) x - f.val x| ∂ν) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B+B)
      (fun n => by simpa only [Pi.sub_apply,Real.norm_eq_abs] using
        ((Lp.aestronglyMeasurable (u (s n))).sub (Lp.aestronglyMeasurable f.val)).norm)
      (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [S.bound _ (hr (s n)) f B hB.le hf,hf] with x hx hy
      rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans (add_le_add hx hy)
    filter_upwards [hs] with x hx
    simpa only [sub_self,abs_zero] using (hx.sub_const (f.val x)).abs
  rw [integral_zero] at hc
  obtain ⟨n,hn⟩ := (hc.eventually (gt_mem_nhds hδ)).exists
  exact ⟨_,hr (s n),by rw [E6EulerComparison.dist_eq]; exact hn⟩

#print axioms Scheme.approx

end NonLocalLib.Application.E6Cylinder
