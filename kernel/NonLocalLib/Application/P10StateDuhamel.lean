module

public import NonLocalLib.Application.P10StateTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing to the limit in the accumulated equation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {V U Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {V' U' Z' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup U'] [NormedSpace ℝ U'] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']

variable {R : Bridge U V Z} {T : Bridge U' V' Z'} {D : Pairing R T}
  {δ : Measure ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

open NonLocalLib.Kernel.LinearEvolution NonLocalLib.Kernel.SecondOrder
variable {t : ℝ}
local notation "τ" => Measure.restrict (volume : Measure ℝ) (Icc 0 t)

variable [CompleteSpace V] [CompleteSpace V'] [CompleteSpace Z] [CompleteSpace U']
    {a : ℕ → ℝ → V} {u : ℝ → Z}


omit [CompleteSpace Z] [CompleteSpace U'] [CompleteSpace V'] in
theorem kernel_cont (A : V →L[ℝ] V) {b : ℝ → V} (hb : ContinuousOn b (Icc 0 t))
    {s : ℝ} (hs : s ∈ Icc 0 t) (B : V →L[ℝ] V' →L[ℝ] ℝ) (z : V') :
    ContinuousOn (fun r => B (prop A (s-r) (b r)) z) (Icc 0 s) :=
  (B.flip z).continuous.comp_continuousOn
    (((prop_continuous _).comp (continuous_const.sub continuous_id)).continuousOn.clm_apply
      (hb.mono (Icc_subset_Icc_right hs.2)))

theorem WeakPath.duhamel (h : WeakPath D t a u) (A : Entry D) :
    WeakPath D t (fun n => response (A.direct.micro n) (a n) 0)
      (response A.direct.effective u 0) := by
  obtain ⟨c,hc⟩ := h.uniform
  let b := max 0 c
  have hb : 0 ≤ b := le_max_left _ _
  have hi (n s) (hs : s ∈ Icc 0 t) := (hc n s hs).trans (le_max_right 0 c)
  obtain ⟨k,hk⟩ := A.dual.uniform
  have key (n) (s : ℝ) (hs : s ∈ Icc 0 t) (z : V') (r : ℝ) (hr : r ∈ Icc 0 s) :
      ‖D.bulk (prop (A.direct.micro n) (s-r) (a n r)) z‖ ≤ b * (Real.exp (k*t)*‖z‖) :=
    through_bound A hb hk n (hi n r ⟨hr.1,hr.2.trans hs.2⟩)
      (show s-r ∈ Icc 0 t from ⟨sub_nonneg.mpr hr.2,(sub_le_self _ hr.1).trans hs.2⟩) z
  refine ⟨fun n s hs => ((response_solves _ (h.physical n) 0).2 s hs).continuousWithinAt,
    fun s hs => ((response_solves _ h.limit 0).2 s hs).continuousWithinAt,?_,?_⟩
  · intro s hs z
    simp_rw [fun n => response_pair (A.direct.micro n) (h.physical n) hs D.bulk (T.sample n z),
      response_pair A.direct.effective h.limit hs D.limit z]
    apply tendsto_integral_of_dominated_convergence (fun _ => b * (Real.exp (k*t) * ‖z‖))
    · exact fun n => (kernel_cont _ (h.physical n) hs _ _).aestronglyMeasurable measurableSet_Icc
    · exact integrable_const _
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact (key n s hs _ r hr).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (T.le n z) (Real.exp_pos _).le) hb)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact h.through A ⟨hr.1,hr.2.trans hs.2⟩ (sub_nonneg.mpr hr.2) z
  · refine ⟨max t 0 * (b * Real.exp (k*t)),fun n s hs =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_⟩
    intro z
    rw [response_pair _ (h.physical n) hs]
    apply (norm_integral_le_of_norm_le (integrable_const (b * (Real.exp (k*t) * ‖z‖)))
      (ae_restrict_of_forall_mem measurableSet_Icc (key n s hs z))).trans
    rw [setIntegral_const,Real.volume_real_Icc_of_le hs.1,sub_zero,smul_eq_mul]
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hs.2.trans (le_max_left _ _)) (by positivity)

theorem evolve_limit (A : Entry D) (hl : HasLift T) (ht : 0 ≤ t)
    {x : ℕ → V} {y : Z} (hx : Tests D x y) {a : ℕ → Lp V p τ} {u : Lp Z p τ}
    (h : InTime D q a u) :
    WeakPath D t (fun n => evolve (A.direct.micro n) (a n) (x n))
      (evolve A.direct.effective u y) := by
  have w := (WeakPath.constant (t := t) hl hx).add (h.past hl ht)
  exact w.add ((w.duhamel A).apply_entry A)

end NonLocalLib.Application.P10.Periodic.State
