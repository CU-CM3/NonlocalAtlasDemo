module

public import NonLocalLib.Application.M11Driven
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# M11, estimating the dual load of a concentrated solution

The constant multiplying the support radius depends only on the fixed
interaction. The small support can be chosen after a proposed stability
constant has been specified, on the same domain at the same radius.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.M11.Stability

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase ViscousPhase RegionField RadialMass
open NonLocalLib.Application.M11.Limit

variable {d : ℕ}

variable (i : Fin d) (f : Test d)

def weight (r : ℝ) := (1 + coefficient i) * (2*r) + 4*r^2

theorem small_radius (M : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ M * weight i r ^ 2 < 1 := by
  have h : Continuous (fun r : ℝ => M * weight i r ^ 2) := by unfold weight; fun_prop
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), M * weight i r ^ 2 < 1 := by
    exact (h.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (gt_mem_nhds (by simp [weight] : M * weight i 0 ^ 2 < 1))
  have ha : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hb : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  exact (ha.and (hb.and he)).exists

theorem dual_load {r : ℝ} (hr : 0 < r)
    (hs : tsupport f.fn ⊆ closedBall 0 r) (hf : 0 < ‖f.field‖)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    dual (ballRegion d) ((mode i f).g t) ≤ weight i r * ‖f.source‖ := by
  obtain ⟨_,hg,hu⟩ := f.large i hr hs hf
  have hb := positive_coefficient i
  have ha : 0 ≤ 1+coefficient i*t := by linarith [mul_nonneg hb.le ht.1]
  have he : 1+coefficient i*t ≤ 1+coefficient i := by
    exact add_le_add_right (mul_le_of_le_one_right hb.le ht.2) _
  refine (f.source_test (1+coefficient i*t)).trans ?_
  rw [abs_of_nonneg ha]
  have hk := mul_le_mul he hg (norm_nonneg _) (by linarith)
  unfold weight
  linarith only [hu,hk]

def cost (D : Region d) (a b : Run D) :=
  ∫ t, (dual D (a.g t-b.g t)) ^ 2 ∂time 1

theorem cost_le {r : ℝ} (hr : 0 < r)
    (hs : tsupport f.fn ⊆ closedBall 0 r) (hf : 0 < ‖f.field‖) :
    Integrable (fun t => dual (ballRegion d)
      ((mode i f).g t - (mode i (vacant d)).g t) ^ 2) (time 1) ∧
    cost (ballRegion d) (mode i f) (mode i (vacant d)) ≤ (weight i r * ‖f.source‖) ^ 2 := by
  have hi := (time_class (((dual_cont _).comp
    ((load_cont i f).sub (load_cont i (vacant d)))).pow 2) 1).integrable le_rfl
  refine ⟨hi,?_⟩
  unfold cost
  have h := integral_mono_ae hi (integrable_const ((weight i r * ‖f.source‖) ^ 2)) (by
    filter_upwards [show ∀ᵐ t ∂time 1, t ∈ Icc 0 1 from ae_restrict_mem measurableSet_Icc]
      with t ht
    change dual (ballRegion d) ((mode i f).g t - (mode i (vacant d)).g t)^2 ≤
      (weight i r * ‖f.source‖)^2
    rw [(vacant_data i t).2,sub_zero]
    exact pow_le_pow_left₀ (dual_nonneg _ _) (dual_load i f hr hs hf ht) _)
  rw [integral_const,probReal_univ,one_smul] at h
  exact h

end NonLocalLib.Application.M11.Stability
