module

public import NonLocalLib.Application.C9RotationSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The output distribution is controlled by two powers of the split input
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Rotation
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

local notation "dt" => (volume.restrict (Ioi (0:ℝ)))
variable {m : ℝ}


variable {T : Field n →L[ℝ] Field n} {U V W : Field n}

theorem Strong.at_level (ht : 0 < t) (ha : 0 < a)
    (hs : Strong T a C) (hi : Integrable (profile r a U t))
    (he : profile r a U t =ᵐ[volume] slice r a t V) :
    Integrable (slice r a t (T V)) ∧
    (∫ x, slice r a t (T V) x) ≤ C * massAt r a U t := by
  obtain ⟨h,e⟩ := slice_input ha ht hi he
  obtain ⟨hV,hb⟩ := hs V h
  refine ⟨((mem_iff ha (Lp.memLp _).aestronglyMeasurable).mp hV).const_mul (t^(r-a-1)),?_⟩
  unfold slice
  rw [integral_const_mul,e,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem level_bound (ht : 0 < t) (ha : 0 < a) (hl : a < r) (hm : r < m)
    (hs : Strong T a b) (hg : Strong T m c)
    (hi : Integrable (profile r a U t)) (hj : Integrable (profile r m U t)) :
    Integrable (profile r 0 (T U) t) ∧ massAt r 0 (T U) t ≤
      (2:ℝ)^a * b * massAt r a U t + (2:ℝ)^m * c * massAt r m U t := by
  obtain ⟨V,W,hu,hv,hw⟩ := split_ae ha hl hm U t
  have hr := ha.trans hl
  have hp := hr.trans hm
  obtain ⟨ix,hx⟩ := hs.at_level ht ha hi hv
  obtain ⟨iy,hy⟩ := hg.at_level ht hp hj hw
  have h : profile r 0 (T U) t ≤ᵐ[volume] (fun x =>
      (2:ℝ)^a * slice r a t (T V) x + (2:ℝ)^m * slice r m t (T W) x) := by
    rw [hu,map_add]
    filter_upwards [Lp.coeFn_add (T V) (T W)] with x he
    rw [profile,he,Pi.add_apply]
    have h1 : 0 ≤ (2:ℝ)^a * slice r a t (T V) x := by unfold slice; positivity
    have h2 : 0 ≤ (2:ℝ)^m * slice r m t (T W) x := by unfold slice; positivity
    by_cases hx : t ≤ ‖T V x + T W x‖
    · by_cases hz : t ≤ 2*‖T V x‖
      · exact (split_norm hr ha ht hz hx).trans (le_add_of_nonneg_right h2)
      have hz' : t ≤ 2*‖T W x‖ := by linarith [norm_add_le (T V x) (T W x)]
      exact (split_norm hr hp ht hz' hx).trans (le_add_of_nonneg_left h1)
    simp only [layer,ite_eq_left hr,ite_eq_right hx]
    exact add_nonneg h1 h2
  have ax := ix.const_mul ((2:ℝ)^a)
  have ay := iy.const_mul ((2:ℝ)^m)
  have hM : AEStronglyMeasurable (profile r 0 (T U) t) volume := ((profile_meas r 0 (T U)).comp
    (measurable_const (a:=t) |>.prodMk measurable_id)).aestronglyMeasurable (μ:=volume)
  have ho : Integrable (profile r 0 (T U) t) := by
    apply (ax.add ay).mono' hM
    filter_upwards [h] with x he
    rw [profile,Real.norm_of_nonneg (layer_pos r 0 (norm_nonneg _) ht.le)]
    exact he
  refine ⟨ho,(integral_mono_ae ho (ax.add ay) h).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add ax ay,integral_const_mul,integral_const_mul,mul_assoc _ b,mul_assoc _ c]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
    (mul_le_mul_of_nonneg_left hy (by positivity))

end NonLocalLib.Application.C9.Rotation
