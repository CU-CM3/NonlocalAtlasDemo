module

public import NonLocalLib.Application.I6GradedProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The reduction-of-order primitive at the singular endpoint
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}


def density (s m y : ℝ) := y^(2*s-1) * (mode s m y ^ 2)⁻¹

def primitive (s m y : ℝ) := ∫ r in (0:ℝ)..y, density s m r

theorem density_integrable (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) (hy : 0 ≤ y) :
    IntervalIntegrable (density s m) volume 0 y := by
  have h : IntervalIntegrable (fun r : ℝ => r^(2*s-1)) volume 0 y :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith [hs.1])
  apply h.mul_continuousOn
  rw [uIcc_of_le hy]
  exact (((continuous_mode hs hm).mono Icc_subset_Ici_self).pow 2).inv₀
    fun x _ => (sq_pos_of_pos (positive_mode hs.1 hm x)).ne'

theorem primitive_zero (s m : ℝ) : primitive s m 0 = 0 := by simp [primitive]

theorem primitive_mono (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) :
    MonotoneOn (primitive s m) (Ici 0) := by
  intro u hu v hv huv
  apply intervalIntegral.integral_mono_interval le_rfl hu huv _ (density_integrable hs hm hv)
  apply (ae_restrict_mem measurableSet_Ioc).mono
  intro r hr
  change 0 ≤ density s m r
  unfold density
  have := hr.1
  positivity

theorem primitive_nonneg (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) (hy : 0 ≤ y) :
    0 ≤ primitive s m y := by
  simpa only [primitive_zero] using primitive_mono hs hm (show (0:ℝ) ∈ Ici 0 from le_rfl) (mem_Ici.mpr hy) hy

theorem primitive_cont (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) (hY : 0 ≤ Y) :
    ContinuousOn (primitive s m) (Icc 0 Y) := by
  have h := intervalIntegral.continuousOn_primitive_interval'
    (density_integrable hs hm hY) left_mem_uIcc
  rw [uIcc_of_le hY] at h
  exact h

theorem primitive_slope (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) (hy : 0 < y) :
    HasDerivAt (primitive s m) (density s m y) y := by
  have h : ∀ x ∈ Ioi (0 : ℝ), ContinuousAt (density s m) x := by
    intro x hx
    have hx' : 0 < x := hx
    exact ((continuousAt_id.rpow_const (Or.inl hx'.ne'))).mul
      (((mode_slope hs hm hx').continuousAt.pow 2).inv₀
        (sq_pos_of_pos (positive_mode hs.1 hm _)).ne')
  exact intervalIntegral.integral_hasDerivAt_right (density_integrable hs hm hy.le)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi h y hy) (h y hy)

end NonLocalLib.Application.I6.Graded
