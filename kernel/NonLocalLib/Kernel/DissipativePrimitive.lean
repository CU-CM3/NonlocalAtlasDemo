module

public import NonLocalLib.Kernel.MotionPrimitive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A uniqueness test without differentiating the state

In an integrated diffusion equation the time primitive of the
potential gradient can be paired with its own derivative. If the
pairing is nonpositive the primitive vanishes on the full interval.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.DissipativePrimitive

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel.Trajectory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ} {g : ℝ → H}

def accum (g : ℝ → H) (t : ℝ) := ∫ s in (0:ℝ)..t, g s

omit [CompleteSpace H] in
@[simp] theorem initial (g : ℝ → H) : accum g 0 = 0 := by simp [accum]

theorem zero (hT : 0 ≤ T) (hi : IntervalIntegrable g volume 0 T)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), ⟪accum g t,g t⟫ ≤ 0) :
    (∀ t ∈ Icc 0 T, accum g t = 0) ∧ ∀ᵐ t ∂volume.restrict (Icc 0 T), g t = 0 := by
  obtain ⟨ha,hg⟩ := velocity_primitive (v := accum g) hT hi
    (fun t _ => by rw [initial,zero_add]; rfl)
  let y := fun t => ‖accum g t‖ ^ 2
  have hy : ∀ᵐ t ∂volume.restrict (Icc 0 T), deriv y t ≤ 0 := by
    filter_upwards [hd,hg] with t ht he
    rw [show deriv y t = _ from he.norm_sq.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) ht
  have hz : ∀ t ∈ Icc 0 T, accum g t = 0 := by
    intro t ht
    have hay : AbsolutelyContinuousOnInterval y 0 t :=
      (ac_norm_sq ha).mono (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT]))
    have he : (∫ r in (0:ℝ)..t, deriv y r) ≤ 0 := by
      rw [intervalIntegral.integral_of_le ht.1]
      exact integral_nonpos_of_ae (ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hy)
    rw [hay.integral_deriv_eq_sub,show y 0 = 0 by simp [y],sub_zero] at he
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _)))
  refine ⟨hz,?_⟩
  have ho : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), t ∈ Ioo 0 T := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hg,ho] with t he ht
  have hc : accum g =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact hz s hs
  exact he.unique ((hasDerivAt_const t (0:H)).congr_of_eventuallyEq hc)

omit [CompleteSpace H] in
theorem sub {f : ℝ → H} (ht : 0 ≤ T)
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T)
    {t : ℝ} (h : t ∈ Icc 0 T) : accum (f-g) t = accum f t - accum g t := by
  have hi : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht,uIcc_of_le h.1]
    exact Icc_subset_Icc_right h.2
  exact intervalIntegral.integral_sub (hf.mono_set hi) (hg.mono_set hi)

end NonLocalLib.Kernel.DissipativePrimitive
