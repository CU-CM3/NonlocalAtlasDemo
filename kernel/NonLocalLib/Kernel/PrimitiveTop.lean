module
public import NonLocalLib.Kernel.BochnerPath
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniqueness of a path with prescribed speed and zero top trace
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Primitive
open scoped RealInnerProductSpace
open MeasureTheory Set Filter Topology
variable {a b : ℝ → ℝ} {r Y : ℝ}

theorem anchored {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {u v : ℝ → H} (hY : 0 ≤ Y) (hu : AbsolutelyContinuousOnInterval u 0 Y)
    (hv : IntervalIntegrable v volume 0 Y) (he : u Y = 0)
    (hd : ∀ᵐ y ∂volume.restrict (Ioc 0 Y), HasDerivAt u (v y) y) :
    EqOn u (fun y => ∫ t in Y..y, v t) (Icc 0 Y) := by
  have hac := hu.sub (primitive_ac hv right_mem_uIcc)
  rw [ae_restrict_iff' measurableSet_Ioc] at hd
  obtain ⟨C,hC⟩ := hac.const_of_ae_hasDerivAt_zero (by
    filter_upwards [hd,hv.ae_hasDerivAt_integral,Measure.ae_ne volume 0] with y hy hi hn hm
    have h0 := hm
    rw [uIcc_of_le hY] at h0
    have hu' := hy ⟨lt_of_le_of_ne h0.1 (Ne.symm hn),h0.2⟩
    simpa only [sub_self] using hu'.sub (hi hm Y right_mem_uIcc))
  have hc := hC Y right_mem_uIcc
  rw [Pi.sub_apply,he,intervalIntegral.integral_same,sub_zero] at hc
  intro y hy
  exact sub_eq_zero.mp ((hC y (by rwa [uIcc_of_le hY])).trans hc.symm)

#print axioms anchored

end NonLocalLib.Kernel.Primitive
