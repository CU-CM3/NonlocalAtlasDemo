module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Testing a pair of integrable functions against all anchored ramps
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Primitive
open scoped RealInnerProductSpace
open MeasureTheory Set Filter Topology
variable {a b : ℝ → ℝ} {r Y : ℝ}

/-- Integrating the affine factor by parts removes its moving endpoint. -/
theorem ramp_primitive (ha : IntervalIntegrable a volume 0 r) :
    (∫ y in (0:ℝ)..r, a y * (y-r)) = -(∫ y in (0:ℝ)..r, ∫ x in (0:ℝ)..y, a x) := by
  have hu := ha.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hv : AbsolutelyContinuousOnInterval (fun y : ℝ => y-r) 0 r :=
    (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).sub
      (LipschitzWith.const r).lipschitzOnWith.absolutelyContinuousOnInterval
  have he := hv.integral_mul_deriv_eq_deriv_mul hu
  simp only [sub_self,intervalIntegral.integral_same,zero_mul,mul_zero,zero_sub] at he
  have hd : ∀ y : ℝ, deriv (fun t : ℝ => t-r) y = 1 :=
    fun y => ((hasDerivAt_id' y).sub_const r).deriv
  simp_rw [hd,one_mul] at he
  refine Eq.trans ?_ he
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ha.ae_hasDerivAt_integral] with y hy hi
  rw [(hy (uIoc_subset_uIcc hi) 0 left_mem_uIcc).deriv,mul_comm]

theorem primitives_unique (ha : IntervalIntegrable a volume 0 Y)
    (hb : IntervalIntegrable b volume 0 Y) (hY : 0 ≤ Y)
    (he : ∀ t ∈ Icc (0:ℝ) Y, (∫ x in (0:ℝ)..t, a x) = ∫ x in (0:ℝ)..t, b x) :
    a =ᵐ[volume.restrict (Ioc 0 Y)] b := by
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ha.ae_hasDerivAt_integral,hb.ae_hasDerivAt_integral,Measure.ae_ne volume Y] with y ha' hb' hn hy
  have hi := Ioc_subset_Icc_self hy
  have hu : y ∈ uIcc (0:ℝ) Y := by rwa [uIcc_of_le hY]
  apply (ha' hu 0 left_mem_uIcc).unique
  apply (hb' hu 0 left_mem_uIcc).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hy.1 (lt_of_le_of_ne hy.2 hn)] with t ht
  exact he t ht

/-- The ramp tests identify the flux as the primitive with zero value
at the lower end. Neither function is assumed continuous. -/
theorem ramp_flux (ha : IntervalIntegrable a volume 0 Y)
    (hb : IntervalIntegrable b volume 0 Y) (hY : 0 ≤ Y)
    (ht : ∀ r ∈ Icc (0:ℝ) Y, (∫ y in (0:ℝ)..r, a y * (y-r) + b y) = 0) :
    b =ᵐ[volume.restrict (Ioc 0 Y)] fun y => ∫ x in (0:ℝ)..y, a x := by
  have hi := (ha.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  apply primitives_unique hb hi.intervalIntegrable hY
  intro r hr
  have hu := uIcc_subset_uIcc left_mem_uIcc
    (show r ∈ uIcc (0:ℝ) Y from by rwa [uIcc_of_le hY])
  have he := ht r hr
  have hf : Continuous (fun y : ℝ => y-r) := continuous_id.sub continuous_const
  rw [intervalIntegral.integral_add ((ha.mono_set hu).mul_continuousOn hf.continuousOn)
    (hb.mono_set hu),ramp_primitive (ha.mono_set hu)] at he
  exact (neg_add_eq_zero.mp he).symm

#print axioms ramp_primitive
#print axioms primitives_unique
#print axioms ramp_flux

end NonLocalLib.Kernel.Primitive
