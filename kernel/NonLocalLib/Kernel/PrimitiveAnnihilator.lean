module
public import NonLocalLib.Kernel.PrimitiveRamps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A positive pairing vanishes if its ramp tests vanish
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Primitive
open scoped RealInnerProductSpace
open MeasureTheory Set Filter Topology
variable {a b : ℝ → ℝ} {r Y : ℝ}

/-- A scalar version of the density argument for a weighted cylinder.
The first pair is dual to the section and its vertical velocity. -/
theorem ramp_annihilator {u v : ℝ → ℝ} (hY : 0 ≤ Y)
    (ha : IntervalIntegrable a volume 0 Y) (hb : IntervalIntegrable b volume 0 Y)
    (ht : ∀ r ∈ Icc (0:ℝ) Y, (∫ y in (0:ℝ)..r, a y * (y-r) + b y) = 0)
    (hv : IntervalIntegrable v volume 0 Y)
    (hu : u =ᵐ[volume.restrict (Ioc 0 Y)] fun y => ∫ x in Y..y, v x)
    (hp : ∀ᵐ y ∂volume.restrict (Ioc 0 Y), 0 ≤ a y * u y + b y * v y) :
    ∀ᵐ y ∂volume.restrict (Ioc 0 Y), a y * u y + b y * v y = 0 := by
  let A := fun y => ∫ x in (0:ℝ)..y, a x
  let V := fun y => ∫ x in Y..y, v x
  have hA : AbsolutelyContinuousOnInterval A 0 Y :=
    ha.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hV : AbsolutelyContinuousOnInterval V 0 Y :=
    hv.absolutelyContinuousOnInterval_intervalIntegral right_mem_uIcc
  have hi := (hA.intervalIntegrable_deriv.mul_continuousOn hV.continuousOn).add
    (hV.intervalIntegrable_deriv.continuousOn_mul hA.continuousOn)
  have hq : (fun y => a y * u y + b y * v y) =ᵐ[volume.restrict (Ioc 0 Y)]
      (fun y => deriv A y * V y + A y * deriv V y) := by
    filter_upwards [hu,ramp_flux ha hb hY ht,ae_restrict_of_ae ha.ae_hasDerivAt_integral,
      ae_restrict_of_ae hv.ae_hasDerivAt_integral,ae_restrict_mem measurableSet_Ioc]
      with y hy hz hf hg hm
    have hk : y ∈ uIcc (0:ℝ) Y := by rw [uIcc_of_le hY]; exact Ioc_subset_Icc_self hm
    have h1 : deriv A y = a y := (hf hk 0 left_mem_uIcc).deriv
    have h2 : deriv V y = v y := (hg hk Y right_mem_uIcc).deriv
    rw [hy,hz,h1,h2]
  have he := hA.integral_deriv_mul_eq_sub hV
  rw [intervalIntegral.integral_of_le hY,show V Y = 0 from intervalIntegral.integral_same,
    show A 0 = 0 from intervalIntegral.integral_same,mul_zero,zero_mul,sub_zero] at he
  have hi' : Integrable (fun y => a y * u y + b y * v y) (volume.restrict (Ioc 0 Y)) :=
    hi.1.congr hq.symm
  exact (integral_eq_zero_iff_of_nonneg_ae hp hi').mp ((integral_congr_ae hq).trans he)

#print axioms ramp_annihilator

end NonLocalLib.Kernel.Primitive
