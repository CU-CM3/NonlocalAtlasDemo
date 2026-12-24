module

public import NonLocalLib.Application.N3EnergyAbsolute
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · A pointwise comparison principle without regularity

Tao, Tian and Du (2017), pp. 289–292. A strictly negative
row at a positive point would give a negative integral after
clipping unless its entire positive set were null. A single
row at any such exceptional point then rules it out as well.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {k : ℝ → ℝ≥0} {w : ℝ → ℝ} {c x : ℝ}

theorem internal_eq (k : ℝ → ℝ≥0) (w : ℝ → ℝ) (x : ℝ) :
    (∫ y, insideRow k w x y) = ∫ y in J, interaction k w x y := by
  unfold insideRow interaction
  rw [integral_indicator measurableSet_Ioo]

theorem Absolute.positive_null (h : Absolute k w) (bounds : Internal k w 0 c)
    (hc : 0 < c) : ∀ᵐ x ∂μ, w x ≤ 0 := by
  have m : AEMeasurable (fun x => clip (w x)) μ := measurable_clip.comp_aemeasurable h.meas
  have i : Integrable (fun x => clip (w x)) μ := by
    apply (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (clip_nonneg _)]
    exact clip_le _
  have le : (∫ x in J, ∫ y in J, clippedPair k w x y) ≤
      ∫ x in J, -c * clip (w x) := by
    refine integral_mono_ae h.test_integrable.integral_prod_left (i.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change (∫ y in J, clip (w x) * interaction k w x y) ≤ -c * clip (w x)
    rw [integral_const_mul,← internal_eq,mul_comm (-c)]
    by_cases he : 0 < w x
    · exact mul_le_mul_of_nonneg_left (bounds x hx he).2 (clip_nonneg _)
    rw [clip_zero.mpr (le_of_not_gt he),zero_mul,zero_mul]
  have nn : 0 ≤ᵐ[μ] (fun x => clip (w x)) := Eventually.of_forall fun _ => clip_nonneg _
  have z : (∫ x in J, clip (w x)) = 0 := by
    rw [integral_const_mul, neg_mul] at le
    refine le_antisymm ?_ (integral_nonneg_of_ae nn)
    exact nonpos_of_mul_nonpos_right (by linarith only [h.nonneg,le]) hc
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae nn i).mp z] with y hy
  exact clip_zero.mp hy

theorem Absolute.maximum (h : Absolute k w) (bounds : Internal k w 0 c)
    (hc : 0 < c) (hx : x ∈ J) : w x ≤ 0 := by
  by_contra! bad
  have b := (bounds x hx bad).2
  rw [internal_eq] at b
  have a : 0 ≤ ∫ y in J, interaction k w x y := by
    apply integral_nonneg_of_ae
    filter_upwards [h.positive_null bounds hc] with y hy
    exact mul_nonneg (by positivity : 0 ≤ 2*(k |y-x| : ℝ)) (sub_nonneg.mpr (hy.trans bad.le))
  linarith only [hc,a,b]

#print axioms Absolute.maximum

end NonLocalLib.Application.N3.Mixed
