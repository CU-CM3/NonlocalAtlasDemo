module

public import NonLocalLib.Application.S15GreenOperator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# S15 · A positive continuous lower bound after two averages

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), pp. 618–620.
https://doi.org/10.1093/imanum/dry011

Clipping an arbitrary L¹ density gives an L² function. Its self-convolution
is continuous by translation in L² and positive at the origin by symmetry.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15.Periodic
open MeasureTheory Set Filter Topology

open UnitAddTorus
open scoped ENNReal

local instance cellHaarOperator : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

namespace Kernel

variable (k : Kernel d)

def clip (x : Cell d) : ℝ := min (k.normalized x) 1

lemma clip_nonneg (x : Cell d) : 0 ≤ k.clip x :=
  le_min (k.normal_nonneg _) zero_le_one

lemma clip_le (x : Cell d) : k.clip x ≤ k.normalized x := min_le_left _ _

lemma clip_even (x : Cell d) : k.clip (-x) = k.clip x := by
  rw [clip, clip, k.normal_even]

lemma clip_mem : MemLp k.clip 2 (law d) := by
  have hm : Measurable k.clip := (k.measurable.div_const _).min measurable_const
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (k.clip_nonneg _)]
  exact min_le_right _ _

lemma clip_integrable : Integrable k.clip (law d) :=
  k.clip_mem.integrable (by norm_num)

lemma clip_mix_continuous : Continuous (mix k.clip k.clip) := by
  let a := k.clip_mem.toLp k.clip
  let tr (x : Cell d) : C(Cell d, Cell d) :=
    ⟨fun t => x - t, continuous_const.sub continuous_id⟩
  have ht : Continuous tr := ContinuousMap.continuous_of_continuous_uncurry tr
    (continuous_fst.sub continuous_snd)
  have hp (x : Cell d) : MeasurePreserving (tr x) (law d) (law d) :=
    Measure.measurePreserving_sub_left (law d) x
  have ha : Continuous (fun _ : Cell d => a) := continuous_const
  have hb := ha.compMeasurePreservingLp ht hp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  apply (ha.inner (𝕜 := ℝ) hb).congr
  intro x
  rw [L2.inner_def, mix_apply]
  refine integral_congr_ae ?_
  have he : (a : Cell d → ℝ) =ᵐ[law d] k.clip := k.clip_mem.coeFn_toLp
  filter_upwards [he, (hp x).quasiMeasurePreserving.ae he,
    Lp.coeFn_compMeasurePreserving a (hp x)] with t h₁ h₂ h₃
  rw [Real.inner_apply, h₁, h₃, Function.comp_apply, h₂]
  rfl

def minor : Field d := ⟨mix k.clip k.clip, k.clip_mix_continuous⟩

lemma minor_nonneg (x : Cell d) : 0 ≤ k.minor x :=
  mix_nonneg k.clip_nonneg k.clip_nonneg x

lemma minor_pos : 0 < k.minor 0 := by
  refine (k.minor_nonneg 0).lt_of_ne ?_
  intro h
  have hzero : ∫ t, (k.clip * k.clip) t ∂law d = 0 := by
    change (0 : ℝ) = ∫ t, k.clip t * k.clip (0 - t) ∂law d at h
    simpa only [Pi.mul_apply, zero_sub, k.clip_even] using h.symm
  have he := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun t => mul_self_nonneg (k.clip t))
    (k.clip_mem.integrable_mul k.clip_mem)).mp hzero
  have hn : k.normalized =ᵐ[law d] 0 := by
    filter_upwards [he] with t ht
    change k.clip t * k.clip t = 0 at ht
    have hc := mul_self_eq_zero.mp ht
    change k.normalized t = 0
    exact le_antisymm (le_of_not_gt fun h => (lt_min h zero_lt_one).ne hc.symm)
      (k.normal_nonneg t)
  have hi := integral_congr_ae hn
  rw [k.integral_one] at hi
  simp at hi

lemma minor_le {f : Field d} (hf : ∀ x, 0 ≤ f x) (x : Cell d) :
    mix k.minor f x ≤ k.step (k.step f) x := by
  change mix (mix k.clip k.clip) f x ≤ _
  rw [mix_assoc k.clip_integrable k.clip_integrable]
  refine integral_mono
    (mix_integrable k.clip_integrable (mix_continuous k.clip_integrable f.continuous) x)
    (mix_integrable k.normal_integrable (k.step f).continuous x) (fun t => ?_)
  refine mul_le_mul (k.clip_le t) ?_ (mix_nonneg k.clip_nonneg hf _) (k.normal_nonneg _)
  exact integral_mono (mix_integrable k.clip_integrable f.continuous _)
    (mix_integrable k.normal_integrable f.continuous _)
    (fun y => mul_le_mul_of_nonneg_right (k.clip_le y) (hf _))

#print axioms minor_pos
#print axioms minor_le

end Kernel
end NonLocalLib.Application.S15.Periodic
