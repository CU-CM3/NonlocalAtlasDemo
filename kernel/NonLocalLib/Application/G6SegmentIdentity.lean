module

public import NonLocalLib.Application.G6ContinuumLowerBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G6, integrating a weak gradient over interior segments
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open Metric Module
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D : Set E} {V : Finset E} {R δ L B M : ℝ} {x h k : E}
    {u : E → ℝ} {g : E → E}
open scoped ContDiff
open NonLocalLib.Kernel.BondScale
variable {f d e v : E → ℝ} {z : E} {r : ℝ}
variable {t : ℝ}

def unitTime : Measure ℝ := volume.restrict (Icc 0 1)

theorem time_prob : IsProbabilityMeasure unitTime := by
  constructor
  simp [unitTime,Real.volume_Icc]

attribute [local instance] time_prob

theorem travel (h : E) :
    MeasurePreserving (fun p : ℝ × E => p.2+p.1 • h) (unitTime.prod volume) volume := by
  have hm : Measurable (fun p : ℝ × E => p.2+p.1 • h) :=
    measurable_snd.add (measurable_fst.smul measurable_const)
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,Measure.prod_apply (hm hs)]
  have he (t : ℝ) :
      volume (Prod.mk t ⁻¹' ((fun p : ℝ × E => p.2+p.1 • h) ⁻¹' s)) = volume s :=
    (measurePreserving_add_right volume (t • h)).measure_preimage hs.nullMeasurableSet
  simp only [he,lintegral_const,measure_univ,mul_one]

theorem time_mean {f : ℝ → ℝ} (h : Integrable (fun t => f t ^ 2) unitTime) :
    (∫ t, f t ∂unitTime)^2 ≤ ∫ t, f t ^ 2 ∂unitTime := by
  by_cases hi : Integrable f unitTime
  · let m := ∫ t, f t ∂unitTime
    have hb : (∫ t, 2*m*f t - m^2 ∂unitTime) ≤ ∫ t, f t ^ 2 ∂unitTime := by
      refine integral_mono ((hi.const_mul _).sub (integrable_const _)) h (fun t => ?_)
      change 2*m*f t - m^2 ≤ f t ^ 2
      linarith only [sq_nonneg (f t-m)]
    rw [integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul,integral_const,
      probReal_univ,one_smul] at hb
    unfold m at hb
    linarith only [hb]
  rw [integral_undef hi,zero_pow (by decide : 2 ≠ 0)]
  exact integral_nonneg fun _ => sq_nonneg _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Test.slide (hf : Test (strip D h) f) (ht : t ∈ Icc (0:ℝ) 1) :
    Test D (fun x => f (x-t • h)) := by
  refine ⟨hf.regular.comp (contDiff_id.sub contDiff_const),
    hf.compact.comp_homeomorph (Homeomorph.subRight (t • h)),?_⟩
  have hs : tsupport (fun x => f (x-t • h)) ⊆ (fun x => x-t • h) ⁻¹' tsupport f :=
    closure_minimal (fun _ hx => subset_closure hx)
      ((isClosed_tsupport f).preimage (continuous_id.sub continuous_const))
  intro x hx
  simpa using hf.inside (hs hx) t ht

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Test.slide_diff (hf : Test (strip D h) f) (t : ℝ) (x : E) :
    diff (fun y => f (y-t • h)) h x = diff f h (x-t • h) := by
  have hd : HasFDerivAt (fun y => y-t • h) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id (𝕜:=ℝ) x).sub_const _
  have he := (hf.regular.differentiable (by simp) (x-t • h)).hasFDerivAt.comp x hd
  unfold diff
  exact congrArg (fun A : E →L[ℝ] ℝ => A h) he.fderiv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Test.line_integral (hf : Test D f) (h x : E) :
    (∫ t, -diff f h (x-t • h) ∂unitTime) = f (x-h) - f x := by
  have hc : Continuous (fun t : ℝ => -diff f h (x-t • h)) :=
    (((hf.regular.continuous_fderiv (by simp)).comp
      (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply continuous_const).neg
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun t _ => hf.diff_line h x t) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc] at he
  simpa only [unitTime,one_smul,zero_smul,sub_zero] using he

#print axioms time_prob
#print axioms travel
#print axioms time_mean
#print axioms Test.slide
#print axioms Test.slide_diff
#print axioms Test.line_integral

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open Metric Module
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D : Set E} {V : Finset E} {R δ L B M : ℝ} {x h k : E}
    {u : E → ℝ} {g : E → E}
open scoped ContDiff
open NonLocalLib.Kernel.BondScale
variable {f d e v : E → ℝ} {z : E} {r : ℝ}
variable {t : ℝ}
attribute [local instance] time_prob
local notation "vol" => (volume : Measure E)

/-- Average over the position on a unit interval. -/
def pathMean (F : ℝ → E → ℝ) (x : E) := ∫ t, F t x ∂unitTime

theorem mean_mem {F : ℝ → E → ℝ}
    (hi : MemLp (Function.uncurry F) 2 (unitTime.prod vol)) :
    MemLp (pathMean F) 2 volume := by
  have hm : AEStronglyMeasurable (fun p : E × ℝ => F p.2 p.1) ((vol).prod unitTime) :=
    hi.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.measurePreserving_swap.quasiMeasurePreserving
  apply (memLp_two_iff_integrable_sq hm.integral_prod_right').mpr
  have hs := hi.integrable_sq
  refine hs.integral_prod_right.mono'
    (hm.integral_prod_right'.aemeasurable.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hs.prod_left_ae] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact time_mean (f:=fun t => F t x) hx

theorem mean_bound {F : ℝ → E → ℝ}
    (hi : MemLp (Function.uncurry F) 2 (unitTime.prod vol)) :
    (∫ x, pathMean F x ^ 2) ≤ ∫ t, ∫ x, F t x ^ 2 ∂vol ∂unitTime := by
  have hs := hi.integrable_sq
  rw [integral_integral_swap (f:=fun t x => F t x ^ 2) hs]
  refine integral_mono_ae (mean_mem hi).integrable_sq hs.integral_prod_right ?_
  filter_upwards [hs.prod_left_ae] with x hx
  exact time_mean (f:=fun t => F t x) hx

theorem mean_pair {F : ℝ → E → ℝ}
    (hi : MemLp (Function.uncurry F) 2 (unitTime.prod vol)) (hf : MemLp f 2 volume) :
    (∫ x, f x * pathMean F x) = ∫ t, ∫ x, f x * F t x ∂vol ∂unitTime := by
  have hm : MemLp (fun p : ℝ × E => f p.2) 2 (unitTime.prod vol) :=
    hf.comp_measurePreserving measurePreserving_snd
  have hj : Integrable (Function.uncurry (fun t x => f x * F t x)) (unitTime.prod vol) :=
    hm.integrable_mul hi
  rw [integral_integral_swap hj]
  simp only [pathMean,integral_const_mul]

#print axioms mean_mem
#print axioms mean_bound
#print axioms mean_pair

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open Metric Module
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D : Set E} {V : Finset E} {R δ L B M : ℝ} {x h k : E}
    {u : E → ℝ} {g : E → E}
open scoped ContDiff
open NonLocalLib.Kernel.BondScale
variable {f d e v : E → ℝ} {z : E} {r : ℝ}
variable {t : ℝ}
attribute [local instance] time_prob
local notation "vol" => (volume : Measure E)

theorem shift_pair (f u : E → ℝ) (k : E) :
    (∫ x, f x * u (x+k)) = ∫ x, f (x-k) * u x := by
  simpa only [sub_add_cancel] using
    (integral_sub_right_eq_self (μ:=volume) (fun x => f x * u (x+k)) k).symm

theorem path_parts (hg : Gradient D u g) (hf : Test (strip D h) f)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x, u x * (-diff f h (x-t • h))) = ∫ x, f x * ⟪h,g (x+t • h)⟫ := by
  have hh := (hg.deriv h).parts _ (hf.slide ht)
  simp_rw [hf.slide_diff] at hh
  have he := shift_pair f (fun x => ⟪h,g x⟫) (t • h)
  simp only [mul_neg,integral_neg,mul_comm (u _) (diff _ _ _)]
  exact hh.symm.trans he.symm

theorem Gradient.path_identity (hg : Gradient D u g) (hu : Square u) (hd : IsOpen D)
    (h : E) :
    ∀ᵐ x ∂volume, x ∈ strip D h →
      u (x+h)-u x = pathMean (fun t y => ⟪h,g (y+t • h)⟫) x := by
  let C := fun (t : ℝ) (x : E) => ⟪h,g (x+t • h)⟫
  have hc : MemLp (Function.uncurry C) 2 (unitTime.prod vol) :=
    (hg.deriv h).mem.comp_measurePreserving (travel h)
  have hv : MemLp (fun x => u (x+h)) 2 volume :=
    hu.memLp.comp_measurePreserving (measurePreserving_add_right volume h)
  refine test_eq (d:=fun x => u (x+h)-u x) (e:=pathMean C) (open_strip hd h)
    (hv.sub hu.memLp) (mean_mem hc) (fun f hf => ?_)
  let A := fun (t : ℝ) (x : E) => -diff f h (x-t • h)
  have ha : MemLp (Function.uncurry A) 2 (unitTime.prod vol) := by
    have ha' : MemLp (fun p : ℝ × E => -diff f h (p.2 + p.1 • -h)) 2 (unitTime.prod vol) :=
      ((hf.direction h).comp_measurePreserving (travel (-h))).neg
    change MemLp (fun p : ℝ × E => -diff f h (p.2-p.1 • h)) 2 (unitTime.prod vol)
    simpa only [smul_neg,sub_eq_add_neg] using ha'
  have hi : (∫ x, f x * (u (x+h)-u x)) = ∫ x, u x * pathMean A x := by
    simp_rw [mul_sub,pathMean,A,hf.line_integral,mul_sub]
    have hs : MemLp (fun x => f (x-h)) 2 volume :=
      hf.mem.comp_measurePreserving (measurePreserving_sub_right volume h)
    rw [integral_sub (mul_int hf.mem hv) (mul_int hf.mem hu.memLp),
      integral_sub (mul_int hu.memLp hs) (mul_int hu.memLp hf.mem),shift_pair f u]
    simp only [mul_comm (u _) (f _)]
  rw [hi,mean_pair ha hu.memLp,mean_pair hc hf.mem]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact path_parts hg hf ht

#print axioms shift_pair
#print axioms path_parts
#print axioms Gradient.path_identity

end NonLocalLib.Application.G6.Physical
