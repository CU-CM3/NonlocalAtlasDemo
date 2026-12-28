module

public import NonLocalLib.Application.E8FifthForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# E8 · Integrating the positive part of a difference

Bonforte, Sire and Vázquez, journal version (2015), pp. 4–19.
The absolutely continuous positive part has derivative equal
to the velocity on the strict positive set and zero on its
complement. Use Fubini to integrate the sign estimate.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : X → X → ℝ} {u : ℝ → X → ℝ} {f g S T : X → ℝ}
    {m a b c h t τ K M B A δ ε p q r x y z : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℝ} {W V : ℝ → X → ℝ}

def unitTime := (volume : Measure ℝ).restrict (Icc 0 1)

instance : IsFiniteMeasure unitTime := by
  unfold unitTime
  exact isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne

theorem excess_derivative {f : ℝ → ℝ} (h : HasDerivAt f y t) :
    deriv (fun r => max (f r) 0) t = if 0 < f t then y else 0 := by
  by_cases ht : 0 < f t
  · rw [ite_eq_left ht]
    apply (h.congr_of_eventuallyEq ?_).deriv
    filter_upwards [h.continuousAt.eventually (lt_mem_nhds ht)] with r hr
    exact max_eq_left hr.le
  rw [ite_eq_right ht]
  have hm : IsLocalMin (fun r => max (f r) 0) t := by
    apply Eventually.of_forall
    intro r
    change max (f t) 0 ≤ max (f r) 0
    rw [max_eq_right (not_lt.mp ht)]
    exact le_max_right _ _
  exact hm.deriv_eq_zero

theorem excess_change {f w : ℝ → ℝ} (h : AbsolutelyContinuousOnInterval f 0 1)
    (hw : ∀ᵐ t ∂unitTime, HasDerivAt f (w t) t) :
    (∫ t, (if 0 < f t then w t else 0) ∂unitTime) = max (f 1) 0 - max (f 0) 0 := by
  have h₁ : AbsolutelyContinuousOnInterval (fun r => max (f r) 0) 0 1 :=
    (LipschitzWith.id.max_const 0).comp_absolutelyContinuousOnInterval h
  have h₂ := h₁.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc] at h₂
  refine Eq.trans (integral_congr_ae ?_) h₂
  filter_upwards [hw] with t ht
  exact (excess_derivative ht).symm

theorem excess_disappears {F W : ℝ → X → ℝ}
    (hf : Measurable (Function.uncurry F))
    (hw : Integrable (Function.uncurry W) (unitTime.prod μ))
    (h₀ : ∀ x, F 0 x ≤ 0)
    (hpath : ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => F t x) 0 1 ∧
      ∀ᵐ t ∂unitTime, HasDerivAt (fun r => F r x) (W t x) t)
    (hs : ∀ᵐ t ∂unitTime, (∫ x, (if 0 < F t x then W t x else 0) ∂μ) ≤ 0)
    [IsFiniteMeasure μ] : ∀ᵐ x ∂μ, F 1 x ≤ 0 := by
  let Z := fun t x => if 0 < F t x then W t x else 0
  have hZ : Integrable (Function.uncurry Z) (unitTime.prod μ) :=
    hw.indicator (measurableSet_lt measurable_const hf)
  have he : (fun x => ∫ t, Z t x ∂unitTime) =ᵐ[μ] (fun x => max (F 1 x) 0) := by
    filter_upwards [hpath] with x hx
    have hh := excess_change (w:=fun s => W s x) hx.1 hx.2
    rw [max_eq_right (h₀ x),sub_zero] at hh
    exact hh
  have hi : Integrable (fun x => max (F 1 x) 0) μ := hZ.integral_prod_right.congr he
  have hn : 0 ≤ (fun x => max (F 1 x) 0) := fun _ => le_max_right _ _
  have hz : (∫ x, max (F 1 x) 0 ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hn)
    rw [← integral_congr_ae he,← integral_integral_swap hZ]
    exact integral_nonpos_of_ae hs
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp hz] with x hx
  exact (le_max_left (F 1 x) 0).trans_eq hx

#print axioms excess_disappears

end NonLocalLib.Application.E8Fifth
