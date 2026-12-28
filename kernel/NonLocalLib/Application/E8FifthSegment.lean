module

public import NonLocalLib.Application.E8FifthExcess
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E8 · Comparison of two positive-time trajectory segments

Bonforte, Sire and Vázquez, journal version (2015), pp. 4–19.
Parametrize each segment by the unit interval. The equation
P[∂ᵣu] = −duration · u^m follows with the physical time factor.
Different durations lead to comparison with an amplitude change.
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

variable {E : Energy μ H} {P Q : ℝ → X → ℝ}

structure Segment (E : Energy μ H) (m a : ℝ) (V P : ℝ → X → ℝ) : Prop where
  meas : Measurable (Function.uncurry V)
  pos : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, 0 ≤ V t x
  velocity : Integrable (Function.uncurry P) (unitTime.prod μ)
  path : ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => V t x) 0 1 ∧
    ∀ᵐ t ∂unitTime, HasDerivAt (fun r => V r x) (P t x) t
  rhs : ∀ᵐ t ∂unitTime, ∃ z : H, Source E z (P t) ∧
    E.value z =ᵐ[μ] fun x => -a * V t x^m

theorem sign_equiv (hm : 1 < m) (ha : 0 < a) (hd : 0 < d)
    (hd' : d*b = a*d^m) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    -a*x^m - d*(-b*y^m) < 0 ↔ 0 < x-d*y := by
  rw [show -a*x^m - d*(-b*y^m) = a*((d*y)^m-x^m) by
    rw [Real.mul_rpow hd.le hy]
    linarith only [congrArg (fun c => c*y^m) hd']]
  rw [sub_pos,← Real.rpow_lt_rpow_iff (mul_nonneg hd.le hy) hx (zero_lt_one.trans hm),
    mul_sub,sub_neg]
  exact mul_lt_mul_iff_right₀ ha

theorem Segment.compare [IsFiniteMeasure μ]
    (hv : Segment E m a V P) (hw : Segment E m b W Q)
    (hm : 1 < m) (ha : 0 < a) (hd : 0 < d) (hd' : d*b = a*d^m)
    (h₀ : ∀ x, V 0 x ≤ d*W 0 x) :
    ∀ᵐ x ∂μ, V 1 x ≤ d * W 1 x := by
  let F := fun t x => V t x-d*W t x
  let Z := fun t x => P t x-d*Q t x
  have hs : ∀ᵐ t ∂unitTime, (∫ x, (if 0 < F t x then Z t x else 0) ∂μ) ≤ 0 := by
    have ht : ∀ᵐ t ∂unitTime, t ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
    filter_upwards [ht,hv.rhs,hw.rhs] with t ht' ht₁ ht₂
    obtain ⟨z,hz,hz'⟩ := ht₁
    obtain ⟨w,hw₁,hw₂⟩ := ht₂
    apply le_trans (le_of_eq ?_) ((hz.difference hw₁ d).sign)
    apply integral_congr_ae
    filter_upwards [hz',hw₂,E.sub z (d • w),E.smul d w] with x hx hy hx' hy'
    simp only [hx',Pi.sub_apply,hy',hx,hy,sign_equiv hm ha hd hd'
      (hv.pos _ ht' x) (hw.pos _ ht' x),F,Z]
  have hm' : Measurable (Function.uncurry F) :=
    hv.meas.sub (hw.meas.const_mul _)
  have hi : Integrable (Function.uncurry Z) (unitTime.prod μ) :=
    hv.velocity.sub (hw.velocity.const_mul d)
  have hp : ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => F t x) 0 1 ∧
      ∀ᵐ t ∂unitTime, HasDerivAt (fun r => F r x) (Z t x) t := by
    filter_upwards [hv.path,hw.path] with x hx hy
    refine ⟨hx.1.sub (hy.1.const_mul d),?_⟩
    filter_upwards [hx.2,hy.2] with t ht hv'
    exact ht.sub (hv'.const_mul d)
  filter_upwards [excess_disappears hm' hi (fun x => sub_nonpos.mpr (h₀ x)) hp hs] with x hx
  exact sub_nonpos.mp hx

#print axioms Segment.compare

end NonLocalLib.Application.E8Fifth
