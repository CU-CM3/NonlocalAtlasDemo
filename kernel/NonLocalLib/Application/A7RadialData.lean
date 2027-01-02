module

public import NonLocalLib.Application.A7FifthAngular
public import NonLocalLib.Kernel.RadialMoment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import NonLocalLib.Application.A7QuadraticExpansion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Admissible compact kernels, including the Fourier hypothesis
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Fifth

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Kernel.Convolution
open Real Module
open scoped FourierTransform ComplexConjugate

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {J : X → ℝ} {a A t : ℝ}

open RadialMoment

structure TestLaw (J : X → ℝ) : Prop where
  base : Law J
  continuous : Continuous J
  radial : Radial J
  compact : HasCompactSupport J
  quadratic : ∃ A, 0 < A ∧ angularExpansion J 2 A

theorem integral_positive {f : X → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x) {x : X} (hx : 0 < f x) :
    0 < ∫ z, f z :=
  (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hn)
    (hf.integrable_of_hasCompactSupport hc)).mpr
    (hf.isOpen_support.measure_pos volume ⟨x,hx.ne'⟩)

theorem compact_law (h : Law J) (hr : Radial J) (hJ : Continuous J)
    (hc : HasCompactSupport J) {x : X} (hx : x ≠ 0) (hp : 0 < J x) : TestLaw J := by
  let e := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  refine ⟨h,hJ,hr,hc,_,?_,quadratic_expansion h hr he hJ hc⟩
  apply integral_positive (by fun_prop) hc.mul_right
    (fun z => mul_nonneg (h.nonneg _) (by positivity)) (x:=x)
  unfold e
  rw [Pi.mul_apply,real_inner_smul_right,real_inner_self_eq_norm_sq]
  positivity

theorem normalize {f : X → ℝ} (hr : Radial f) (hf : Continuous f) (hc : HasCompactSupport f)
    (hn : ∀ x, 0 ≤ f x) {x : X} (hx : x ≠ 0) (hp : 0 < f x) :
    ∃ c : ℝ, 0 < c ∧ TestLaw (fun z => c * f z) := by
  let c := (∫ z, f z)⁻¹
  have hv := integral_positive hf hc hn hp
  have h : 0 < c := inv_pos.mpr hv
  refine ⟨c,h,compact_law ?_ ?_ (continuous_const.mul hf)
    (HasCompactSupport.mul_left hc) hx (mul_pos h hp)⟩
  · refine ⟨fun z => ?_,fun z => mul_nonneg h.le (hn z),?_⟩
    · rw [hr (-z) z (norm_neg _)]
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hv.ne'
  intro y z he
  exact congrArg (c * ·) (hr y z he)

end NonLocalLib.Application.A7.Fifth
