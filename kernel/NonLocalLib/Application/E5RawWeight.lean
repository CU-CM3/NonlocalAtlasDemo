module

public import NonLocalLib.Application.E5VelocityFlux
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · A scalar distribution lemma for merely integrable traces

A locally integrable real function with zero distributional derivative
is constant. We first identify the integral against continuous tests by
comparing with a fixed positive weight. The primitive is then affine
by the compact reflection argument. Pointwise continuity inside the
time interval is not used.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Raw
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

open E6Continue E6Continue.Distribution
variable {b d c : ℝ} {K F g : ℝ → ℝ}

theorem weight (hb : 0 < b) :
    ∃ w : ℝ → ℝ, Continuous w ∧ (∀ t, t ∉ Ioo 0 b → w t = 0) ∧
      0 < ∫ t in (0:ℝ)..b, w t := by
  let w := fun t => max 0 (t*(b-t))
  have hw : Continuous w := by unfold w; fun_prop
  refine ⟨w,hw,?_,?_⟩
  · intro t ht
    have h : t*(b-t) ≤ 0 := by
      rcases not_and_or.mp ht with h|h
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    exact max_eq_left h
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hb (continuous_const (y := (0:ℝ))).continuousOn hw.continuousOn
    (fun _ _ => le_max_left _ _)
    ⟨b/2,⟨(half_pos hb).le,(half_lt_self hb).le⟩,
      lt_max_of_lt_right (mul_pos (half_pos hb) (sub_pos.mpr (half_lt_self hb)))⟩
  rwa [intervalIntegral.integral_const,smul_zero] at h

theorem test_constant (hb : 0 < b) (hi : IntervalIntegrable K volume 0 b)
    (h : ∀ η, TimeTest 0 b η → (∫ t in (0:ℝ)..b, K t * deriv η t) = 0) :
    ∃ c : ℝ, ∀ η, TimeTest 0 b η → (∫ t in (0:ℝ)..b, (K t-c) * η t) = 0 := by
  obtain ⟨w,hw,hz,hp⟩ := weight hb
  let M := ∫ t in (0:ℝ)..b, w t
  let L := ∫ t in (0:ℝ)..b, K t * w t
  have hM : M ≠ 0 := hp.ne'
  refine ⟨L/M,?_⟩
  intro η hη
  let R := ∫ t in (0:ℝ)..b, η t
  let D := fun t => η t - (R/M) * w t
  have hz' (t : ℝ) (ht : t ∉ Ioo 0 b) : D t = 0 := by
    simp only [D,hη.2 t ht,hz t ht,mul_zero,sub_self]
  have he : (∫ t in (0:ℝ)..b, D t) = 0 := by
    unfold D
    have h₁ : Continuous (fun t => R/M * w t) := continuous_const.mul hw
    rw [intervalIntegral.integral_sub (hη.1.continuous.intervalIntegrable _ _)
      (h₁.intervalIntegrable _ _),intervalIntegral.integral_const_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ R hM).symm
  have hD : Continuous D := hη.1.continuous.sub (continuous_const.mul hw)
  obtain ⟨q,hq,hd⟩ := primitive_test hD hz' he
  have hq' := h q hq
  have he' : IntervalIntegrable (fun t => K t * η t) volume 0 b :=
    hi.mul_continuousOn hη.1.continuous.continuousOn
  have h' : IntervalIntegrable (fun t => K t * w t) volume 0 b :=
    hi.mul_continuousOn hw.continuousOn
  rw [hd] at hq'
  simp only [D,mul_sub,mul_left_comm _ (R/M)] at hq'
  rw [intervalIntegral.integral_sub he' (h'.const_mul _),
    intervalIntegral.integral_const_mul] at hq'
  simp only [sub_mul]
  have h₂ : Continuous (fun t => L/M * η t) := continuous_const.mul hη.1.continuous
  rw [intervalIntegral.integral_sub he'
    (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  rw [sub_eq_zero.mp hq']
  change R/M * L - L/M * R = 0
  ring

#print axioms test_constant

end NonLocalLib.Application.E5Raw
