module

public import NonLocalLib.Application.G8ContinuePoincare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordinary Sobolev approximation and ball oscillation estimates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {z : E} {r : ℝ}

variable {Ω S : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}

/-- The ordinary H¹ graph closure, before imposing a weight on the gradient.
All approximations are taken in the unweighted norm. -/
structure H1 (μ : Measure E) (Ω : Set E) (u : E → ℝ) (G : E → E →L[ℝ] ℝ) : Prop where
  value : MemLp u 2 (μ.restrict Ω)
  grad : MemLp G 2 (μ.restrict Ω)
  approx : ∃ f : ℕ → E → ℝ, (∀ n, ContDiff ℝ 1 (f n)) ∧
    (∀ n, MemLp (f n) 2 (μ.restrict Ω)) ∧
    (∀ n, MemLp (fderiv ℝ (f n)) 2 (μ.restrict Ω)) ∧
    Tendsto (fun n => ∫ x in Ω, (u x - f n x)^2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x in Ω, ‖G x - fderiv ℝ (f n) x‖^2 ∂μ) atTop (𝓝 0)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem restrict_square {X : Type*} [NormedAddCommGroup X] {f : E → X}
    (hf : MemLp f 2 (μ.restrict Ω)) (h : S ⊆ Ω) :
    MemLp f 2 (μ.restrict S) := hf.mono_measure (Measure.restrict_mono h le_rfl)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem grad_control {f : E → ℝ} (h : S ⊆ Ω) (hg : MemLp G 2 (μ.restrict Ω))
    (hd : MemLp (fderiv ℝ f) 2 (μ.restrict Ω)) :
    (∫ x in S, ‖fderiv ℝ f x‖^2 ∂μ) ≤
      2 * (∫ x in S, ‖G x‖^2 ∂μ) + 2 * (∫ x in Ω, ‖G x - fderiv ℝ f x‖^2 ∂μ) := by
  have hi : IntegrableOn (fun x => ‖G x - fderiv ℝ f x‖^2) Ω μ :=
    (hg.sub hd).norm.integrable_sq
  apply LE.le.trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _) h.eventuallySubset)
    (by norm_num : (0:ℝ) ≤ 2)))
  let Z := fderiv ℝ f
  have hi' := hi.mono_set h
  have hg' := (restrict_square hg h).norm.integrable_sq
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    (hg'.const_mul _) (hi'.const_mul _)]
  apply integral_mono (restrict_square hd h).norm.integrable_sq
    ((hg'.const_mul _).add (hi'.const_mul _))
  intro x
  change ‖Z x‖^2 ≤ 2*‖G x‖^2 + 2*‖G x - Z x‖^2
  have he : ‖Z x‖ ≤ ‖G x‖ + ‖G x - Z x‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (G x) (G x - Z x)
  linarith [pow_le_pow_left₀ (norm_nonneg _) he 2,sq_nonneg (‖G x‖ - ‖G x - Z x‖)]

omit [BorelSpace E] in
theorem residual {c : ℝ} (hu : MemLp u 2 (μ.restrict (ball z r))) (hr : 0 < r) :
    (∫ x in ball z r, (u x - mean μ z r u)^2 ∂μ) ≤
      4 * (∫ x in ball z r, (u x - c)^2 ∂μ) := by
  let := finite μ z r
  have hn (v : ℝ) : MemLp (fun x => u x - v) 2 (μ.restrict (ball z r)) :=
    hu.sub (memLp_const v)
  have ha := square_mean (hn c) hr
  rw [shift (hu.integrable (by norm_num)) hr] at ha
  calc
    _ ≤ ∫ x in ball z r, 2 * (u x - c)^2 + 2 * (mean μ z r u - c)^2 ∂μ := by
      apply integral_mono (hn _).integrable_sq
        (((hn _).integrable_sq.const_mul _).add (integrable_const _))
      intro x
      change (u x - mean μ z r u)^2 ≤ 2*(u x-c)^2 + 2*(mean μ z r u-c)^2
      linarith [sq_nonneg (u x + mean μ z r u - 2*c)]
    _ ≤ _ := by
      rw [integral_add ((hn c).integrable_sq.const_mul 2) (integrable_const _),
        integral_const_mul,setIntegral_const,smul_eq_mul]
      linarith

theorem oscillation (h : H1 μ Ω u G) (hb : ball z r ⊆ Ω) (hr : 0 < r) :
    (∫ x in ball z r, (u x - mean μ z r u)^2 ∂μ) ≤
      64 * 2 ^ finrank ℝ E * r^2 * (∫ x in ball z r, ‖G x‖^2 ∂μ) := by
  obtain ⟨f,hc,hf,hd,ht,hw⟩ := h.approx
  let := finite μ z r
  have hu := restrict_square h.value hb
  let D := (2 : ℝ) ^ finrank ℝ E * r^2
  let V := ∫ x in ball z r, ‖G x‖^2 ∂μ
  have ht' := (ht.const_mul 8).add (((hw.const_add V).const_mul (64 * D)))
  rw [mul_zero, add_zero,zero_add] at ht'
  rw [show 64 * (2:ℝ) ^ finrank ℝ E * r ^ 2 = 64 * D by unfold D; ring]
  apply ge_of_tendsto ht'
  refine Eventually.of_forall fun n => ?_
  let v := f n
  let c := mean μ z r v
  have he : IntegrableOn (fun x => (u x - v x)^2) Ω μ := (h.value.sub (hf n)).integrable_sq
  have hv : MemLp (fun x => v x - c) 2 (μ.restrict (ball z r)) :=
    (restrict_square (hf n) hb).sub (memLp_const c)
  have err := setIntegral_mono_set he (Eventually.of_forall fun _ => sq_nonneg _)
    hb.eventuallySubset
  have hv' := smooth (μ := μ) (z := z) (hc n) hr
  have hD : 0 ≤ D := by unfold D; positivity
  have grad := mul_le_mul_of_nonneg_left (grad_control hb h.grad (hd n)) hD
  apply (residual (c := c) hu hr).trans
  calc
    _ ≤ 4 * ∫ x in ball z r, 2 * (u x - v x)^2 + 2 * (v x - c)^2 ∂μ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply integral_mono (hu.sub (memLp_const c)).integrable_sq
        (((he.mono_set hb).const_mul _).add (hv.integrable_sq.const_mul _))
      intro x
      change (u x - c)^2 ≤ 2*(u x - v x)^2 + 2*(v x - c)^2
      linarith [sq_nonneg (u x + c - 2*v x)]
    _ ≤ _ := by
      rw [integral_add ((he.mono_set hb).const_mul 2) (hv.integrable_sq.const_mul 2),
        integral_const_mul,integral_const_mul]
      unfold cost at hv'
      dsimp [D,V,v,c] at *
      linarith

end NonLocalLib.Application.G8.Balls
