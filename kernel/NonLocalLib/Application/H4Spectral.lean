module

public import NonLocalLib.Application.H4
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H4 · Weakly singular integral equation for the clock mixture

Meerschaert, Nane and Vellaisamy, Ann. Probab. 37 (2009),
PDF pp. 18–19, DOI 10.1214/08-AOP426. This model refers to
the published journal text at the indexed URL. Its file bytes
could not be matched against the archived digest.
-/

public section
namespace NonLocalLib.Application.H4Spectral
open NonLocalLib.Application.H4 MeasureTheory Filter Topology NonLocalLib.Kernel.InverseClock

variable {W : Type*} [MeasurableSpace W]

-- claim: H4-t3-6@1
/-- Volterra form of a fixed-time spectral model for (3.19)–(3.20).
Let μ be the finite measure on earlier times with density
(t−s)^(β−1)/Γ(β). Assume the scalar clock identities, a spectral
representation of the killed semigroup, and absolute summability
of the coefficients of f and Lf at a fixed spatial point.
The integral equation follows by exchanging the spectral series
with both measures. Spatial regularity and uniqueness are separate. -/
theorem volterra (Q : Measure W) [IsProbabilityMeasure Q]
    {U : W → ℝ → ℝ} (hp : ∀ w, Path (U w))
    (hu : ∀ s ≥ 0, Measurable (fun w => U w s))
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    {g : ℝ → ℝ} {a b : ℕ → ℝ} (ha : Summable (fun n => |a n|))
    (hb : Summable (fun n => |a n * b n|))
    (hl : ∀ n, 0 ≤ b n) (hg : ∀ s ≥ 0, g s = ∑' n, a n * Real.exp (-b n * s))
    (v : ℕ → ℝ → ℝ) (t : ℝ)
    (hm : ∀ n, AEStronglyMeasurable (v n) μ)
    (hv : ∀ n, ∀ᵐ s ∂μ, |v n s| ≤ 1)
    (he : ∀ n, (∫ w, Real.exp (-b n * inverse (U w) t) ∂Q) =
      1 - b n * (∫ s, v n s ∂μ)) :
    (∫ w, g (inverse (U w) t) ∂Q) =
      (∑' n, a n) + ∫ s, ∑' n, -(a n * b n) * v n s ∂μ := by
  let F := fun n s => -(a n * b n) * v n s
  have bound (n : ℕ) : ∀ᵐ s ∂μ, ‖F n s‖ ≤ |a n*b n| := by
    filter_upwards [hv n] with s hs
    unfold F
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) hs
  have hF (n : ℕ) : Integrable (F n) μ := (integrable_const _).mono'
    (aestronglyMeasurable_const.mul (hm n)) (bound n)
  have hs : Summable (fun n => ∫ s, ‖F n s‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      ?_ (hb.mul_right (μ.real Set.univ))
    intro n
    have h := integral_mono_ae (hF n).norm (integrable_const _) (bound n)
    rwa [integral_const, smul_eq_mul, mul_comm] at h
  have ha' : Summable a := .of_norm (by simpa only [Real.norm_eq_abs] using ha)
  have hs' : Summable (fun n => ∫ s, F n s ∂μ) :=
    .of_norm_bounded hs (fun n => norm_integral_le_integral_norm _)
  rw [spectral_mixture Q hp hu ha hl hg t]
  change _ = _ + ∫ s, ∑' n, F n s ∂μ
  rw [← integral_tsum_of_summable_integral_norm hF hs, ← ha'.tsum_add hs']
  apply tsum_congr
  intro n
  unfold F
  rw [he, integral_const_mul]
  ring

#print axioms volterra

end NonLocalLib.Application.H4Spectral
