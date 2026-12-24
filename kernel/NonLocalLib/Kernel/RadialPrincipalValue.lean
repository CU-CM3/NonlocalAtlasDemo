module

public import NonLocalLib.Kernel.RadialIntegral
public import NonLocalLib.Kernel.FractionalPV
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrability and punctured-ball limits for the weighted rows

A finite second moment controls the centered increment. On the complement
of any ball around zero it also controls the signed first moment. Removing
the ball symmetrically therefore gives a principal value interpretation of
the plus row even when its two terms are not separately integrable.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform Filter Topology Metric Function
open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.RadialDerivative

open Isotropic
open Fractional (exclude)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℝ → ℝ} {e : E}

theorem row_integrable_ae (hk : Profile E k) (he : ‖e‖ = 1) (u : Data E) :
    ∀ᵐ x, Integrable (fun z => edge k e (physical u) z x) volume := by
  let f := edge k e (physical u)
  have h (n : ℕ) : ∀ᵐ x, x ∈ closedBall (0 : E) n → Integrable (fun z => f z x) volume := by
    let S := closedBall (0 : E) n
    have hS : IsCompact S := isCompact_closedBall _ _
    let v : Data E :=
      indicatorConstLp 2 hS.measurableSet (hS.measure_lt_top (μ := volume)).ne (1 : ℂ)
    have hi := L2Multiplier.tested_integrable (row_integrable hk he u)
      (edge_measurable hk e (Lp.stronglyMeasurable (physical u)).measurable)
      (row_repr k e u (fun z => step_ae z u)) v
    filter_upwards [hi.prod_left_ae, (show ⇑v =ᵐ[volume] S.indicator (fun _ => (1 : ℂ)) from
      indicatorConstLp_coeFn)] with x hx hv
    intro hm
    have hvx : v x = 1 := hv.trans (Set.indicator_of_mem hm _)
    simpa only [f, uncurry_apply_pair, hvx, one_mul] using hx
  filter_upwards [ae_all_iff.mpr h] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact hx n (by rw [mem_closedBall, dist_zero_right]; exact hn.le)

theorem excluded_odd_integrable (hk : Profile E k) (he : ‖e‖ = 1)
    {r : ℝ} (hr : 0 < r) : Integrable (exclude r (oddWeight k e)) volume := by
  have hm := hk.measurable
  have hq : Measurable (oddWeight k e) := by unfold oddWeight; fun_prop
  apply (hk.finite.div_const r).mono'
    (hq.aestronglyMeasurable.indicator (measurableSet_lt measurable_const measurable_norm))
  filter_upwards with z
  have hp := hk.nonneg _ (norm_nonneg z)
  change ‖exclude r (oddWeight k e) z‖ ≤ _
  unfold exclude
  split
  next hz =>
    rw [oddWeight, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp,
      le_div_iff₀ hr, mul_assoc, sq]
    apply mul_le_mul_of_nonneg_left _ hp
    exact mul_le_mul (by simpa only [he, one_mul] using abs_real_inner_le_norm e z)
      hz.le hr.le (norm_nonneg _)
  next =>
    rw [norm_zero]
    positivity

def plus (k : ℝ → ℝ) (e : E) (f : E → ℂ) (x z : E) :=
  oddWeight k e z * (f (x + z) + f x)

/-- Oddness under reflection suffices for zero net weight. -/
private theorem odd_zero {q : E → ℂ} (h : ∀ z, q (-z) = -q z) :
    ∫ z, q z = 0 := by
  have hs := integral_neg_eq_self q volume
  simp_rw [h, integral_neg] at hs
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [two_mul, mul_zero]
  exact neg_eq_iff_add_eq_zero.mp hs

theorem excluded_plus (hk : Profile E k) (he : ‖e‖ = 1)
    {r : ℝ} (hr : 0 < r) {f : E → ℂ} {x : E}
    (hx : Integrable (fun z => edge k e f z x) volume) :
    Integrable (exclude r (plus k e f x)) volume ∧
      (∫ z, exclude r (plus k e f x) z) = ∫ z, exclude r (fun y => edge k e f y x) z := by
  let q := exclude r (oddWeight k e)
  have hi : Integrable q volume := excluded_odd_integrable hk he hr
  have hz : ∫ z, q z = 0 := by
    apply odd_zero
    intro z
    simp only [q, exclude, norm_neg, oddWeight, inner_neg_right]
    split <;> simp
  have hc : Integrable (exclude r (fun z => edge k e f z x)) volume :=
    hx.indicator (measurableSet_lt measurable_const measurable_norm)
  have hsplit : exclude r (plus k e f x) =
      fun z => exclude r (fun y => edge k e f y x) z + q z * (2 * f x) := by
    funext z
    unfold q exclude plus edge Increment.diff
    split <;> ring
  rw [hsplit]
  refine ⟨hc.add (hi.mul_const _), ?_⟩
  rw [integral_add hc (hi.mul_const (2 * f x)), integral_mul_const, hz, zero_mul, add_zero]

/-- Under the additional integrable first coefficient, the unpunctured
plus row exists absolutely and agrees with the chart action. -/
theorem ordinary_plus (hk : Profile E k) (he : ‖e‖ = 1) (hodd : Integrable (oddWeight k e))
    (u : Data E) :
    ∀ᵐ x, Integrable (plus k e (physical u) x) volume ∧
      (∫ z, plus k e (physical u) x z) = (𝓕⁻ (component k e u) : Data E) x := by
  have hz : ∫ z, oddWeight k e z = 0 := odd_zero (by intro z; simp [oddWeight])
  filter_upwards [row_integrable_ae hk he u, integral_component_ae hk he u] with x hi hx
  have hs : plus k e (physical u) x =
      fun z => edge k e (physical u) z x + oddWeight k e z * (2 * physical u x) := by
    funext z
    unfold plus edge Increment.diff
    ring
  rw [hs, hx, derivative]
  refine ⟨hi.add (hodd.mul_const _), ?_⟩
  rw [integral_add hi (hodd.mul_const (2 * physical u x)), integral_mul_const, hz,
    zero_mul, add_zero]

/-- At a fixed horizon the principal value of the plus row exists at
almost every spatial point and equals the L² Fourier realization. -/
theorem principal_value (hk : Profile E k) (he : ‖e‖ = 1) (u : Data E) :
    ∀ᵐ x, Tendsto (fun r => ∫ z, exclude r (plus k e (physical u) x) z)
      (𝓝[>] 0) (𝓝 ((𝓕⁻ (component k e u) : Data E) x)) := by
  filter_upwards [row_integrable_ae hk he u, integral_component_ae hk he u] with x hi hx
  rw [hx, derivative]
  refine (Fractional.exclude_limit hi (by simp [edge, Increment.diff])).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (excluded_plus hk he hr hi).2.symm

end NonLocalLib.Kernel.RadialDerivative
