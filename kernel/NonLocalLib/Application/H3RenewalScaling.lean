module

public import NonLocalLib.Application.H3CountAttraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Regular variation of the inverse scale

Take logs of the two block transforms at the common frequency b(floor(q(r))). Strict positivity of the limiting wait makes the denominator nonzero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Clock

open MeasureTheory Set Filter Topology
open scoped ENNReal
open ProbabilityTheory Real
open NonLocalLib.Kernel IndependentLimits NonLocalLib.Application.H3Fifth
open Spatial Renewal
open PositiveTransform
open NonLocalLib.Kernel.InverseClock NonLocalLib.Application.H3

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {J : ℕ → Ω → ℝ} {b : ℕ → ℝ} {U : W → ℝ → ℝ} {β s t : ℝ}

variable {q : ℝ → ℝ} {I : Type*} [Fintype I]

theorem regular (p : Attracted P Q J b U) (c : Law Q U β) (h : Separated Unit Q U)
    (hk : Tendsto (fun r => normal b (q r)*r) atTop (𝓝 1)) (y : ℝ) (hy : 0 < y) :
    Tendsto (fun r => q (r*y)/q r) atTop (𝓝 (y^β)) := by
  have hq := scale_infinite hk
  have hr : Tendsto (fun r : ℝ => r*y) atTop atTop := tendsto_id.atTop_mul_const hy
  have hv := tendsto_nat_floor_atTop.comp hq
  let k := fun r => ⌊q r⌋₊
  have hl : Tendsto (fun r => b (k r) / b (k (r*y))) atTop (𝓝 y) := by
    have hx := ((hk.mul_const y).div (hk.comp hr) one_ne_zero)
    rw [one_mul,div_one] at hx
    apply hx.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr'
    exact (show b (k r)*r*y/(b (k (r*y))*(r*y)) = _ from by
      rw [mul_assoc,div_mul_eq_div_div,div_right_comm, mul_div_cancel_right₀ _ (mul_pos hr' hy).ne'])
  have ht := weak (rescale (follow p.law (hv.comp hr)) hl) 1
  have e : (y^β)^(1/β) = y := by
    rw [← Real.rpow_mul hy.le, mul_one_div, div_self c.order.1.ne',Real.rpow_one]
  have he := c.laplace h (Real.rpow_pos_of_pos hy β)
  rw [e] at he
  rw [dilate (c.positive.mono fun _ hn => hn.le) hy.le,he] at ht
  have hp := pos (P := Q) (c.eval _ zero_le_one) 1
  have hn : log (trans Q (fun w => U w 1) 1) ≠ 0 := by
    apply (Real.log_neg hp _).ne
    have hz := strict (c.eval _ zero_le_one) c.positive le_rfl one_pos
    have e0 (x : ℝ) : test 0 x = 1 := by
      change exp (-(max 0 0)*(max x 0)) = 1
      simp
    simpa [PositiveTransform.trans,e0] using hz
  have hh := (weak (follow p.law hv) 1).log hp.ne'
  have hz := (ht.log (Real.rpow_pos_of_pos hp _).ne').div hh hn
  rw [Real.log_rpow hp,mul_div_cancel_right₀ _ hn] at hz
  have hu : Tendsto (fun r => (k (r*y):ℝ)/(k r:ℝ)) atTop (𝓝 (y^β)) := by
    apply hz.congr'
    filter_upwards [hv.eventually (eventually_gt_atTop 0),
      (hv.comp hr).eventually (eventually_gt_atTop 0),hh.eventually (eventually_ne_nhds hn)] with r h₁ h₂ h₃
    change 0 < k r at h₁
    change 0 < k (r*y) at h₂
    change log (trans P (waited J b (k r)) 1) ≠ 0 at h₃
    have hb := p.norm _ h₁
    have hf := p.test_sum h₁ hb.le
    rw [div_self hb.ne'] at hf
    change log (trans P (fun ω => (b (k r)/b (k (r*y))) * waited J b (k (r*y)) ω) 1) /
      log (trans P (waited J b (k r)) 1) = _
    have hg : 0 < trans P (waited J b (k r)) 1 :=
      pos (measurable_const.mul (totals_measurable p.measure _)) _
    rw [dilate (p.nonnegative _) (div_nonneg hb.le (p.norm _ h₂).le),p.test_sum h₂ hb.le,
      length_ratio p.measure p.indep p.dist p.nonneg hb.le h₁,← hf,Real.log_rpow hg,
      mul_div_cancel_right₀ _ h₃]
  have hd := tendsto_nat_floor_div_atTop.comp hq
  have hx := (hu.mul hd).div (hd.comp hr) one_ne_zero
  rw [mul_one,div_one] at hx
  apply hx.congr'
  filter_upwards [hv.eventually (eventually_gt_atTop 0),
    (hv.comp hr).eventually (eventually_gt_atTop 0),hq.eventually (eventually_gt_atTop 0),
    (hq.comp hr).eventually (eventually_gt_atTop 0)] with r hn hm hn' hm'
  change 0 < k r at hn
  change 0 < k (r*y) at hm
  change 0 < q (r*y) at hm'
  change (k (r*y):ℝ)/k r*((k r:ℝ)/q r)/((k (r*y):ℝ)/q (r*y)) = _
  field_simp

-- claim: H3-t3-2@1
/-- Theorem 3.2 and the stated scaling on p. 628. From (2.3) and (3.6),
the inverse normalizer has index β, the actual counts are finite and
have the asserted finite-dimensional distributional limit. -/
theorem renewal_scaling (p : Attracted P Q J b U) (c : Law Q U β)
    (h : Separated Unit Q U) (hi : Separated I Q U)
    (hk : Tendsto (fun r => normal b (q r)*r) atTop (𝓝 1)) (z : I → ℝ) (hz : ∀ i, 0 ≤ z i) :
    (∀ y > 0, Tendsto (fun r => q (r*y)/q r) atTop (𝓝 (y^β))) ∧
    (∀ᵐ ω ∂P, ∀ t ≥ 0, IsGreatest {n | totals J ω n ≤ t} (renewals J ω t)) ∧
    TendstoInDistribution (scaledCount q (renewals J) z) atTop
      (clockVector U z) (fun _ => P) Q :=
  ⟨regular p c h hk,finite_wait_limit p c h hi hk z hz⟩

#print axioms renewal_scaling


end NonLocalLib.Application.H3.Clock
