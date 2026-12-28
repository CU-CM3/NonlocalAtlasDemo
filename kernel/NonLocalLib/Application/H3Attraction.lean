module

public import NonLocalLib.Application.H3ClockPower
public import NonLocalLib.Application.H3BlocksRate
public import NonLocalLib.Kernel.TransformPowers
public import NonLocalLib.Kernel.DeterministicLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Strict attraction and the normalizing sequence

Use the one-time convergence (2.3) and iid waiting times. No regular variation or forward-process limit is part of the input.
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

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {J : ℕ → Ω → ℝ} {b : ℕ → ℝ} {U : W → ℝ → ℝ} {β s t : ℝ}

def waited (J : ℕ → Ω → ℝ) (b : ℕ → ℝ) (n : ℕ) (ω : Ω) :=
  b n * totals J ω n

/-- The one-time hypothesis (2.3), with an arbitrary convention at zero. -/
structure Attracted (P : Measure Ω) (Q : Measure W) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (J : ℕ → Ω → ℝ) (b : ℕ → ℝ) (U : W → ℝ → ℝ) : Prop where
  measure : ∀ j, Measurable (J j)
  nonneg : ∀ j, ∀ᵐ ω ∂P, 0 ≤ J j ω
  indep : iIndepFun J P
  dist : ∀ j, IdentDistrib (J j) (J 0) P P
  norm : ∀ n > 0, 0 < b n
  law : TendstoInDistribution (waited J b) atTop (fun w => U w 1) (fun _ => P) Q

namespace Attracted
variable (p : Attracted P Q J b U)
include p

theorem nonnegative (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ waited J b n ω := by
  by_cases e : n = 0
  · simp [e,waited,totals]
  filter_upwards [ae_all_iff.mpr p.nonneg] with ω hω
  exact mul_nonneg (p.norm _ (Nat.pos_of_ne_zero e)).le
    (Finset.sum_nonneg fun j _ => hω j)

theorem test_sum {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 ≤ a) :
    trans P (waited J b k) (a/b k) = trans P (addends J k) a := by
  have hb := p.norm k hk
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr p.nonneg,p.nonnegative k] with ω hω he
  have hx : 0 ≤ addends J k ω := Finset.sum_nonneg fun j _ => hω j
  rw [PositiveTransform.eval (div_nonneg ha hb.le) he,PositiveTransform.eval ha hx]
  change exp (-(a/b k)*(b k*addends J k ω)) = _
  rw [neg_mul,← mul_assoc,div_mul_cancel₀ _ hb.ne',neg_mul]

theorem transfer (hs : 0 ≤ s) (hst : s < t) (c : Law Q U β)
    (h : Separated Unit Q U) :
    Tendsto (fun r : ℝ => b ⌊r⌋₊/b (amount s t r)) atTop (𝓝 ((t-s)^(1/β))) := by
  have ht := amount_limit hs hst
  have hm := c.eval 1 zero_le_one
  apply scale (follow p.law ht) (fun r => measurable_const.mul (totals_measurable p.measure _))
      (fun r => p.nonnegative _) hm c.positive (Real.rpow_pos_of_pos (sub_pos.mpr hst) _)
  rw [c.laplace h (sub_pos.mpr hst)]
  have h₁ := weak (follow p.law (tendsto_nat_floor_atTop (α := ℝ))) 1
  have hr := h₁.rpow (amount_ratio hs hst) (Or.inl (pos (P := Q) hm 1).ne')
  apply hr.congr'
  filter_upwards [(tendsto_nat_floor_atTop (α := ℝ)).eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_gt_atTop 0)] with r hn hk
  have hb := p.norm _ hn
  have e := p.test_sum hn hb.le
  rw [div_self hb.ne'] at e
  change (trans P (waited J b ⌊r⌋₊) 1)^((amount s t r:ℝ)/(⌊r⌋₊:ℝ)) = _
  rw [e,p.test_sum hk hb.le,length_ratio p.measure p.indep p.dist p.nonneg hb.le hn (amount s t r)]

#print axioms transfer

end Attracted

end NonLocalLib.Application.H3.Clock
