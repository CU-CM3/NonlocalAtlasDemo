module

public import NonLocalLib.Application.E6CylinderWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant comparisons and the sharp essential supremum bound
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Gradient

open E5Harmonic E6Continue.Column

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E} {σ : ℝ}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {u v : Space E → ℝ}
local notation "ν₀" => μ.restrict Ω

open NonLocalLib.Kernel SignTest
variable {hσ : σ ∈ Ioo (0:ℝ) 2} {h B c : ℝ} {U V : chamber μ Ω hσ}
  {f g r s : E → ℝ}

open OrderGap ImplicitFlow E6StepMoment
variable [Nontrivial E] {hb : Bornology.IsBounded Ω} {m : ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [Nontrivial E] in
theorem from_gap (hf : Integrable f ν₀) (hg : Integrable g ν₀)
    (hr : Integrable r ν₀) (hs : Integrable s ν₀)
    (hg' : gap ν₀ f g ≤ gap ν₀ r s) (hord : r ≤ᵐ[ν₀] s) : f ≤ᵐ[ν₀] g :=
  (OrderGap.ordered hf hg).mp
    (le_antisymm (hg'.trans_eq ((OrderGap.ordered hr hs).mpr hord)) (nonnegative _ _ _))

theorem Weak.upper (hu : Weak hb m h g U)
    (ho : IsOpen Ω) (hm : 0 < m) (hh : 0 < h) (hB : 0 ≤ B) (hg : Cap ν₀ g B) :
    response (tr μ hb hσ) m U ≤ᵐ[ν₀] fun _ => B := by
  let _ : IsFiniteMeasure ν₀ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let b := fun _ : E => B
  have hi : Integrable b ν₀ := integrable_const B
  let u := response (tr μ hb hσ) m U
  have he : Balance h U (u-b-(g-b)) := by
    rw [sub_sub_sub_cancel_right]
    exact hu.balance
  have hc : 0 ≤ pressure m B := by
    rw [E6Dissipation.pos_pressure hm hB]
    exact Real.rpow_nonneg hB _
  apply from_gap hu.finite hi hu.data hi _
    (hg.mono fun x hx => (abs_le.mp hx).2)
  apply he.positive hh ho hb hc (hu.finite.sub hi) (hu.data.sub hi)
  filter_upwards with x
  change 0 < tr μ hb hσ U x - pressure m B ↔ 0 < pressure m⁻¹ (tr μ hb hσ U x) - B
  rw [sub_pos,sub_pos,← (pressure_strict hm).lt_iff_lt (a := B),invert hm]

theorem Weak.lower (hu : Weak hb m h g U)
    (ho : IsOpen Ω) (hm : 0 < m) (hh : 0 < h) (hB : 0 ≤ B) (hg : Cap ν₀ g B) :
    (fun _ => -B) ≤ᵐ[ν₀] response (tr μ hb hσ) m U := by
  let _ : IsFiniteMeasure ν₀ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let b := fun _ : E => -B
  have hi : Integrable b ν₀ := integrable_const (-B)
  let u := response (tr μ hb hσ) m U
  have he : Balance h (-U) (b-u-(b-g)) := by
    rw [sub_sub_sub_cancel_left,← neg_sub u g]
    exact hu.balance.neg
  have hc : 0 ≤ -pressure m (-B) := by
    rw [E6Dissipation.neg_pressure hm (neg_nonpos.mpr hB),neg_neg,neg_neg]
    exact Real.rpow_nonneg hB _
  apply from_gap hi hu.finite hi hu.data _
    (hg.mono fun x hx => (abs_le.mp hx).1)
  apply he.positive hh ho hb hc (hi.sub hu.finite) (hi.sub hu.data)
  rw [map_neg]
  filter_upwards [Lp.coeFn_neg (tr μ hb hσ U)] with x hx
  rw [hx,Pi.neg_apply,sub_pos,neg_lt_neg_iff]
  change tr μ hb hσ U x < pressure m (-B) ↔ 0 < -B - pressure m⁻¹ (tr μ hb hσ U x)
  rw [sub_pos,← (pressure_strict hm).lt_iff_lt (b := -B),invert hm]

theorem Weak.bound (hu : Weak hb m h g U)
    (ho : IsOpen Ω) (hm : 0 < m) (hh : 0 < h) (hB : 0 ≤ B) (hg : Cap ν₀ g B) :
    Cap ν₀ (response (tr μ hb hσ) m U) B := by
  filter_upwards [hu.lower ho hm hh hB hg,hu.upper ho hm hh hB hg] with x hx hy
  exact abs_le.mpr ⟨hx,hy⟩

theorem Weak.trace_bound (hu : Weak hb m h g U)
    (ho : IsOpen Ω) (hm : 0 < m) (hh : 0 < h) (hB : 0 ≤ B) (hg : Cap ν₀ g B) :
    Cap ν₀ (tr μ hb hσ U) (B^m) := by
  filter_upwards [hu.bound ho hm hh hB hg] with x hx
  have H := Real.rpow_le_rpow (abs_nonneg _) hx hm.le
  rw [← magnitude hm,response,invert hm] at H
  exact H

end NonLocalLib.Application.E6Cylinder
