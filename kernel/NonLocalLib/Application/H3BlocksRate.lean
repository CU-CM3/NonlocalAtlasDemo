module

public import NonLocalLib.Application.H3Separated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The actual number of jumps in each time interval

Use the difference of floors at the endpoints, including an initial endpoint of zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Clock

open MeasureTheory Set Filter Topology
open scoped ENNReal
open ProbabilityTheory Real
open NonLocalLib.Kernel IndependentLimits NonLocalLib.Application.H3Fifth
open Spatial Renewal


def amount (s t r : ℝ) := ⌊r*t⌋₊-⌊r*s⌋₊

theorem floor_rate {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun r : ℝ => (⌊r*t⌋₊:ℝ)/r) atTop (𝓝 t) := by
  rcases ht.eq_or_lt with rfl|ht
  · simp
  have h := (tendsto_nat_floor_div_atTop.comp (tendsto_id.atTop_mul_const ht)).mul_const t
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  change (⌊r*t⌋₊:ℝ)/(r*t)*t = _
  field_simp

theorem amount_rate {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Tendsto (fun r : ℝ => (amount s t r:ℝ)/r) atTop (𝓝 (t-s)) := by
  apply ((floor_rate (hs.trans hst.le)).sub (floor_rate hs)).congr
  intro r
  rw [amount,Nat.cast_sub (count_mono r hs hst.le),sub_div]

theorem amount_limit {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Tendsto (amount s t) atTop atTop := by
  have h := (amount_rate hs hst).pos_mul_atTop (sub_pos.mpr hst) tendsto_id
  have ht : Tendsto (fun r => (amount s t r:ℝ)) atTop atTop := by
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact div_mul_cancel₀ _ hr.ne'
  exact tendsto_atTop_mono (fun _ => le_rfl) ((tendsto_nat_floor_atTop.comp ht).congr
    (fun _ => Nat.floor_natCast _))

theorem amount_ratio {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Tendsto (fun r : ℝ => (amount s t r:ℝ)/(⌊r⌋₊:ℝ)) atTop (𝓝 (t-s)) := by
  have h := (amount_rate hs hst).div tendsto_nat_floor_div_atTop one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact div_div_div_cancel_right₀ hr.ne' _ _

#print axioms amount_ratio
#print axioms amount_limit

end NonLocalLib.Application.H3.Clock
