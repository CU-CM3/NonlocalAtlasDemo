module

public import NonLocalLib.Application.F4CoverCaps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, estimating the bad portion of each cap

At an exterior point of the patch the test cost is the cost of u.
Its negative is exactly the lower ellipticity bound times the
negative second difference.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.ABP
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity Weak
open NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {α β A B C D E M R r d L a b s σ c ε δ F : ℝ}
  {u f q H : Space n → ℝ} {x y z w p v : Space n} {Ω : Set (Space n)}

theorem Touch.cost_eq (h : Touch u x p) (hu : Hyp a b σ u f) (hd : 0 < δ)
    (hz : δ ≤ ‖z‖) :
    outsideCost a b σ u x p δ z = weight σ z * a * (-delta u x z) := by
  have hn := h.nonpos hu z
  rw [outsideCost,ite_eq_right (not_lt.mpr hz),cost_outer hd hz,integrand,mix,
    max_eq_right hn,max_eq_left (neg_nonneg.mpr hn)]
  ring

theorem Touch.cost_nonneg (h : Touch u x p) (hu : Hyp a b σ u f) (ha : 0 < a)
    (hd : 0 < δ) (z : X) : 0 ≤ outsideCost a b σ u x p δ z := by
  rcases lt_or_ge ‖z‖ δ with hz|hz
  · rw [outsideCost,ite_eq_left hz]
  rw [h.cost_eq hu hd hz]
  exact mul_nonneg (mul_nonneg (weight_nonneg _ _) ha.le) (neg_nonneg.mpr (h.nonpos hu z))

theorem Touch.cost_bad (h : Touch u x p) (hu : Hyp a b σ u f) (ha : 0 < a)
    (hs : 0 < σ) (hr : r ∈ Ioc 0 2)
    (hd : δ ∈ Ioc 0 (r/16)) (hz : z ∈ ringAt n r) (hz' : z ∉ capSet u x p F r) :
    r^(-(n:ℝ)-σ) * a * (F*r^2) < outsideCost a b σ u x p δ z := by
  have hr' := hr.1
  have hfar : r/16 ≤ ‖z‖ := by simpa using hz.2
  have hnear : ‖z‖ < r := by simpa using hz.1
  have hdef : F*r^2 < gapAt u x p z := lt_of_not_ge hz'
  rw [h.cost_eq hu hd.1 (hd.2.trans hfar)]
  have hgap := hdef.trans_le (h.jump_gap (hnear.le.trans hr.2))
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hgap (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (lower_power hs hz) ha.le)
      (neg_nonneg.mpr (h.nonpos hu z)))

theorem Touch.abundant (h : Touch u x p) (hu : Hyp a b σ u f) (ha : 0 < a)
    (hs : 0 < σ) (hL : 0 < L) (hf : 0 ≤ f x) (hr : r ∈ Ioc 0 2)
    (hd : δ ∈ Ioc 0 (r/16)) (hi : Integrable (outsideCost a b σ u x p δ))
    (hb : (∫ z in ringAt n r, outsideCost a b σ u x p δ z) ≤
      (a * L * mass n) * f x * r^(2-σ)) :
    Abundant u x p (L*f x) r := by
  have hr' := hr.1
  intro w hw
  have hc := cap_inside hr' hw
  refine density hr' hi (h.cost_nonneg hu ha hd.1) (D := r^(-(n:ℝ)-σ) * a * (L*f x*r^2))
    (by positivity) ?_ (cap_measurable hu) hc
    (fun _ hz => h.cost_bad hu ha hs hr hd (hc hz.1) hz.2)
  have hh := power_cancel n hr' a L (f x) 1 σ
  simp only [mul_one] at hh
  rwa [hh]

#print axioms Touch.abundant

end NonLocalLib.Application.F4.ABP
