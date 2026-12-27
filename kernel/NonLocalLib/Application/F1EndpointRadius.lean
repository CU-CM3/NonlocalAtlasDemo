module

public import NonLocalLib.Application.F1EndpointOccupancy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The radius matched to an upper level set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}

def radius (d : ℕ) (a : ℝ) := a^((d:ℝ)⁻¹)

theorem rad_mem (h : a ∈ Ioc (0:ℝ) 1) (d : ℕ) : radius d a ∈ Ioc (0:ℝ) 1 :=
  ⟨Real.rpow_pos_of_pos h.1 _,Real.rpow_le_one h.1.le h.2 (by positivity)⟩

theorem rad_pow (ha : 0 < a) (hd : (0:ℝ) < d) : radius d a ^ d = a := by
  rw [radius,← Real.rpow_natCast,← Real.rpow_mul ha.le,inv_mul_cancel₀ hd.ne',Real.rpow_one]

theorem rad_cancel (h : Orders d s p) (ha : 0 < a) :
    a^ratio d s p * (radius d a)^weight d s p = a^2 := by
  rw [radius,← Real.rpow_mul ha.le,← Real.rpow_add ha,
    show ratio d s p + (d:ℝ)⁻¹*weight d s p = 2 by
      have := h.dim_pos
      unfold ratio weight
      field_simp
      ring,Real.rpow_two]

theorem match_volume (h : Orders d s p) (ha : 0 < a) (hb : 1 ≤ b) :
    16*b^weight d s p * (a/4*((a-a/2)*(((radius d a*b)^weight d s p)⁻¹/2*x))) =
      a^ratio d s p * x := by
  have hr := Real.rpow_pos_of_pos ha ((d:ℝ)⁻¹)
  have hp : 0 < radius d a := hr
  have hc : 0 < b := zero_lt_one.trans_le hb
  rw [Real.mul_rpow hp.le hc.le]
  have m := rad_cancel h ha
  have hn := Real.rpow_pos_of_pos hp (weight d s p)
  have hn' := Real.rpow_pos_of_pos hc (weight d s p)
  field_simp
  nlinarith [congrArg (fun y => y*x) m]

end NonLocalLib.Application.F1.Endpoint
