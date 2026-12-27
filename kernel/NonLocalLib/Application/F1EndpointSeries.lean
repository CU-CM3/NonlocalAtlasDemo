module

public import NonLocalLib.Application.F1EndpointJensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two geometric sums with different dependence on the critical exponent
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {u : ℕ → ℝ}
open Finset

def geometric : ℝ := 1 + 2/log 2
def decay (θ : ℝ) (j : ℕ) := mass j ^ (θ/2)

theorem log_pos_two : 0 < log 2 := Real.log_pos (by norm_num)
theorem geom_one : 1 ≤ geometric := by
  have := log_pos_two
  unfold geometric
  exact le_add_of_nonneg_right (by positivity)

theorem decay_pos (θ : ℝ) (j : ℕ) : 0 < decay θ j :=
  Real.rpow_pos_of_pos (mass_pos _) _

theorem decay_le (ht : 0 ≤ θ) (j : ℕ) : decay θ j ≤ 1 :=
  Real.rpow_le_one (mass_pos _).le (mass_le _) (by positivity)

theorem decay_sq (θ : ℝ) (j : ℕ) : decay θ j ^ 2 = mass j ^ θ := by
  rw [decay,sq,← Real.rpow_add (mass_pos _),add_halves]

theorem decay_inv (ht : 0 < θ) (j : ℕ) : decay θ j ^ θ⁻¹ = decay 1 j := by
  rw [decay,decay,← Real.rpow_mul (mass_pos _).le,show θ/2*θ⁻¹=1/2 by field_simp]

theorem decay_pow (θ : ℝ) (j : ℕ) :
    decay θ j = ((2:ℝ)^(-(θ/2)))^j := by
  rw [decay,mass,← Real.rpow_natCast_mul (by norm_num),mul_comm,
    Real.rpow_mul_natCast (by norm_num),one_div,Real.inv_rpow (by norm_num),
    Real.rpow_neg (by norm_num)]

theorem geom_bound (ht : 0 < θ) (hl : θ ≤ 1) :
    1 ≤ geometric/θ*(1-(2:ℝ)^(-(θ/2))) := by
  have h := log_pos_two
  have m := Real.add_one_le_exp (log 2*(θ/2))
  rw [← Real.rpow_def_of_pos (by norm_num)] at m
  let a := (2:ℝ)^(θ/2)
  have ha : 0 < a := by unfold a; positivity
  have l : a-1 ≥ log 2*(θ/2) := by change log 2*(θ/2)+1 ≤ a at m;linarith
  rw [Real.rpow_neg (by norm_num),show 1-a⁻¹ = (a-1)/a by field_simp]
  apply (mul_le_mul_iff_left₀ ha).mp
  rw [mul_assoc,div_mul_cancel₀ _ ha.ne',one_mul]
  have u : 1 ≤ 2/log 2/θ*(a-1) := by
    field_simp
    linarith
  have v := mul_le_mul_of_nonneg_right ((one_le_div ht).mpr hl)
    ((mul_pos h (half_pos ht)).le.trans l)
  unfold geometric
  rw [add_div,add_mul]
  linarith

end NonLocalLib.Application.F1.Endpoint
