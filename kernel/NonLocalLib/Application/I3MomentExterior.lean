module

public import NonLocalLib.Application.I3MomentSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniqueness for a bounded continuous density and its exterior inverse-power potential
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I3.Moment
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace FourierTransform
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t : ℝ} {k : ℕ}
local notation "X" => Space n

variable {u g : Space n → ℝ} {w f : Space n → ℂ}
variable {x y v c : Space n} {Ω : Set (Space n)}

theorem no_density (hu : Gap u Ω) (hx : x ∈ Ω) (hd : (n:ℝ) < d)
    (h : Vanish u Ω d 0 0) : density u d x =ᵐ[volume] 0 := by
  apply signed_unique (coordinates x) (density_int hu hx hd)
  intro v
  obtain ⟨B,_,hb⟩ := direction_bound hu hx v
  have hm : Measurable (fun y => ⟪inverted x y,v⟫) := by unfold inverted;fun_prop
  apply exponential_zero (density_int hu hx hd) hm (B:=B)
  · intro y hy
    exact hb y (fun hz => hy (by simp [density,hz]))
  intro k
  simp_rw [fun y => inverted_term hu hx v y d k]
  exact higher hu v k hd h x hx

/-- A bounded continuous field vanishing on a nonempty open set is
determined by its inverse-power potential there. The exponent is
strictly larger than the dimension, so only the far field is used. -/
theorem exterior (hu : Gap u Ω) (hne : Ω.Nonempty) (hd : (n:ℝ) < d)
    (h : Vanish u Ω d 0 0) : u = 0 := by
  obtain ⟨x,hx⟩ := hne
  apply Measure.eq_of_ae_eq (μ:=volume) _ hu.cont continuous_const
  filter_upwards [no_density hu hx hd h] with y hy
  by_cases he : y = x
  · exact hu.zero _ (he.symm ▸ hx)
  have hp := rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) (-d)
  exact (mul_eq_zero.mp hy).resolve_right hp.ne'

#print axioms exterior

end NonLocalLib.Application.I3.Moment
