module

public import NonLocalLib.Application.F1EndpointMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A lower bound in the orientation of equation (8)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {X Y : E}
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
open Module
namespace Region
variable {D : Region E}

def denom (D : Region E) := 8*geometric*(geometric*(finrank ℝ E:ℝ))*D.constant

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem denom_pos (D : Region E) (hd : 0 < (finrank ℝ E:ℝ)) : 0 < D.denom := by
  have h := zero_lt_one.trans_le geom_one
  have h₁ := D.constant_pos
  unfold denom
  positivity

theorem estimate (g : Orders (finrank ℝ E) s p) (e : D.FiniteEnergy s p f)
    (hf : Integrable f D.μ) :
    D.denom⁻¹ * (((finrank ℝ E:ℝ)-s*p)^(p-1)/(1-s)) *
      D.moment (critical (finrank ℝ E) s p) f ^ ratio (finrank ℝ E) s p ≤ D.energy s p f := by
  have hs := g.drop
  have hg := zero_lt_one.trans_le geom_one
  have he := D.energy_nn s p f
  have hk := D.constant_pos
  have hd := D.denom_pos g.dim_pos
  have hm := g.sub
  have h₁ := mul_le_mul_of_nonneg_left (mean g e hf).2
    (show 0 ≤ ((finrank ℝ E:ℝ)-s*p)^(p-1) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (charge_control g)
    (show 0 ≤ 8*geometric*(D.constant*(1-s)*D.energy s p f) by positivity)
  rw [mul_assoc,inv_mul_le_iff₀ hd,div_mul_eq_mul_div,div_le_iff₀ hs]
  unfold budget at h₁
  unfold denom
  linarith

#print axioms estimate

end Region

end NonLocalLib.Application.F1.Endpoint
