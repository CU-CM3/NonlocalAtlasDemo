module

public import NonLocalLib.Application.F1EndpointCenter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The critical moment estimate with a dimension-dependent constant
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

def center (D : Region E) (f : E → ℝ) := ∫ x, f x ∂D.μ

def moment (D : Region E) (q : ℝ) (f : E → ℝ) :=
  ∫ x, deviation q (D.center f) f x ∂D.μ

theorem mean (g : Orders (finrank ℝ E) s p) (e : D.FiniteEnergy s p f) (hf : Integrable f D.μ) :
    Integrable (deviation (critical (finrank ℝ E) s p) (D.center f) f) D.μ ∧
    D.moment (critical (finrank ℝ E) s p) f ^ ratio (finrank ℝ E) s p ≤ 8*D.budget s p f := by
  obtain ⟨a,h⟩ := has_median D.μ e.measurable
  obtain ⟨ia,l⟩ := sides g e h
  obtain ⟨hi,b⟩ := recenter hf e.measurable g.qone ia
  have hn (a : ℝ) : 0 ≤ ∫ x, deviation (critical (finrank ℝ E) s p) a f x ∂D.μ :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨hi,(Real.rpow_le_rpow (hn _) b g.gap.le).trans ?_⟩
  rw [Real.mul_rpow (by positivity) (hn a)]
  exact (mul_le_mul (double_power g) l (Real.rpow_nonneg (hn _) _) (by norm_num)).trans_eq
    (by ring)

theorem charge_control (g : Orders d s p) :
    ((d:ℝ)-s*p)^(p-1) * charge (ratio d s p) p ≤ geometric*d := by
  have ht := g.gap
  have k := zero_lt_one.trans_le geom_one
  rw [charge,← Real.mul_rpow g.sub.le (div_nonneg k.le ht.le),
    show ((d:ℝ)-s*p)*(geometric/ratio d s p) = geometric*d by
      have h := g.sub
      have j := g.dim_pos
      unfold ratio
      field_simp]
  have h := one_le_mul_of_one_le_of_one_le geom_one g.dim'
  exact (Real.rpow_le_rpow_of_exponent_le h (show p-1 ≤ 1 by linarith [g.less])).trans_eq
    (Real.rpow_one _)
end Region

end NonLocalLib.Application.F1.Endpoint
