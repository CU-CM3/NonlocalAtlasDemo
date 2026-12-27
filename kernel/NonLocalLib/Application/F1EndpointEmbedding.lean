module

public import NonLocalLib.Application.F1EndpointLp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The critical embedding on the unit cube, with the printed parameter range

The proof uses midpoint scaling of a subtractively truncated kernel and a
quantile argument. It does not assume any fractional embedding with a fixed exponent.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
open Module WithLp Region

def measure (d : ℕ) := (volume : Measure (Space d)).restrict (cube d)

def difference (s p : ℝ) (f : Space d → ℝ) (z : Space d × Space d) :=
  |f z.1-f z.2|^p / ‖z.1-z.2‖^((d:ℝ)+s*p)

theorem difference_eq (s p : ℝ) (f : Space d → ℝ) : kernel s p f = difference s p f := by
  funext z
  rw [kernel,raw,weight,finrank_euclideanSpace_fin,difference,div_eq_inv_mul]

-- claim: F1-t1@1
/-- Equation (8) of Bourgain, Brezis and Mironescu, Journal d'Analyse Mathématique
87 (2002), printed p. 78. The constant is fixed before the orders and the function.
Sobolev membership is written as Lp membership and integrability of the Gagliardo
density for the product of Lebesgue measures on the unit cube. The Lq assertion
is included so that the norm cannot vanish through the nonintegrable convention. -/
theorem cube_embedding (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (s p q : ℝ) (f : Space d → ℝ), 1 ≤ p → 1/2 ≤ s → s < 1 → s*p < 1 →
      1/q = 1/p-s/(d:ℝ) →
      MemLp f (ENNReal.ofReal p) (measure d) →
      Integrable (difference s p f) ((measure d).prod (measure d)) →
      MemLp f (ENNReal.ofReal q) (measure d) ∧
      C * (((d:ℝ)-s*p)^(p-1)/(1-s)) *
        lpNorm (fun x => f x-∫ y, f y ∂measure d) (ENNReal.ofReal q) (measure d) ^ p ≤
        ∫ x, ∫ y, |f x-f y|^p / ‖x-y‖^((d:ℝ)+s*p) ∂measure d ∂measure d := by
  have hd' : (0:ℝ) < finrank ℝ (Space d) := by
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast (show 0 < d from hd)
  refine ⟨(unit d).denom⁻¹,inv_pos.mpr ((unit d).denom_pos hd'),?_⟩
  intro s p q f hp hs hs' hsp hq hf hi
  have g : Orders d s p := ⟨hd,hs,hs',hp,hsp⟩
  have eq : q = critical d s p := inv_injective
    (by simpa only [one_div] using hq.trans (by rw [g.quotient,one_div]))
  subst q
  have g' : Orders (finrank ℝ (Space d)) s p := by rw [finrank_euclideanSpace_fin];exact g
  have k : Integrable (kernel s p f) (unit d).pairs := by rw [difference_eq];exact hi
  have z := norm_form (D := unit d) g' hf k
  rw [finrank_euclideanSpace_fin,energy,difference_eq] at z
  change _ ∧ _ ≤ ∫ x, ∫ y, difference s p f (x,y) ∂measure d ∂measure d
  let _ : IsProbabilityMeasure (measure d) := inferInstanceAs (IsProbabilityMeasure (unit d).μ)
  rw [← integral_prod _ hi]
  exact z

#print axioms cube_embedding

end NonLocalLib.Application.F1.Endpoint
