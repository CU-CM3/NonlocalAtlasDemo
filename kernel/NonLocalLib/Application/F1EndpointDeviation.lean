module

public import NonLocalLib.Application.F1EndpointOneSide
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combine both tails without a factor depending on the large exponent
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

def deviation {X : Type*} (q a : ℝ) (f : X → ℝ) (x : X) := |f x-a|^q

theorem both_signs {X : Type*} (a : ℝ) (hq : 0 < q) (f : X → ℝ) :
    deviation q a f = above q a f + above q (-a) (fun x => -f x) := by
  funext x
  simp only [deviation,above,Pi.add_apply,neg_sub_neg]
  rcases le_total (f x) a with l|l
  · rw [abs_sub_comm,max_eq_right (sub_nonpos.mpr l),Real.zero_rpow hq.ne',zero_add,
      max_eq_left (sub_nonneg.mpr l),abs_of_nonneg (sub_nonneg.mpr l)]
  rw [max_eq_left (sub_nonneg.mpr l),abs_of_nonneg (sub_nonneg.mpr l),
    max_eq_right (sub_nonpos.mpr l),Real.zero_rpow hq.ne',add_zero]

theorem sides (g : Orders (finrank ℝ E) s p) (e : D.FiniteEnergy s p f)
    (h : Median D.μ f a) :
    Integrable (deviation (critical (finrank ℝ E) s p) a f) D.μ ∧
    (∫ x, deviation (critical (finrank ℝ E) s p) a f x ∂D.μ)^ratio (finrank ℝ E) s p ≤
      2*D.budget s p f := by
  obtain ⟨lo,l⟩ := positive g e h
  obtain ⟨hi,r⟩ := positive g e.neg (h.neg e.measurable)
  have u : D.budget s p (fun x => -f x) = D.budget s p f := by
    unfold budget energy
    rw [kernel_neg]
  rw [u] at r
  rw [both_signs _ g.qpos]
  refine ⟨lo.add hi,?_⟩
  simp only [Pi.add_apply,integral_add lo hi]
  exact (Real.rpow_add_le_add_rpow (integral_nonneg (above_nn _ _ _))
    (integral_nonneg (above_nn _ _ _)) g.gap.le g.small).trans
      ((add_le_add l r).trans_eq (two_mul _).symm)

end Region

end NonLocalLib.Application.F1.Endpoint
