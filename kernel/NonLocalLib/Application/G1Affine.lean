module

public import NonLocalLib.Kernel.LeastSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# G1 · Correctly centered affine prediction

Buades, Coll and Morel (2005), p. 517. The predictor is centered by
its own mean. No equality of the two means is required.
-/

public section
namespace NonLocalLib.Application.G1Affine
open MeasureTheory ProbabilityTheory NonLocalLib.Kernel.LeastSquares
open scoped ProbabilityTheory

-- claim: G1-t5-7@2
/-- Theorem 5.7 with corrected centering. The covariance slope and
the matching intercept minimize squared prediction error among all
affine predictors. Equality in the comparison identifies both
parameters when the predictor variance is positive. -/
theorem optimum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hx : MemLp X 2 P) (hy : MemLp Y 2 P) (hv : 0 < Var[X;P]) :
    let b₀ := cov[X,Y;P] / Var[X;P]
    let a₀ := P[Y] - b₀ * P[X]
    ∀ a b : ℝ,
      (∫ ω, (Y ω - (P[Y] + b₀ * (X ω - P[X])))^2 ∂P) ≤ loss P X Y a b ∧
      (loss P X Y a b = loss P X Y a₀ b₀ ↔ a = a₀ ∧ b = b₀) := by
  intro b₀ a₀ a b
  have eq : (fun ω => P[Y] + b₀ * (X ω - P[X])) = fun ω => a₀ + b₀ * X ω := by
    funext ω
    unfold a₀
    ring
  have h : loss P X Y a b = loss P X Y a₀ b₀ +
      (P[Y] - b * P[X] - a)^2 + Var[X;P] * (b - b₀)^2 := affine hx hy hv a b
  have ha := sq_nonneg (P[Y] - b * P[X] - a)
  have hb := mul_nonneg hv.le (sq_nonneg (b-b₀))
  constructor
  · simp_rw [congrFun eq]
    change loss P X Y a₀ b₀ ≤ _
    linarith only [h,ha,hb]
  constructor
  · intro same
    have eb : b = b₀ := by
      by_contra ne
      have pos := mul_pos hv (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
      linarith only [h,same,ha,pos]
    subst b
    have small : (P[Y] - b₀ * P[X] - a)^2 = 0 := by linarith only [same,h,hb,ha]
    exact ⟨(sub_eq_zero.mp (sq_eq_zero_iff.mp small)).symm,rfl⟩
  · rintro ⟨rfl,rfl⟩
    rfl

#print axioms optimum

end NonLocalLib.Application.G1Affine
