module

public import NonLocalLib.Application.E6ChamberResults
public import NonLocalLib.Application.E6ContinueComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Estimate the time-lag error before taking the smooth-test limit
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue.Entropy
open scoped RealInnerProductSpace
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {h δ t : ℝ}

theorem lag [CompleteSpace Y] (G : Lp Y 2 (volume : Measure ℝ)) (V A Q : Y)
    (hh : 0 < h) (hδ : 0 < δ) (hq : δ*‖Q‖^2 ≤ ⟪A,Q⟫) :
    -⟪∫ s in Ioc (t-h) t, G s,Q⟫ ≤
      (-⟪V,Q⟫ + ‖G t - V - A‖ * (‖A‖/δ))*h + δ⁻¹*error G h t := by
  have hn : ‖Q‖ ≤ ‖A‖/δ := by
    rcases (norm_nonneg Q).eq_or_lt with hz|hp
    · rw [← hz]
      exact div_nonneg (norm_nonneg A) hδ.le
    apply (le_div_iff₀ hδ).mpr
    apply le_of_mul_le_mul_right _ hp
    rw [mul_right_comm,← sq,mul_comm]
    exact hq.trans (real_inner_le_norm _ _)
  apply pay G (G t - A) Q hh hδ
  · rwa [sub_sub_cancel]
  have he := (neg_le_abs ⟪G t-V-A,Q⟫).trans
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
  simp only [inner_sub_left] at he ⊢
  linarith only [he]

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
