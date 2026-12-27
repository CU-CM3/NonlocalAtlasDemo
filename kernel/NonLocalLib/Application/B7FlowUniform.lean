module

public import NonLocalLib.Application.B7FlowSpatial
public import NonLocalLib.Application.B7FlowProblem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Uniform form bounds (5.6b,c) including the skew term
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)
local notation "X" => Lp ℝ 2 (volume : Measure E)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))

open C7Graph C7Comparison C7Forms
variable {d : Data E ℝ} {C D : ℝ}


variable (b : Coefficient E) (h : Comparison d C D)

theorem mult_bound (t : ℝ) (u : Y) : ‖b.mult t u‖ ≤ ‖u‖ :=
  b.norm_le t u

theorem skew_bound (t : ℝ) (u v : d.space) :
    |⟪b.mult t (line h u), projection h (d.state v)⟫| ≤
      (C * ‖u‖) * (D * ‖d.state v‖) :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul
    ((mult_bound b t _).trans (line_bound h _)) (projection_bound h _)
      (norm_nonneg _) (mul_nonneg h.pos₁ (norm_nonneg _)))

theorem spatial_form_bound (t : ℝ) (u v : d.space) :
    ⟪spatial b h t u,v⟫ ≤ (1/2+C*D)*‖u‖*‖v‖ := by
  have hs := (real_inner_le_norm (b.mult t (d.field u)) (d.field v)).trans
    (mul_le_mul ((mult_bound b t _).trans (field_le _)) (field_le _)
      (norm_nonneg _) (norm_nonneg _))
  have ha := ((abs_le.mp (skew_bound b h t u v)).2).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (state_le v) h.pos₂)
      (mul_nonneg h.pos₁ (norm_nonneg u)))
  rw [spatial_pair]
  linarith only [hs,ha]

theorem spatial_bound (t : ℝ) (u : d.space) :
    ‖spatial b h t u‖ ≤ (1/2+C*D)*‖u‖ := by
  have h₀ : 0 ≤ 1/2+C*D := add_nonneg (by norm_num) (mul_nonneg h.pos₁ h.pos₂)
  rcases (norm_nonneg (spatial b h t u)).eq_or_lt with hz|hp
  · exact hz.ge.trans (mul_nonneg h₀ (norm_nonneg _))
  apply le_of_mul_le_mul_right _ hp
  rw [← sq,← real_inner_self_eq_norm_sq]
  exact spatial_form_bound b h t u _

theorem spatial_lower (t : ℝ) (u : d.space) :
    1/8 * ‖u‖^2 - (1/4+2*(C*D)^2) * ‖d.state u‖^2 ≤ ⟪spatial b h t u,u⟫ := by
  rw [spatial_pair]
  nlinarith only [b.positive t (d.field u),(abs_le.mp (skew_bound b h t u u)).1,
    d.norm_eq u,sq_nonneg (‖u‖ - 4*(C*D)*‖d.state u‖)]

def family (b : Coefficient E) (h : Comparison d C D) : Family d.space (1/2+C*D) :=
  ⟨spatial b h, spatial_strong b h,add_nonneg (by norm_num) (mul_nonneg h.pos₁ h.pos₂),
    spatial_bound b h⟩

#print axioms spatial_lower

end NonLocalLib.Application.B7.Flow
