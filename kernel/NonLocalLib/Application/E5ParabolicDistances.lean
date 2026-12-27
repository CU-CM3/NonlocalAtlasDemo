module

public import NonLocalLib.Application.E5ParabolicRadius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inner lower and exterior upper bounds for the jump density
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open E6MildTests E6Conservation E12Energy E5Tests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x y z : E}
    {a b e j s t h k d c p m w l A B C D L M K H α β δ κ θ ε q r R : ℝ}
    {u v f g φ ψ : E → ℝ}
local notation "dim" => finrank ℝ E
local notation "α₁" => exponent E 1

def spread (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := (2:ℝ)^(exponent E 1)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem spread_pos (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : 0 < spread E :=
  Real.rpow_pos_of_pos (by norm_num) _

def floorK (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (R : ℝ) :=
  (spread E * R^finrank ℝ E * R)⁻¹

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem floor_pos (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (hr : 0 < R) :
    0 < floorK E R := by unfold floorK; have := spread_pos E; positivity

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem inner_lower (hr : 0 < R) (hx : x ∈ ball z R) (hy : y ∈ ball z R) (hne : x ≠ y) :
    floorK E R ≤ radial α₁ (x-y) := by
  have h₁ : ‖x-y‖ ≤ 2*R := by
    rw [← dist_eq_norm]
    linarith [mem_ball.mp hx,mem_ball.mp hy,dist_triangle_right x y z]
  have h₂ : 0 ≤ α₁ := by unfold exponent; positivity
  apply le_trans _ (Real.rpow_le_rpow_of_nonpos (norm_sub_pos_iff.mpr hne)
      h₁ (neg_nonpos.mpr h₂))
  rw [Real.rpow_neg (by positivity),Real.mul_rpow (by positivity) hr.le,floorK,spread,
    exponent,Real.rpow_add hr,Real.rpow_natCast,Real.rpow_one,mul_assoc]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem far_upper {v : E} (hr : 0 < R) (hx : x ∉ ball z R)
    (hd : dist x z ≤ 2*‖v‖) : radial α₁ v ≤ spread E * exterior z R x := by
  have hl : R ≤ dist x z := not_lt.mp hx
  have h₂ : 0 ≤ α₁ := by unfold exponent; positivity
  have ht := Real.rpow_le_rpow_of_nonpos (hr.trans_le hl) hd (neg_nonpos.mpr h₂)
  rw [Real.mul_rpow (by norm_num) (norm_nonneg _),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    dist_eq_norm] at ht
  rw [exterior,ite_eq_right hx,radial,radial,spread]
  exact (inv_mul_le_iff₀ (by positivity)).mp ht

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem far_point (hr : 0 < R) (hx : x ∉ ball z R) (hy : y ∈ ball z (R/2)) :
    radial α₁ (y-x) ≤ spread E * exterior z R x := by
  refine far_upper hr hx ?_
  rw [← dist_eq_norm]
  linarith [mem_ball.mp hy,show R ≤ dist x z from not_lt.mp hx,dist_triangle x y z,dist_comm y x]

end NonLocalLib.Application.E5Parabolic
