module

public import NonLocalLib.Application.E8BoundaryLevel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A scale independent integral bound when s exceeds one half
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8.Boundary
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ContDiff
open C10 (Space)
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t δ ε K L : ℝ} {k m : ℕ}
local notation "X" => Space n

variable {u f g : Space n → ℝ} {x y v c h : Space n} {Ω S : Set (Space n)}

variable {q : ℝ} {i j : ℕ}

def series (s : ℝ) := 1/(1-decay s)

theorem series_pos (hs : 1/2 < s) : 0 < series s :=
  div_pos one_pos (sub_pos.mpr (decay_lt hs))

def gridConst (s : ℝ) (v : X) := (1+series s) * (1 + series s * directionConst s v)

theorem gridConst_pos (hs : 1/2 < s) (v : X) : 0 < gridConst s v := by
  have h := series_pos hs
  have h' := direction_nn s v
  unfold gridConst
  positivity

theorem grid_integral [NeZero n] (hs : 1/2 < s) (hf : Whole s f) (v : X) (k : ℕ) :
    Integrable (gridEnergy v f (decay s) k) ∧
    (∫ x, gridEnergy v f (decay s) k x) ≤
      (1 + series s * directionConst s v) * energy s f := by
  have hi : ∀ j ∈ Finset.range k, Integrable (level v f (decay s) j) :=
    fun j _ => (level_int hf.field _ _ j).1
  have hj := integrable_finsetSum _ hi
  refine ⟨(sq_int hf.field).add hj,?_⟩
  have h : (∑ j ∈ Finset.range k, ∫ x, level v f (decay s) j x) ≤
      series s * (directionConst s v * energy s f) := by
    refine (Finset.sum_le_sum (s:=Finset.range k)
      (fun j _ => level_estimate (by linarith : 0 < s) hf v j)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (geom_bound (decay_pos s) (decay_lt hs) k)
      (mul_nonneg (direction_nn s v) (energy_nn s f))
  unfold gridEnergy
  rw [integral_add (sq_int hf.field) hj,integral_finsetSum _ hi,add_mul,one_mul,mul_assoc]
  exact add_le_add (le_add_of_nonneg_right (sq_nn _ _)) h

theorem uniform_estimate [NeZero n] (hs : 1/2 < s) (hf : Whole s f) (v : X) (k : ℕ) :
    mass (decay s) k * (∫ x, gridEnergy v f (decay s) k x) ≤ gridConst s v * energy s f := by
  rw [gridConst,mul_assoc]
  apply mul_le_mul _ (grid_integral hs hf v k).2
  · exact integral_nonneg (gridEnergy_nn (decay_pos s) _ _ _)
  · exact add_nonneg zero_le_one (series_pos hs).le
  · exact add_le_add_right (geom_bound (decay_pos s) (decay_lt hs) k) _

end NonLocalLib.Application.E8.Boundary
