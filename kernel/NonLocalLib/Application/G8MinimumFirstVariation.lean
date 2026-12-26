module

public import NonLocalLib.Application.G8MinimumTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First variation on the actual weighted Sobolev graph
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}


local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
local notation "𝓕" => Lp E 2 m



theorem test_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (v w : F) (h : ∀ t : ℝ, ‖v‖^2 / 2 ≤ ‖v + t • w‖^2 / 2) :
    inner ℝ v w = 0 := by
  by_cases hw : w = 0
  · simp [hw]
  have hp := norm_pos_iff.mpr hw
  have hs := h (-inner ℝ v w / ‖w‖^2)
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hs
  field_simp at hs
  nlinarith [sq_nonneg (inner ℝ v w)]

namespace Scale
variable (W : Scale μ Ω)
variable [Nontrivial E] [μ.IsAddHaarMeasure] {ι : Type*} {p : ι → E}

theorem first_variation (Z : ∀ i, W.Site (p i)) (b : ι → ℝ)
    (x : W.graph) (hx : ∀ i, W.evaluate (Z i) x = b i) :
    (∀ y : W.graph, (∀ i, W.evaluate (Z i) y = b i) → W.cost x ≤ W.cost y) ↔
    (∀ y : W.graph, (∀ i, W.evaluate (Z i) y = 0) → inner ℝ x.val.2 y.val.2 = 0) := by
  constructor
  · intro h y hy
    apply test_inner
    intro t
    exact h (x + t • y) (fun i => by rw [map_add,map_smul,hx i,hy i,smul_zero,add_zero])
  intro h y hy
  have he : inner ℝ x.val.2 (y.val.2 - x.val.2) = 0 :=
    h (y-x) (fun i => by rw [map_sub,hy i,hx i,sub_self])
  have eq := norm_add_sq_real x.val.2 (y.val.2 - x.val.2)
  rw [he,add_sub_cancel] at eq
  unfold cost
  nlinarith [sq_nonneg ‖y.val.2 - x.val.2‖]

end Scale

end NonLocalLib.Application.G8.Balls.Variational
