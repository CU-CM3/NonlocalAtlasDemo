module

public import NonLocalLib.Application.H7SideReading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average the two translation directions over less than one mesh width
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
    {B R W h β δ s α : ℝ} {m : X →ₗ[ℝ] X}
variable [CompleteSpace H] {t p q : ℝ}
variable {L : Direction i m} {Rgt : Direction i (LinearMap.id-m)} {c F : ℝ}
variable {n : X →ₗ[ℝ] X} {T : Direction i n} {P : Response a i V} {e k : H}
open Slide
open Direction Power
variable {r z : ℝ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a₀ b₀ x y : ℝ}
namespace UnitGrid

abbrev steps (h : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 h)

def spread (u : Pivot) (t x : ℝ) := jump u t x + hop u t x

theorem spread_nn (u : Pivot) (t x : ℝ) : 0 ≤ spread u t x :=
  add_nonneg (jump_nn _ _ _) (jump_nn _ _ _)

theorem spread_meas (u : Pivot) : Measurable (Function.uncurry (spread u)) :=
  (jump_meas u).add (hop_meas u)

theorem spread_int (u : Pivot) (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (spread u t) Slide.segment :=
  ((jump_int u ht).add (hop_int u ht)).mono_measure Measure.restrict_le_self

theorem spread_cost (u : Pivot) (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x, spread u t x ∂Slide.segment) = 2 * ∫ x, jump u t x ∂Slide.segment := by
  rw [two_mul]
  unfold spread
  rw [integral_add ((jump_int u ht).mono_measure Measure.restrict_le_self)
    ((hop_int u ht).mono_measure Measure.restrict_le_self),same u ht.1]

def Small (u : Pivot) (h r : ℝ) : Prop :=
  ∀ t ∈ Ioc (0:ℝ) h, (∫ x, jump u t x ∂Slide.segment) ≤ r^2

theorem spread_prod {u : Pivot} (hh : h ∈ Ioc (0:ℝ) 1) (hs : Small u h r) :
    Integrable (Function.uncurry (spread u)) ((steps h).prod Slide.segment) := by
  apply (integrable_prod_iff (spread_meas u).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact spread_int u ⟨ht.1.le,ht.2.trans hh.2⟩
  apply Integrable.mono' (integrable_const (2*r^2))
    (spread_meas u).stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [Function.uncurry,Real.norm_of_nonneg (spread_nn _ _ _)]
  rw [Real.norm_of_nonneg (integral_nonneg (spread_nn u t)),spread_cost u
    ⟨ht.1.le,ht.2.trans hh.2⟩]
  exact mul_le_mul_of_nonneg_left (hs t ht) (by norm_num)

end UnitGrid

end NonLocalLib.Application.H7.OneSided
