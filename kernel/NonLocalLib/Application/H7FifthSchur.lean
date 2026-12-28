module

public import NonLocalLib.Application.H7FifthLag

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Absolute integrability of the two-sided energy form
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
open NonLocalLib.Application.H9Continue
open NonLocalLib.Kernel.SectorIntegral
open Direction Power UnitGrid
open NonLocalLib.Application.H7Continue (b)
variable {X H Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
  {B s c F : ℝ} {m : X →ₗ[ℝ] X}
variable {Z : Coordinates H E} {P : Response a i V}
open Slide
variable [CompleteSpace H] {L : Direction i m}
  {Rgt : Direction i (LinearMap.id-m)} {e k : H}
  {m' : X →ₗ[ℝ] X} {M : Direction i m'}
variable {N : ℕ} {h : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p q a₀ b₀ r₀ : ℝ}


namespace Energy

def pairLag (p : ℝ) (w : ℝ × ℝ) := lag p w.1 w.2 + lag p w.2 w.1

theorem pair_nn (p : ℝ) (w : ℝ × ℝ) : 0 ≤ pairLag p w :=
  add_nonneg (lag_nonneg _ _ _) (lag_nonneg _ _ _)

theorem pair_sym (p : ℝ) (w : ℝ × ℝ) : pairLag p w.swap = pairLag p w := add_comm _ _

theorem pair_meas (p : ℝ) : Measurable (pairLag p) := by
  have hh : Measurable (Function.uncurry (lag p)) := by
    change Measurable (fun z : ℝ × ℝ => if z.2 < z.1 then (z.1-z.2)^(p-1) else 0)
    apply Measurable.ite (measurableSet_lt measurable_snd measurable_fst) _ measurable_const
    fun_prop
  exact hh.add (hh.comp measurable_swap)

theorem pair_int (hp : 0 < p) (hr : r ∈ Ioc (0:ℝ) 1) :
    Integrable (fun y => pairLag p (r,y)) Slide.segment :=
  (lag_left_int hp hr).add (lag_right_int hp hr)

theorem pair_bound (hp : 0 < p) (hr : r ∈ Ioc (0:ℝ) 1) :
    (∫ y, pairLag p (r,y) ∂Slide.segment) ≤ 2/p := by
  rw [show (fun y => pairLag p (r,y)) = (fun y => lag p r y + lag p y r) from rfl,
    integral_add (lag_left_int hp hr) (lag_right_int hp hr),lag_left hp hr,
    lag_right hp hr,← add_div]
  apply div_le_div_of_nonneg_right _ hp.le
  linarith [Real.rpow_le_one hr.1.le hr.2 hp.le,
    Real.rpow_le_one (sub_nonneg.mpr hr.2) (sub_le_self 1 hr.1.le) hp.le]

abbrev squareMeasure := Slide.segment.prod Slide.segment

theorem pair_square (hp : 0 < p) (u : Pivot) :
    Integrable (fun z : ℝ × ℝ => pairLag p z * u z.1 ^ 2) squareMeasure := by
  have hm : Measurable (fun z : ℝ × ℝ => pairLag p z * u z.1 ^ 2) := ((pair_meas p).mul ((((Lp.stronglyMeasurable u).measurable).comp measurable_fst).pow_const
    (2:ℕ)))
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (pair_int hp hr).mul_const (u r ^ 2)
  refine Integrable.mono' ((squared u).const_mul (2/p))
    hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  change ‖∫ y, ‖pairLag p (r,y) * u r ^ 2‖ ∂Slide.segment‖ ≤ 2/p * u r ^ 2
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Real.norm_of_nonneg (mul_nonneg (pair_nn p _) (sq_nonneg _)),integral_mul_const]
  exact mul_le_mul_of_nonneg_right (pair_bound hp hr) (sq_nonneg _)

#print axioms pair_square

end Energy

end NonLocalLib.Application.H7.Fifth
