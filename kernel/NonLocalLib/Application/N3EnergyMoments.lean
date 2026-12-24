module

public import NonLocalLib.Application.N3EnergyAverage
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Continuity of the two physical source terms

Tao, Tian and Du (2017), (25) and (31). Near each fixed
interior center x, the reflected terms stay a positive
distance away from the singularity. Polynomial moments of
the truncated kernel therefore give local continuity.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {q : ℝ → ℝ≥0} {r x a δ : ℝ} {f : ℝ → ℝ}

theorem reflected_averages (p : Radial q δ) (mono : AntitoneOn q (Ioi 0))
    (hr : 0 < r) (hx : r ≤ x) (c : ContinuousOn f (body δ)) :
    (∫ y, reflected δ q f x y) =
    ((averaged q r (body δ) (fun y => y^2) (-x) * f x +
       averaged q r (body δ) (fun y => y^2*f y) (-x)) -
     (averaged q r (body δ) (fun _ => 1) (-x) * f x +
       averaged q r (body δ) f (-x)) * x^2)/2 := by
  have i : IntegrableOn (fun y => y^2) (body δ) := (continuous_pow 2).integrableOn_Icc
  have j : IntegrableOn (fun y => y^2*f y) (body δ) :=
    ((continuous_pow 2).continuousOn.mul c).integrableOn_compact isCompact_Icc
  have l : IntegrableOn (fun _ => (1:ℝ)) (body δ) := integrableOn_const measure_Icc_lt_top.ne
  have t := weighted_integrable p mono hr i (-x)
  have u := weighted_integrable p mono hr j (-x)
  have v := weighted_integrable p mono hr l (-x)
  have w := weighted_integrable p mono hr (c.integrableOn_compact isCompact_Icc) (-x)
  unfold averaged reflected body
  unfold body at t u v
  erw [integral_indicator measurableSet_Ioc,← integral_Icc_eq_integral_Ioc,
    ← integral_mul_const,← integral_mul_const,← integral_add (t.mul_const _) u,
    ← integral_add (v.mul_const _) w,← integral_mul_const,
    ← integral_sub ((t.mul_const _).add u) (((v.mul_const _).add w).mul_const _),
    ← integral_div]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  have h : r ≤ |y - -x| := by
    rw [sub_neg_eq_add,abs_of_nonneg (by linarith [hy.1])]
    linarith [hy.1]
  dsimp only [cutoff,Pi.add_apply]
  rw [ite_eq_left h,sub_neg_eq_add,abs_of_nonneg (by linarith [hy.1]),add_comm y x]
  ring

theorem flux_averages (p : Radial q δ) (mono : AntitoneOn q (Ioi 0))
    (hr : 0 < r) (hx : r ≤ x) (a : ℝ) :
    flux δ q a x =
      2*a * (averaged q r (Icc (-δ) 0) (fun y => y) x -
        averaged q r (Icc (-δ) 0) (fun _ => 1) x * x) := by
  have i : IntegrableOn (fun y => y) (Icc (-δ) 0) := continuous_id.integrableOn_Icc
  have j : IntegrableOn (fun _ => (1:ℝ)) (Icc (-δ) 0) := integrableOn_const measure_Icc_lt_top.ne
  have m := weighted_integrable p mono hr i x
  have n := weighted_integrable p mono hr j x
  unfold flux averaged
  rw [← integral_mul_const,← integral_sub m (n.mul_const _)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  have h : r ≤ |y-x| := by
    rw [abs_of_nonpos (by linarith [hy.2])]
    linarith [hy.2]
  dsimp only [cutoff]
  rw [ite_eq_left h]
  ring

#print axioms reflected_averages
#print axioms flux_averages

end NonLocalLib.Application.N3.Mixed
