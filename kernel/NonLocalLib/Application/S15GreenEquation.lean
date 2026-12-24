module

public import NonLocalLib.Application.S15GreenSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# S15 · The Green equation on continuous data

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), pp. 618–620.
https://doi.org/10.1093/imanum/dry011

The periodic operator has the mass-minus-convolution normalization of
Section 4.1. The Green distributions act on all continuous functions,
including constants. Uniqueness of solutions is on the mean-zero space.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15.Periodic
open MeasureTheory Set Filter Topology

open UnitAddTorus
open scoped ENNReal

local instance cellHaarSeries : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

namespace Kernel

variable (k : Kernel d)

def raw : Field d →L[ℝ] Field d := k.mass • k.step

def laplace : Field d →L[ℝ] Field d :=
  k.mass • (ContinuousLinearMap.id ℝ _ - k.step)

lemma raw_apply (f : Field d) (x : Cell d) :
    k.raw f x = ∫ t, k.density t * f (x-t) ∂law d := by
  change k.mass * k.step f x = _
  rw [step_apply, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  unfold normalized
  have hk := k.positive.ne'
  field_simp

lemma raw_adjoint (f : Field d) (x : Cell d) :
    k.raw f x = ∫ t, k.density t * f (x+t) ∂law d := by
  rw [raw_apply, ← integral_neg_eq_self (fun t => k.density t * f (x-t)) (law d)]
  simp only [k.even, sub_neg_eq_add]

lemma laplace_apply (f : Field d) (x : Cell d) :
    k.laplace f x = k.mass * f x - ∫ t, k.density t * f (x-t) ∂law d := by
  rw [← raw_apply]
  exact mul_sub _ _ _

lemma laplace_formula (f : Field d) : k.laplace f = k.mass • (f - k.step f) := rfl

lemma laplace_solve (f : Field d) : k.laplace (k.solve f) = center f := by
  have h : k.solve f - k.step (k.solve f) = k.term 0 f :=
    sub_eq_iff_eq_add.mpr (k.solver_recursion f)
  rw [laplace_formula, h, term_apply, iterate_zero, smul_smul,
    mul_inv_cancel₀ k.positive.ne', one_smul]

lemma solve_laplace (f : Field d) : k.solve (k.laplace f) = center f := by
  rw [laplace_formula, map_smul, map_sub, solve_step, ← laplace_formula, laplace_solve]

lemma solves {f : Field d} (hf : average f = 0) : k.laplace (k.solve f) = f := by
  rw [laplace_solve, center_apply, hf, map_zero, sub_zero]

lemma unique {f u : Field d} (hu : average u = 0) (he : k.laplace u = f) :
    u = k.solve f := by
  rw [← he, solve_laplace, center_apply, hu, map_zero, sub_zero]

abbrev Dual (d : ℕ) := Field d →L[ℝ] ℝ

def coefficient (y : Cell d) (n : ℕ) : Dual d :=
  (ContinuousMap.evalCLM ℝ y).comp (k.term n)

def green (y : Cell d) : Dual d :=
  (ContinuousMap.evalCLM ℝ y).comp k.solve

lemma pairing (y : Cell d) (f : Field d) : k.green y f = k.solve f y := rfl

lemma green_sum (y : Cell d) : HasSum (k.coefficient y) (k.green y) :=
  k.sum_terms.mapL (ContinuousLinearMap.compL ℝ (Field d) (Field d) ℝ
    (ContinuousMap.evalCLM ℝ y))

lemma initial (y : Cell d) (f : Field d) :
    k.coefficient y 0 f = (f y - average f) / k.mass := by
  change k.mass⁻¹ * (f y - average f) = _
  rw [div_eq_mul_inv, mul_comm]

lemma recurrence (y : Cell d) (n : ℕ) (f : Field d) :
    k.coefficient y (n+1) f = k.coefficient y n (k.raw f) / k.mass := by
  change k.term (n+1) f y = k.term n (k.mass • k.step f) y / k.mass
  rw [map_smul, term_step, smul_apply, smul_eq_mul]
  exact (mul_div_cancel_left₀ _ k.positive.ne').symm

lemma green_zero_mean (y : Cell d) (c : ℝ) : k.green y (constant c) = 0 := by
  have h : k.solve (constant c) = 0 := by
    have h₀ := k.evaluate (constant c)
    simp only [term_apply, center_apply, average_constant, sub_self,
      map_zero, smul_zero] at h₀
    simpa only [tsum_zero] using h₀.tsum_eq.symm
  rw [pairing, h]
  rfl

lemma green_identity (y : Cell d) (f : Field d) :
    k.green y (k.laplace f) = f y - average f := by
  rw [pairing, solve_laplace]
  rfl

lemma green_unique {y : Cell d} {G : Dual d}
    (hz : ∀ c, G (constant c) = 0) (he : ∀ f, G (k.laplace f) = f y - average f) :
    G = k.green y := by
  ext f
  have h := he (k.solve f)
  rw [laplace_solve, center_apply, map_sub, hz, sub_zero, average_solve, sub_zero] at h
  exact h

#print axioms green_sum
#print axioms green_unique
#print axioms solve_laplace

end Kernel
end NonLocalLib.Application.S15.Periodic
