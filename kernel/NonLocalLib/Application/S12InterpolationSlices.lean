module

public import NonLocalLib.Application.S12InterpolationContinuum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · From one-sided bonds to the centered integral

Removing the open Euclidean ball of radius ε around zero
makes the raw kernel integrable by comparison with one
component of the nonlocal gradient. Reflection then
converts the integral exactly to its centered form, even
if the original kernel lacks a finite first moment.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

variable {δ ε : ℝ}

def directRow (i j : ι) (u : ScalarMap ι) (x s : ι → ℝ) :=
  (s i*s j / lengthSq s)*inc s u x

def sliced (ε : ℝ) (f : ScalarMap ι) := ((horizon ι ε)ᶜ).indicator f

omit [DecidableEq ι] in
theorem sliced_apply (ε : ℝ) (f : ScalarMap ι) (s : ι → ℝ) :
    sliced ε f s = if ε ≤ Real.sqrt (lengthSq s) then f s else 0 := by
  by_cases e : ε ≤ Real.sqrt (lengthSq s)
  · simp [sliced,horizon,not_lt.mpr e,e]
  simp [sliced,horizon,lt_of_not_ge e,e]

omit [DecidableEq ι] in
theorem sliced_bound (he : 0 < ε) (u : ScalarMap ι) (i j : ι) (x s : ι → ℝ) :
    ‖sliced ε (directRow i j u x) s‖ ≤ ε⁻¹ * ‖gradRow i u x s‖ := by
  rw [sliced_apply]
  split
  next h =>
    have hp := lt_of_lt_of_le he h
    have k : |s j| * ε ≤ lengthSq s :=
      (mul_le_mul ((coordinate_bound s j).trans (length_sqrt s)) h he.le
        (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (length_nonneg _))
    have a : |s j / lengthSq s| ≤ ε⁻¹ := by
      rw [abs_div,abs_of_nonneg (length_nonneg s),← one_div,
        div_le_div_iff₀ (Real.sqrt_pos.mp hp) he,one_mul]
      exact k
    rw [Real.norm_eq_abs,Real.norm_eq_abs,directRow,gradRow,
      show s i*s j/lengthSq s*inc s u x =
        s j/lengthSq s*(s i*inc s u x) by ring,abs_mul]
    exact mul_le_mul_of_nonneg_right a (abs_nonneg _)
  rw [norm_zero]
  positivity

omit [DecidableEq ι] in
theorem sliced_integrable (he : 0 < ε) (hu : Measurable u) (i j : ι) (x : ι → ℝ)
    (b : Integrable (gradRow i u x) ν) :
    Integrable (sliced ε (directRow i j u x)) ν := by
  apply (b.norm.const_mul ε⁻¹).mono' _ (ae_of_all _ (sliced_bound he u i j x))
  apply Measurable.aestronglyMeasurable
  apply Measurable.indicator _ (horizon_measurable ι ε).compl
  change (ι → ℝ) → ℝ at u
  unfold directRow lengthSq inc
  fun_prop

omit [DecidableEq ι] in
theorem direct_average (i j : ι) (u : ScalarMap ι) (x s : ι → ℝ) :
    directRow i j u x (-s) = 2 * pairRow i j u x s - directRow i j u x s := by
  simp only [directRow,pairRow,inc,Pi.neg_apply,length_neg,← sub_eq_add_neg]
  ring

theorem average_law (q : SymmetricBonds ν δ) {f g : ScalarMap ι}
    (hf : Integrable f ν) (hg : Integrable g ν)
    (e : ∀ s, f (-s) = 2*g s - f s) : (∫ s, f s ∂ν) = ∫ s, g s ∂ν := by
  have a := q.flip f
  simp_rw [e] at a
  rw [integral_sub (hg.const_mul 2) hf,integral_const_mul] at a
  linarith

theorem sliced_average (q : SymmetricBonds ν δ) (he : 0 < ε) (hu : Measurable u)
    (i j : ι) (x : ι → ℝ)
    (g : Integrable (gradRow i u x) ν) (b : Integrable (pairRow i j u x) ν) :
    (∫ s, sliced ε (directRow i j u x) s ∂ν) =
      ∫ s, sliced ε (pairRow i j u x) s ∂ν := by
  apply average_law (g := sliced ε (pairRow i j u x)) q (sliced_integrable he hu i j x g)
    (b.indicator (horizon_measurable ι ε).compl)
  intro s
  simp only [sliced_apply,length_neg]
  split
  · exact direct_average i j u x s
  ring

#print axioms sliced_average

end NonLocalLib.Application.S12.Interpolation
