module

public import NonLocalLib.Application.C9ScaleSize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite linear combinations of Bessel averages converge in L²
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Scale
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


def depth (i : ℕ) : ℝ := 2*((i:ℝ)+1)
def term (a : ℝ) (U : Field n) (i : ℕ) := coeff a i • J n (depth i) U
def partialOp (a : ℝ) (U : Field n) (k : ℕ) := U - ∑ i ∈ Finset.range k, term a U i
def residual (a : ℝ) (U : Field n) := U - ∑' i, term a U i

theorem depth_pos (i : ℕ) : 0 < depth i := by unfold depth; positivity

theorem term_size (ha : 0 ≤ a) (hl : a ≤ 1) (hr : 1 ≤ r) (hu : InP r U) (i : ℕ) :
    InP r (term a U i) ∧ size r (term a U i) ≤ coeff a i * size r U := by
  have h := bessel_le n (depth_pos i) hr U hu
  refine ⟨scale_mem _ h.1,?_⟩
  rw [term,smul_size,abs_of_nonneg (coeff_nn ha hl i)]
  rw [one_mul] at h
  exact mul_le_mul_of_nonneg_left h.2 (coeff_nn ha hl i)

theorem partial_size (ha : 0 ≤ a) (hl : a ≤ 1) (hr : 1 ≤ r) (hu : InP r U) (k : ℕ) :
    InP r (partialOp a U k) ∧ size r (partialOp a U k) ≤ 2 * size r U := by
  obtain ⟨hm,hh⟩ := fin_size hr (Finset.range k) (fun i => (term_size ha hl hr hu i).1)
  have h : size r (∑ i ∈ Finset.range k, term a U i : Field n) ≤ size r U := calc
    _ ≤ ∑ i ∈ Finset.range k, coeff a i * size r U :=
      hh.trans (Finset.sum_le_sum fun i _ => (term_size ha hl hr hu i).2)
    _ ≤ size r U := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (size_nn _ _) (coeff_sum ha hl _)
  exact ⟨sub_mem hu hm,(sub_size hr hu hm).trans (by linarith)⟩

theorem partial_limit (ha : 0 ≤ a) (hl : a ≤ 1) (U : Field n) :
    Tendsto (partialOp a U) atTop (𝓝 (residual a U)) := by
  have h : Summable (coeff a) := summable_of_sum_range_le (coeff_nn ha hl) (coeff_sum ha hl)
  have ht : Summable (term a U) := by
    apply Summable.of_norm_bounded (h.mul_right ‖U‖)
    intro i
    rw [term,norm_smul,Real.norm_of_nonneg (coeff_nn ha hl i)]
    exact mul_le_mul_of_nonneg_left (bessel_L2 (depth_pos i) U) (coeff_nn ha hl i)
  exact tendsto_const_nhds.sub ht.hasSum.tendsto_sum_nat

theorem residual_size (ha : 0 ≤ a) (hl : a ≤ 1) (hr : 1 ≤ r) (hu : InP r U) :
    InP r (residual a U) ∧ size r (residual a U) ≤ 2 * size r U := by
  obtain ⟨σ,_,he⟩ := (tendstoInMeasure_of_tendsto_Lp (partial_limit ha hl U)).exists_seq_tendsto_ae
  exact size_limit (one_pos.trans_le hr) (mul_nonneg (by norm_num) (size_nn r U))
    (fun k => (partial_size ha hl hr hu (σ k)).1)
    (fun k => (partial_size ha hl hr hu (σ k)).2) (Lp.memLp _).aestronglyMeasurable he

end NonLocalLib.Application.C9.Scale
