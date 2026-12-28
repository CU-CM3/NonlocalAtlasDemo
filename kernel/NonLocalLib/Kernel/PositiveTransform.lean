module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded Laplace tests on the nonnegative half-line

Cut off both arguments at zero to test weak limits without any exponential moment assumption.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PositiveTransform

open MeasureTheory Set Filter Topology
open scoped ENNReal
open ProbabilityTheory Real

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W] {P : Measure Ω} {Q : Measure W}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Ω → ℝ} {Y : W → ℝ} {a b : ℝ}

def test (a : ℝ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => exp (-(max a 0)*(max x 0)),by fun_prop⟩ 1 (by
    intro x y
    have h (z : ℝ) : exp (-(max a 0)*(max z 0)) ∈ Icc (0:ℝ) 1 :=
      ⟨(exp_pos _).le,exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right _ _)) (le_max_right _ _))⟩
    rw [Real.dist_eq,abs_le]
    change -1 ≤ exp (-(max a 0)*(max x 0))-exp (-(max a 0)*(max y 0)) ∧
      exp (-(max a 0)*(max x 0))-exp (-(max a 0)*(max y 0)) ≤ 1
    constructor <;> linarith [(h x).1,(h x).2,(h y).1,(h y).2])

theorem eval {x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) : test a x = exp (-a*x) := by
  change exp (-(max a 0)*(max x 0)) = _
  rw [max_eq_left ha,max_eq_left hx]

def trans (P : Measure Ω) (X : Ω → ℝ) (a : ℝ) := ∫ ω, test a (X ω) ∂P

theorem int (hm : Measurable X) (a : ℝ) : Integrable (fun ω => test a (X ω)) P := by
  refine (integrable_const (μ := P) (1:ℝ)).mono' ((test a).continuous.measurable.comp hm).aestronglyMeasurable ?_
  filter_upwards with ω
  change ‖exp (-(max a 0)*(max (X ω) 0))‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (le_max_right _ _)) (le_max_right _ _))

theorem pos (hm : Measurable X) (a : ℝ) : 0 < trans P X a :=
  integral_exp_pos (f := fun ω => -(max a 0)*(max (X ω) 0)) (int hm a)

theorem strict (hm : Measurable X) (hp : ∀ᵐ ω ∂P, 0 < X ω)
    (ha : 0 ≤ a) (hab : a < b) : trans P X b < trans P X a := by
  have hg : ∀ᵐ ω ∂P, 0 < test a (X ω) - test b (X ω) := by
    filter_upwards [hp] with ω h
    rw [eval ha h.le,eval (ha.trans hab.le) h.le,sub_pos,Real.exp_lt_exp]
    exact mul_lt_mul_of_pos_right (neg_lt_neg hab) h
  have h := (int (P := P) hm a).sub (int hm b)
  have hh : 0 < ∫ ω, test a (X ω) - test b (X ω) ∂P := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae (hg.mono fun _ he => he.le)) fun e => ?_
    have hz := (integral_eq_zero_iff_of_nonneg_ae (hg.mono fun _ he => he.le) h).mp e.symm
    obtain ⟨ω,hω,he⟩ := (hg.and hz).exists
    exact hω.ne' he
  rw [integral_sub (int hm a) (int hm b),sub_pos] at hh
  exact hh

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem same (h : IdentDistrib X Y P Q) (a : ℝ) : trans P X a = trans Q Y a :=
  (h.comp (test a).continuous.measurable).integral_eq

theorem weak {ι : Type*} {l : Filter ι} {Z : ι → Ω → ℝ}
    (h : TendstoInDistribution Z l Y (fun _ => P) Q) (a : ℝ) :
    Tendsto (fun i => trans P (Z i) a) l (𝓝 (trans Q Y a)) :=
  (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h (test a)

#print axioms weak
#print axioms strict

end NonLocalLib.Kernel.PositiveTransform
