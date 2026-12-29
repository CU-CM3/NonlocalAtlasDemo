module
public import NonLocalLib.Kernel.StressLaw
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuity of scalar coefficients on square-integrable inputs
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
variable {F G : α → ℝ} {A R : ℕ → α → ℝ}

/-- A bounded continuous multiplier evaluated at a varying square-integrable
field, applied to a fixed L² function. No differentiability of the multiplier
and no finite total measure are needed. -/
theorem multiplier_limit (x : Lp ℝ 2 ν) (h : Continuous p)
    (hm : ∀ r, |p r| ≤ M) (g : α → ℝ) (hi : Integrable g ν) :
    Tendsto (fun y : Lp ℝ 2 ν => ∫ z, p (y z) * g z ∂ν) (𝓝 x)
      (𝓝 (∫ z, p (x z) * g z ∂ν)) := by
  apply tendsto_of_subseq_tendsto
  intro y hy
  obtain ⟨ns,_,hns⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
  refine ⟨ns,?_⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun z => M * ‖g z‖) ?_ ?_
    (hi.norm.const_mul M) ?_
  · exact .of_forall fun n => (h.measurable.comp
      (Lp.stronglyMeasurable (y (ns n))).measurable).aestronglyMeasurable.mul
      hi.aestronglyMeasurable
  · refine .of_forall fun n => .of_forall fun z => ?_
    rw [norm_mul,Real.norm_eq_abs (p _)]
    exact mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _)
  filter_upwards [hns] with z hz
  exact ((h.tendsto _).comp hz).mul_const _

theorem l2_square (x : Lp ℝ 2 ν) : (∫ z, (x z)^2 ∂ν) = ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq x,L2.inner_def]
  simp only [Real.inner_apply,sq]

theorem small_product (h : Measurable p)
    (hm : ∀ r, |p r| ≤ M) (x v y : Lp ℝ 2 ν) :
    |∫ z, p (y z) * ((y z-x z) * v z) ∂ν| ≤ M * ‖y-x‖ * ‖v‖ := by
  let F := fun z => p (y z) * (y z-x z)
  have hv : MemLp F 2 ν := by
    refine ((((Lp.memLp y).sub (Lp.memLp x)).norm).const_mul M).mono' ?_ ?_
    · exact ((h.comp (Lp.stronglyMeasurable y).measurable).mul
        ((Lp.stronglyMeasurable y).measurable.sub (Lp.stronglyMeasurable x).measurable)).aestronglyMeasurable
    exact .of_forall fun z => by
      rw [show F z = p (y z) * (y z-x z) from rfl,norm_mul,Real.norm_eq_abs (p _)]
      exact mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _)
  let u := hv.toLp F
  have he : (∫ z, p (y z) * ((y z-x z) * v z) ∂ν) = ⟪u,v⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with z hz
    simp only [u,hz,F,Real.inner_apply,mul_assoc]
  rw [he]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hp := (abs_nonneg _).trans (hm 0)
  have hle : ‖u‖^2 ≤ (M*‖y-x‖)^2 := by
    rw [← l2_square,mul_pow,← l2_square,← integral_const_mul]
    refine integral_mono_ae (Lp.memLp u).integrable_sq ((Lp.memLp _).integrable_sq.const_mul _) ?_
    filter_upwards [hv.coeFn_toLp,Lp.coeFn_sub y x] with z hz hw
    rw [hw,Pi.sub_apply]
    change (hv.toLp F z)^2 ≤ _
    rw [hz,show F z = p (y z) * (y z-x z) from rfl,mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hm _).trans (le_abs_self _))) (sq_nonneg _)
  exact le_of_sq_le_sq hle (by positivity)

#print axioms multiplier_limit
#print axioms l2_square
#print axioms small_product

end NonLocalLib.Kernel.BondPassage
