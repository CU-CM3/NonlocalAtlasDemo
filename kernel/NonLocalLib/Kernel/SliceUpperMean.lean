module

public import NonLocalLib.Kernel.SliceUpperBulk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The integrated bulk budget of translated intervals -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric

open scoped ENNReal RealInnerProductSpace

variable {f : ℝ → ℝ} {a b h x A B : ℝ} {D : Set ℝ} {u : ℝ → ℝ}
variable {R : Derivative D u}


theorem bulk_fubini (G : ℝ → ℝ) (hG : Measurable G) (hi : Integrable G) (hh : 0 < h) :
    Integrable (meanBulk G h) ∧ (∫ x, meanBulk G h x) = h * ∫ t, G t := by
  let F (t x : ℝ) := G (x+t)
  have hf : Integrable (Function.uncurry F) ((volume.restrict (Ioc (0:ℝ) h)).prod volume) := by
    apply (integrable_prod_iff
      (hG.comp (measurable_snd.add measurable_fst)).aestronglyMeasurable).mpr
    refine ⟨.of_forall fun t => hi.comp_add_right t,?_⟩
    have ht (t : ℝ) : (∫ x, ‖G (x+t)‖) = ∫ x, ‖G x‖ :=
      integral_add_right_eq_self (fun x => ‖G x‖) t
    change Integrable (fun t : ℝ => ∫ x, ‖G (x+t)‖) (volume.restrict (Ioc (0:ℝ) h))
    simp_rw [ht]
    exact integrableOn_const measure_Ioc_lt_top.ne
  have he : meanBulk G h = fun x => ∫ t in Ioc 0 h, F t x := by
    ext x
    rw [meanBulk,← intervalIntegral.integral_of_le hh.le,
      ← intervalIntegral.integral_of_le (show x ≤ x+h by linarith)]
    unfold F
    rw [intervalIntegral.integral_comp_add_left,add_zero]
  rw [he]
  refine ⟨hf.integral_prod_right,?_⟩
  rw [← integral_integral_swap hf]
  simp only [F,integral_add_right_eq_self G,setIntegral_const,smul_eq_mul,
    Real.volume_real_Ioc,sub_zero,max_eq_left hh.le]

theorem bulk_mass (R : Derivative D u) (hD : IsOpen D) (hh : 0 < h) :
    Integrable (meanBulk (areaDensity R) h) ∧
      (∫ x, meanBulk (areaDensity R) h x) = h * ∫ t in D, (R.g t)^2 := by
  have hm := (((Lp.stronglyMeasurable R.g).measurable.pow_const (2:ℕ)).indicator hD.measurableSet)
  have hi := (Lp.memLp R.g).integrable_sq.indicator hD.measurableSet
  rw [← integral_indicator hD.measurableSet]
  exact bulk_fubini _ hm hi hh

#print axioms bulk_fubini
#print axioms bulk_mass
end NonLocalLib.Kernel.SliceLimit
