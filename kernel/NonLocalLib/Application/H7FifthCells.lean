module

public import NonLocalLib.Application.H7FifthMemory
public import NonLocalLib.Application.H7FifthDensity
public import NonLocalLib.Application.H7FifthPower
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Integrating the Laplace kernel over one L1 cell
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open Real Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
variable {α τ t s r p : ℝ} {x y z : ℂ} {μ : Measure ℝ}
open NonLocalLib.Application.H7Continue
variable {j k m n : ℕ}

abbrev cell (j : ℕ) := (volume : Measure ℝ).restrict (Ioc (j:ℝ) (j+1))

theorem cell_pos (j : ℕ) : ∀ᵐ t ∂cell j, 0 < t :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => (Nat.cast_nonneg _).trans_lt ht.1

def cellKernel (α t s : ℝ) := s^(α-1)*exp (-(t*s))

def cellMass (j : ℕ) (s : ℝ) := (exp (-s))^j * (1-exp (-s))

theorem cell_mean (ha' : α < 1) (j : ℕ) :
    (∫ t, t^(-α) ∂cell j) = W α j := by
  rw [cell,← intervalIntegral.integral_of_le (by linarith : (j:ℝ) ≤ j+1),
    integral_rpow (Or.inl (by linarith : -1 < -α)),neg_add_eq_sub,W]

theorem cell_integrable (ha : 0 < α) (ha' : α < 1) (j : ℕ) :
    Integrable (fun t => t^(-α)) (cell j) := by
  by_contra h
  exact (pos_W ha ha' j).ne' ((cell_mean ha' j).symm.trans (integral_undef h))

theorem cell_exp (hs : 0 < s) (j : ℕ) :
    (∫ t, exp (-(t*s)) ∂cell j) = cellMass j s / s := by
  simp only [← mul_neg]
  rw [cell,← intervalIntegral.integral_of_le (by linarith : (j:ℝ) ≤ j+1),
    intervalIntegral.integral_comp_mul_right _ (neg_ne_zero.mpr hs.ne'),integral_exp,
    add_mul,one_mul,Real.exp_add,Real.exp_natCast_mul,smul_eq_mul,cellMass,inv_neg]
  ring

theorem cell_left (ha : 0 < α) (ht : 0 < t) :
    (∫ s, cellKernel α t s ∂positiveLine) = t^(-α)*Gamma α := by
  unfold cellKernel
  rw [positiveLine,Real.integral_rpow_mul_exp_neg_mul_Ioi ha ht,
    one_div,Real.inv_rpow ht.le,Real.rpow_neg ht.le]

theorem cell_right (hs : 0 < s) (j : ℕ) (α : ℝ) :
    (∫ t, cellKernel α t s ∂cell j) = s^(α-2)*cellMass j s := by
  unfold cellKernel
  rw [integral_const_mul,cell_exp hs,← power_times hs]
  field_simp

theorem cell_prod (ha : 0 < α) (ha' : α < 1) (j : ℕ) :
    Integrable (Function.uncurry (cellKernel α)) ((cell j).prod positiveLine) := by
  have hm : Measurable (Function.uncurry (cellKernel α)) :=
    (measurable_snd.pow_const (α-1)).mul (Real.continuous_exp.measurable.comp
      (measurable_fst.mul measurable_snd).neg)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · exact (cell_pos j).mono fun _ ht => gamma_integrability ha ht
  · apply ((cell_integrable ha ha' j).mul_const (Gamma α)).congr
    filter_upwards [cell_pos j] with t ht
    rw [← cell_left ha ht]
    apply integral_congr_ae
    filter_upwards [positive_ae] with s hs
    change cellKernel α t s = ‖cellKernel α t s‖
    rw [Real.norm_eq_abs,abs_of_nonneg]
    unfold cellKernel
    positivity

#print axioms cell_prod

end NonLocalLib.Application.H7.Fifth
