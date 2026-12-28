module

public import NonLocalLib.Application.H4FifthGamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The integrable endpoint factors in the Caputo integral
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {β t : ℝ}


def factor (β r : ℝ) := kernel β r * (β * (1-r)^(β-1))

theorem factor_integrable (hβ : β ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (factor β) (Ioo 0 1) := by
  have hu : 0 < ((1-β:ℝ):ℂ).re := sub_pos.mpr hβ.2
  have hv : 0 < (β:ℂ).re := hβ.1
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (Complex.betaIntegral_convergent hu hv)
  refine (((hi.mono_set Ioo_subset_Ioc_self).norm.const_mul
    (β / Real.Gamma (1-β)))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have h₀ : 0 < r := hr.1
  have h₁ : r < 1 := hr.2
  simp only [factor,kernel,ite_eq_left h₀,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_cpow_eq_rpow_re_of_pos h₀,
    Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr h₁),Complex.ofReal_re]
  rw [show 1-β-1 = -β by ring]
  ring

theorem factor_rescale (ht : 0 < t) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    t * (kernel β (t*r) * (β * (t-t*r)^(β-1))) = factor β r := by
  have h₀ : 0 < r := hr.1
  have h₁ : 0 < 1-r := sub_pos.mpr hr.2
  rw [factor,kernel,kernel,ite_eq_left (mul_pos ht h₀),ite_eq_left h₀,
    show t-t*r = t*(1-r) by ring,Real.mul_rpow ht.le h₁.le,
    Real.mul_rpow ht.le h₀.le,Real.rpow_neg ht.le,Real.rpow_sub_one ht.ne']
  have hp := Real.rpow_pos_of_pos ht β
  field_simp

#print axioms factor_integrable

end NonLocalLib.Application.H4.Fifth
