module

public import NonLocalLib.Application.H7FifthMoments
public import NonLocalLib.Application.H7FifthSampled
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Analytic continuation of the sampled relaxation integrals
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open Real Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
variable {α τ t s r p : ℝ} {x y z : ℂ} {μ : Measure ℝ}
open NonLocalLib.Application.H7Continue (b)
variable {j k m n : ℕ}
open NonLocalLib.Application.H7.OneSided
open NonLocalLib.Application.H9Continue
variable {K d θ δ R : ℝ} {q : ℂ}

def atom (j : ℕ) (x : ℂ) (s : ℝ) : ℂ :=
  (Real.exp (-s) : ℂ)^j * fraction 1 x (relax s)

def atomDerivative (j : ℕ) (x : ℂ) (s : ℝ) : ℂ :=
  (Real.exp (-s) : ℂ)^j * derivativeTerm 1 x (relax s)

def transform (α τ : ℝ) (j : ℕ) (x : ℂ) :=
  ∫ s, atom j x s ∂spectrum α τ

theorem atom_value (j : ℕ) (x : ℂ) (s : ℝ) :
    atom j x s = (Real.exp (-s) : ℂ)^j * (x+(relax s:ℂ))⁻¹ := by
  simp only [atom,fraction,sub_self,Real.rpow_zero,Complex.ofReal_one,one_div]

theorem zero_value (x : ℂ) (s : ℝ) : atom 0 x s = (x+(relax s:ℂ))⁻¹ := by
  rw [atom_value,pow_zero,one_mul]

theorem exponential_meas (j : ℕ) : Measurable (fun s : ℝ => (Real.exp (-s):ℂ)^j) :=
  (Complex.measurable_ofReal.comp (Real.continuous_exp.measurable.comp measurable_id.neg)).pow_const _

theorem atom_meas (j : ℕ) (x : ℂ) : Measurable (atom j x) :=
  (exponential_meas j).mul ((fraction_meas 1 x).comp relax_meas)

theorem atom_deriv_meas (j : ℕ) (x : ℂ) : Measurable (atomDerivative j x) :=
  (exponential_meas j).mul ((derivative_meas 1 x).comp relax_meas)

theorem cell_fraction (hs : 0 < s) : (relax s)^(1-1:ℝ)/(1+relax s) = cellMass 0 s := by
  have hp := Real.exp_pos s
  have hn := sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)
  rw [sub_self,Real.rpow_zero,cellMass,pow_zero,one_mul,Real.exp_neg,relax]
  field_simp
  ring

theorem decay (hs : 0 < s) (j : ℕ) : ‖(Real.exp (-s):ℂ)^j‖ ≤ 1 := by
  rw [norm_pow,Complex.norm_of_nonneg (Real.exp_pos _).le]
  exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le))

theorem atom_bound (j : ℕ) (hp : 0 < p) (hs : 0 < s)
    (he : 1+relax s ≤ p * ‖x+(relax s:ℂ)‖) :
    ‖atom j x s‖ ≤ p * cellMass 0 s := by
  rw [atom,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (decay hs j)).trans
  simpa only [cell_fraction hs] using fraction_bound hp (relax_pos hs) he 1

theorem atom_deriv_bound (j : ℕ) (hp : 0 < p) (hs : 0 < s)
    (he : 1+relax s ≤ p * ‖x+(relax s:ℂ)‖) :
    ‖atomDerivative j x s‖ ≤ p^2 * cellMass 0 s := by
  rw [atomDerivative,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (decay hs j)).trans
  simpa only [cell_fraction hs] using derivative_bound hp (relax_pos hs) he 1

theorem atom_integrable (ha : 0 < α) (ha' : α < 1) (ht : 0 < τ) (j : ℕ)
    (hx : x ∈ Complex.slitPlane) : Integrable (atom j x) (spectrum α τ) := by
  obtain ⟨c,hc,D,hD,h⟩ := local_separation hx
  apply ((cellMass_integrable ha ha' ht 0).const_mul c).mono'
    (atom_meas _ _).aestronglyMeasurable
  exact (spectrum_support α τ).mono fun _ hs =>
    atom_bound j hc hs (h x (mem_of_mem_nhds hD) _ (relax_pos hs).le)

theorem transform_holomorphic (ha : 0 < α) (ha' : α < 1) (ht : 0 < τ) (j : ℕ) :
    DifferentiableOn ℂ (transform α τ j) Complex.slitPlane := by
  intro x hx
  obtain ⟨c,hc,D,hD,h⟩ := local_separation hx
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := atom j) (F' := atomDerivative j) hD
    (Eventually.of_forall fun z => (atom_meas j z).aestronglyMeasurable)
    (atom_integrable ha ha' ht _ hx) (atom_deriv_meas j x).aestronglyMeasurable ?_
    ((cellMass_integrable ha ha' ht 0).const_mul (c^2)) ?_
  · exact hh.2.differentiableAt.differentiableWithinAt
  · exact (spectrum_support α τ).mono fun _ hs y hy =>
      atom_deriv_bound j hc hs (h y hy _ (relax_pos hs).le)
  · filter_upwards [spectrum_support α τ] with s hs
    intro y hy
    have hn := norm_pos_iff.mp (denom_pos hc (relax_pos hs) (h y hy _ (relax_pos hs).le))
    exact (fraction_deriv hn 1).const_mul ((Real.exp (-s):ℂ)^j)

#print axioms atom_integrable
#print axioms transform_holomorphic

end NonLocalLib.Application.H7.Fifth
