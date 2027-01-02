module

public import NonLocalLib.Application.P4HorizonLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P4 · A positive influence realizing the hypothesis at every radius
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Navier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Isotropic NonLocalLib.Kernel.Longitudinal
open NonLocalLib.Kernel.RadialDerivative NonLocalLib.Application.P4.Body
open MeasureTheory FourierTransform TemperedDistribution Module
open scoped SchwartzMap LineDeriv

def tent (δ r : ℝ) := max (δ - r) 0

theorem tent_mass (b : Basis) {δ : ℝ} (hd : 0 < δ) : 0 < mass (tent δ) := by
  let f := fun z : V => tent δ ‖z‖ * ‖z‖ ^ 2
  have hc : Continuous f := by unfold f tent; fun_prop
  have hs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) δ)
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    by_contra! h
    exact hz (by simp [f,tent,max_eq_right (sub_nonpos.mpr h.le)])
  have hn : 0 ≤ f := fun z => mul_nonneg (le_max_right _ _) (sq_nonneg _)
  have hp : f ((δ/2) • b 0) ≠ 0 := by
    rw [show f ((δ/2) • b 0) = tent δ ‖(δ/2) • b 0‖ * ‖(δ/2) • b 0‖ ^ 2 from rfl,
      norm_smul,b.orthonormal.1 (0 : Index),mul_one,Real.norm_of_nonneg (half_pos hd).le,
      tent,max_eq_left (by linarith : 0 ≤ δ-δ/2)]
    exact (mul_pos (by linarith) (by positivity)).ne'
  exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs hn hp

def influence (η μ δ r : ℝ) := 15 * μ / (η * mass (tent δ)) * tent δ r

theorem influence_support (η μ δ r : ℝ) (hr : δ ≤ r) : influence η μ δ r = 0 := by
  simp [influence,tent,max_eq_right (sub_nonpos.mpr hr)]

theorem influence_exact (b : Basis) {η : ℝ} (he : 0 < η) (μ : ℝ) {δ : ℝ}
    (hd : 0 < δ) : shear η (influence η μ δ) = μ := by
  have hm := tent_mass b hd
  have hw : mass (influence η μ δ) = 15 * μ / (η * mass (tent δ)) * mass (tent δ) := by
    unfold mass influence
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    rfl
  rw [shear,hw]
  field_simp

-- claim: P4-result-2@2
/-- A separate example. Normalized tents are strictly positive on the
open horizon and vanish at and beyond the horizon boundary. -/
theorem influence_horizons (b : Basis) {η μ : ℝ} (he : 0 < η) (hm : 0 < μ) :
    Horizons (influence η μ) η μ ∧
    (∀ δ > 0, ∀ r < δ, 0 < influence η μ δ r) := by
  refine ⟨⟨he,hm,?_,?_⟩,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with δ hd
    have h := tent_mass b (show 0 < δ from hd)
    refine ⟨by unfold influence tent; fun_prop,fun r _ => ?_,influence_support η μ δ⟩
    exact mul_nonneg (by positivity) (le_max_right _ _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hd
    have hi := influence_exact b he μ (show 0 < δ from hd)
    rw [shear,mass_ball (influence_support η μ δ)] at hi
    linear_combination -hi
  · intro δ hd r hr
    have h := tent_mass b hd
    exact mul_pos (by positivity) (lt_max_of_lt_left (sub_pos.mpr hr))

#print axioms influence_exact
#print axioms influence_horizons

end NonLocalLib.Application.P4.Navier
