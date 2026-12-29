module
public import NonLocalLib.Application.P19PhaseSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · A scale-independent comparison with the physical coefficients
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Phase
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Kernel.PhaseField NonLocalLib.Kernel.FractureScale
variable {U : Set (Body 2)} {u : SliceField U ℝ} {ε η μ γ T B C M : ℝ}

def coefficient (μ γ : ℝ) := 32 / γ + 8 / μ

theorem compare_terms (he : 0 < ε) (hr : 0 ≤ η) (hμ : 0 < μ) (hγ : 0 < γ)
    {d l r w : ℝ} (hd : 0 ≤ d) (hl : 0 ≤ l) (hr' : 0 ≤ r) (hw : 0 ≤ w) :
    8 / ε * d + 8 * ε * l + 4 * w ≤ coefficient μ γ *
      (μ / 2 * (w + η * r) + γ / 2 * (d/(2*ε) + 2*ε*l)) := by
  let H := μ / 2 * (w + η * r) + γ / 2 * (d/(2*ε) + 2*ε*l)
  have h₁ : 8 / ε * d + 8 * ε * l ≤ 32 / γ * H := by
    have h : γ / 2 * (d/(2*ε) + 2*ε*l) ≤ H := le_add_of_nonneg_left (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    rw [← mul_assoc,show 32 / γ * (γ / 2) = 16 by field_simp; ring]
    have hd' : 8 / ε * d = 16 * (d / (2 * ε)) := by ring
    rw [hd']
    nlinarith only [mul_nonneg he.le hl]
  have h₂ : 4*w ≤ 8 / μ * H := by
    have h : μ / 2 * w ≤ H := (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg hr hr')) (half_pos hμ).le).trans
        (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    rw [← mul_assoc,show 8 / μ * (μ / 2) = 4 by field_simp; ring]
  rw [coefficient,add_mul]
  exact add_le_add h₁ h₂

theorem State.diffuse_le (s : State U u) (hU : MeasurableSet U) (hb : Bornology.IsBounded U)
    (he : 0 < ε) (hr : 0 ≤ η) (hμ : 0 < μ) (hγ : 0 < γ) :
    diffuseBound s.damage s.phaseGrad s.grad ε ≤ coefficient μ γ * s.energy ε η μ γ := by
  rw [s.energy_split hU hb,diffuseBound]
  exact compare_terms he hr hμ hγ (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

#print axioms compare_terms
#print axioms State.diffuse_le

end NonLocalLib.Application.P19.Phase
