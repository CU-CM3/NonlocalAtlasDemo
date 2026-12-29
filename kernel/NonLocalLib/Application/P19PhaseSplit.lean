module
public import NonLocalLib.Application.P19PhaseState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Exact diffuse energy after extension and separation of the positive residual
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Phase
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Kernel.PhaseField NonLocalLib.Kernel.FractureScale
variable {U : Set (Body 2)} {u : SliceField U ℝ} {ε η μ γ T B C M : ℝ}

theorem State.energy_split (s : State U u) (hU : MeasurableSet U) (hb : Bornology.IsBounded U)
    (ε η μ γ : ℝ) :
    s.energy ε η μ γ =
    μ / 2 * ((∫ x, elastic s.damage s.grad x) + η * ∫ x, ‖s.grad x‖^2) +
    γ / 2 * ((∫ x, s.damage x ^ 2)/(2*ε) + 2*ε * ∫ x, ‖s.phaseGrad x‖^2) := by
  obtain ⟨H,V⟩ := s.extension hU hb
  have hi := H.elastic_int V (s.range hU)
  have h₁ : (∫ x in U, (s.v x ^ 2 + η) * ‖s.G x‖ ^ 2) =
      ∫ x, elastic s.damage s.grad x + η * ‖s.grad x‖^2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := U)
      (fun x hx => by simp [elastic,grad,hx])]
    apply setIntegral_congr_fun hU
    intro x hx
    simp [elastic,damage,grad,hx,add_mul]
  have h₂ : (∫ x in U, (1-s.v x)^2/(2*ε) + 2*ε*‖s.F x‖^2) =
      ∫ x, s.damage x^2/(2*ε) + 2*ε*‖s.phaseGrad x‖^2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := U)
      (fun x hx => by simp [damage,phaseGrad,hx])]
    apply setIntegral_congr_fun hU
    intro x hx
    simp [damage,phaseGrad,hx]
  rw [energy,h₁,h₂,integral_add hi (H.energy.const_mul η),
    integral_add (V.square.div_const (2*ε)) (V.energy.const_mul (2*ε)),integral_div,
    integral_const_mul,integral_const_mul]

#print axioms State.energy_split

end NonLocalLib.Application.P19.Phase
