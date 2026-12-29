module
public import NonLocalLib.Application.P19PhaseTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Control of the two signed weak pairings by the potential
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Phase
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Kernel.PhaseField NonLocalLib.Kernel.FractureScale
variable {U : Set (Body 2)} {u : SliceField U ℝ} {ε η μ γ T B C M : ℝ}

theorem gradient_tests (g z : Body 2) :
    ⟪g-z,z⟫ ≤ ‖g‖^2 ∧ ⟪g-z,z⟫ + ⟪g-z,g⟫ ≤ ‖g‖^2 := by
  rw [inner_sub_left,inner_sub_left,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm g z]
  have h := sq_nonneg ‖g-z‖
  rw [norm_sub_sq_real] at h
  constructor <;> linarith [sq_nonneg ‖g‖,sq_nonneg ‖z‖]

theorem elastic_part (s : State U u) (he : 0 < ε) (hμ : 0 < μ) (hγ : 0 < γ) :
    damping s η s.G ≤ 2/μ * s.energy ε η μ γ := by
  have h : μ/2 * damping s η s.G ≤ s.energy ε η μ γ :=
    le_add_of_nonneg_right (mul_nonneg (half_pos hγ).le (integral_nonneg fun _ => by positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀ hμ]
  linarith

/-- (7.11), tested at the same time against v = ∂ₜu and u. Adding the
two equations cancels their mixed gradient terms with the printed sign.
The resulting bounds are independent of the velocity gradient. -/
theorem WeakTests.control {s : State U u} {v a L : SliceField U ℝ} {Z : Body 2 → Body 2}
    (h : WeakTests s η v a L Z) (he : 0 < ε) (hr : 0 ≤ η) (hμ : 0 < μ) (hγ : 0 < γ) :
    -(2/μ * s.energy ε η μ γ) ≤ ⟪a-L,v⟫ ∧
    -(2/μ * s.energy ε η μ γ) ≤ ⟪a-L,v+u⟫ := by
  have hz := h.gradient.density
  have hg := s.displacement.density
  have hi := s.weighted_integrable hr (g := fun x => ‖s.G x‖^2) hg.norm.integrable_sq
  have hv := s.test_integrable hr hz hz
  have hx := s.test_integrable hr hz hg
  have h₁ : (∫ x in U, stressTest s η Z Z x) ≤ damping s η s.G := by
    apply integral_mono_ae hv hi
    exact .of_forall fun x => mul_le_mul_of_nonneg_left
      (gradient_tests (s.G x) (Z x)).1 (by positivity)
  have h₂ : (∫ x in U, stressTest s η Z Z x) + (∫ x in U, stressTest s η Z s.G x)
      ≤ damping s η s.G := by
    rw [← integral_add hv hx]
    apply integral_mono_ae (hv.add hx) hi
    refine .of_forall fun x => ?_
    simp only [Pi.add_apply,stressTest,← mul_add]
    exact mul_le_mul_of_nonneg_left (gradient_tests (s.G x) (Z x)).2 (by positivity)
  rw [inner_add_right,inner_sub_left,inner_sub_left]
  constructor <;> linarith only [h.rate,h.position,h₁,h₂,elastic_part (η := η) s he hμ hγ]

#print axioms gradient_tests
#print axioms elastic_part
#print axioms WeakTests.control

end NonLocalLib.Application.P19.Phase
