module
public import NonLocalLib.Application.P19PhaseBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The two weak tests in the printed equation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Phase
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Kernel.PhaseField NonLocalLib.Kernel.FractureScale
variable {U : Set (Body 2)} {u : SliceField U ℝ} {ε η μ γ T B C M : ℝ}

/-- Gradient term of (7.11) with the printed difference u − ∂ₜu.
Z is the gradient of the velocity. Y is the gradient of a test. -/
def stressTest (s : State U u) (η : ℝ) (Z Y : Body 2 → Body 2) (x : Body 2) :=
  (s.v x^2 + η) * ⟪s.G x - Z x,Y x⟫

/-- Only the two admissible functions ∂ₜu and u from (7.11) are used.
This makes no assumption on the size of their gradients. -/
structure WeakTests (s : State U u) (η : ℝ) (v a L : SliceField U ℝ)
    (Z : Body 2 → Body 2) : Prop where
  gradient : ZeroTrace U (⇑v) Z
  rate : ⟪a,v⟫ + (∫ x in U, stressTest s η Z Z x) = ⟪L,v⟫
  position : ⟪a,u⟫ + (∫ x in U, stressTest s η Z s.G x) = ⟪L,u⟫

theorem State.weighted_integrable (s : State U u) (hr : 0 ≤ η)
    {g : Body 2 → ℝ} (hg : IntegrableOn g U) :
    IntegrableOn (fun x => (s.v x^2 + η) * g x) U := by
  have hv : Measurable s.v := by
    have h := s.defect.meas
    have h' : s.v = fun x => 1 - (1-s.v x) := by ext; ring
    rw [h']
    exact measurable_const.sub h
  refine Integrable.bdd_mul (c := 1 + η) hg
    ((hv.pow_const _).add measurable_const).aestronglyMeasurable ?_
  filter_upwards [s.intact] with x hx
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ s.v x^2 + η)]
  nlinarith [hx.1,hx.2]

theorem State.test_integrable (s : State U u) (hr : 0 ≤ η)
    {Z Y : Body 2 → Body 2} (hz : MemLp Z 2 (volume.restrict U))
    (hy : MemLp Y 2 (volume.restrict U)) :
    IntegrableOn (stressTest s η Z Y) U := by
  have h := s.displacement.density.sub hz
  apply s.weighted_integrable hr (g := fun x => ⟪(s.G-Z) x,Y x⟫)
  exact (h.norm.integrable_mul hy.norm).mono'
    (h.aestronglyMeasurable.inner hy.aestronglyMeasurable)
    (.of_forall fun _ => norm_inner_le_norm _ _)

#print axioms State.weighted_integrable
#print axioms State.test_integrable

end NonLocalLib.Application.P19.Phase
