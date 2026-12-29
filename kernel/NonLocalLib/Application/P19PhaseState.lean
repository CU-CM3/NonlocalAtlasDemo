module
public import NonLocalLib.Kernel.PhaseDirichlet
public import NonLocalLib.Kernel.CrackStored
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Dirichlet data of the antiplane phase field problem
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Phase
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Kernel.PhaseField NonLocalLib.Kernel.FractureScale
variable {U : Set (Body 2)} {u : SliceField U ℝ} {ε η μ γ T B C M : ℝ}

/-- X is the displacement, v the intact fraction. G is the gradient of X,
F the gradient of the defect 1-v, hence |F| = |∇v|. -/
structure State (U : Set (Body 2)) (X : SliceField U ℝ) where
  v : Body 2 → ℝ
  F : Body 2 → Body 2
  G : Body 2 → Body 2
  displacement : ZeroTrace U (⇑X) G
  defect : ZeroTrace U (fun x => 1-v x) F
  intact : ∀ᵐ x ∂volume.restrict U, v x ∈ Icc (0:ℝ) 1

def State.energy (s : State U u) (ε η μ γ : ℝ) :=
  μ / 2 * (∫ x in U, (s.v x ^ 2 + η) * ‖s.G x‖ ^ 2) +
  γ / 2 * (∫ x in U, (1-s.v x)^2/(2*ε) + 2*ε*‖s.F x‖^2)

def State.damage (s : State U u) := U.indicator (fun x => 1 - s.v x)
def State.phaseGrad (s : State U u) := U.indicator s.F
def State.grad (s : State U u) := U.indicator s.G

theorem State.range (s : State U u) (hU : MeasurableSet U) :
    ∀ᵐ x ∂volume, s.damage x ∈ Icc (0:ℝ) 1 := by
  filter_upwards [(ae_restrict_iff' hU).mp s.intact] with x hx
  by_cases h : x ∈ U
  · rw [damage,indicator_of_mem h]
    exact ⟨sub_nonneg.mpr (hx h).2,sub_le_self _ (hx h).1⟩
  simp [damage,h]

theorem State.extension (s : State U u) (hU : MeasurableSet U) (hb : Bornology.IsBounded U) :
    WeakField (zeroOutside u) s.grad ∧ WeakField s.damage s.phaseGrad :=
  ⟨s.displacement.extend hU hb,s.defect.extend hU hb⟩

theorem State.energy_nonneg (s : State U u) (he : 0 < ε) (hr : 0 ≤ η) (hμ : 0 < μ)
    (hγ : 0 < γ) : 0 ≤ s.energy ε η μ γ := by
  unfold energy
  exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity))
    (mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity))

#print axioms State.range
#print axioms State.extension
#print axioms State.energy_nonneg

end NonLocalLib.Application.P19.Phase
