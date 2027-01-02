module

public import NonLocalLib.Application.P2HorizonValues
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 — simple elastic responses in the state norm

A single Hilbert-space law works for every current deformation and
every representative of its L² class. At a continuous noncollapsed
state it has classical force values and the work formula (23).
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Constitutive

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.EdgeKernel
open NonLocalLib.Application.P2Isotropy

variable {δ M k α : ℝ} {w : ℝ → ℝ} {Y Z : Vec3 → Vec3}

/-- The two maps are fixed before the state. Regular includes bounded
values, integrability and convergence of all fine tagged sums. -/
def Realizes (δ : ℝ) (W : State δ → ℝ) (T : State δ → State δ)
    (Y : Vec3 → Vec3) (energyValue : ℝ) (forceValue : Vec3 → Vec3) :=
  Regular δ Y ∧ Regular δ forceValue ∧
  (∃ U : State δ, U =ᵐ[bonds δ] Y) ∧
  ∀ U : State δ, U =ᵐ[bonds δ] Y →
    W U = energyValue ∧ T U =ᵐ[bonds δ] forceValue ∧
    HasFDerivAt W (innerSL ℝ (T U)) U ∧
    ∀ v : State δ,
      Integrable (fun x => ⟪forceValue x,v x⟫) (bonds δ) ∧
      innerSL ℝ (T U) v = ∫ x, ⟪forceValue x,v x⟫ ∂bonds δ

theorem realize {W : State δ → ℝ} {T : State δ → State δ} {e : ℝ}
    (hy : Continuous Y) (hz : Continuous Z)
    (h : ∀ U : State δ, U =ᵐ[bonds δ] Y → W U = e ∧ T U =ᵐ[bonds δ] Z ∧
      HasFDerivAt W (innerSL ℝ (T U)) U) : Realizes δ W T Y e Z := by
  have hr := regular δ hy.continuousOn
  have hm := hr.2.2.2
  refine ⟨hr,regular δ hz.continuousOn,⟨hm.toLp _,hm.coeFn_toLp⟩,?_⟩
  intro U hu
  obtain ⟨he,ht,hd⟩ := h U hu
  refine ⟨he,ht,hd,fun v => ?_⟩
  have eq : (fun x => ⟪T U x,v x⟫) =ᵐ[bonds δ] fun x => ⟪Z x,v x⟫ := by
    filter_upwards [ht] with x hx
    rw [hx]
  rw [innerSL_apply_apply,L2.inner_def]
  exact ⟨(L2.integrable_inner (𝕜:=ℝ) _ _).congr eq,integral_congr_ae eq⟩

def elastic (a : Radial δ w M) (k α : ℝ) (U : State δ) := stateForce a U k α

-- claim: P2-result-1@2
/-- From the vector energy to the actual force. Equations (81)–(85),
(100)–(101) and (104)–(105), with a bounded continuous radial weight.
The linear fluid is the case α = 0. -/
theorem material (a : Radial δ w M) (hw : Continuous w) (k α : ℝ)
    (hy : Continuous Y) (hn : Noncollapsed Y) :
    Realizes δ (potential δ k α w) (elastic a k α) Y
      (energy δ k α w Y) (force δ k α w Y) := by
  refine realize hy (continuous_force δ k α hw hy hn) (fun U hu => ?_)
  exact ⟨congr_energy hu k α,(stateForce_ae a U k α).trans (congr_force hu k α),
    state_derivative a U (free_of_ae hu hn) k α⟩

theorem ordinary_frame (Y : Vec3 → Vec3) (Q : Vec3 ≃ₗᵢ[ℝ] Vec3) :
    energy δ k α w (Q ∘ Y) = energy δ k α w Y ∧
    force δ k α w (Q ∘ Y) = Q ∘ force δ k α w Y := by
  have he : dilation δ w (Q ∘ Y) = dilation δ w Y := by
    simp [dilation,contribution]
  constructor
  · simp [P2Isotropy.energy,he,deviation]
  funext x
  simp [force,intensity,deviation,he]

#print axioms realize
#print axioms material
#print axioms ordinary_frame

end NonLocalLib.Application.P2.Constitutive
