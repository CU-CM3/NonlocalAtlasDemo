module
public import NonLocalLib.Kernel.EndpointSquare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balance of incoming and outgoing physical offsets
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U : Set (Body d)} {δ : ℕ → ℝ}
  {q x ξ : Body d} {G : Body d → Body d} {w : Body d → ℝ}
  {μ : Measure (Body d)}
variable {F : Pair d → ℝ} [SFinite μ]

def endpointForce (μ : Measure (Body d)) (F : Pair d → ℝ) (x : Body d) :=
  ∫ ξ, (F (ξ,x-ξ) - F (ξ,x)) / Real.sqrt ‖ξ‖ ∂μ

theorem endpoint_pair (hμ : Integrable (fun ξ => ‖ξ‖⁻¹) μ)
    (hw : MemLp w 2 (volume : Measure (Body d))) (hF : MemLp F 2 (μ.prod volume)) :
    (∫ x, endpointForce μ F x * w x) =
      ∫ y, F y * ((w (y.2+y.1) - w y.2) / Real.sqrt ‖y.1‖) ∂μ.prod volume := by
  have hv := left_mem hμ hw
  let A := leftValue w
  have h₁ : Integrable (fun y => F (step (-1) y) * A y) (μ.prod volume) :=
    (step_mem hF (-1)).integrable_mul hv
  have h₂ : Integrable (fun y => F y * A y) (μ.prod volume) := hF.integrable_mul hv
  have h₃ : Integrable (fun y => F y * A (step 1 y)) (μ.prod volume) :=
    hF.integrable_mul (step_mem hv 1)
  calc
    _ = ∫ y, (F (step (-1) y) * A y - F y * A y) ∂μ.prod volume := by
      rw [integral_prod_symm _ (show Integrable (fun y => F (step (-1) y) * A y -
        F y * A y) (μ.prod volume) from h₁.sub h₂)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [endpointForce,← integral_mul_const]
      refine integral_congr_ae (.of_forall fun ξ => ?_)
      simp [step,sub_eq_add_neg,A,leftValue]
      ring
    _ = _ := by
      rw [integral_sub h₁ h₂,step_transfer μ A F 1,← integral_sub h₃ h₂]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp [A,leftValue,step]
      ring

#print axioms endpoint_pair

end NonLocalLib.Kernel.BondPassage
