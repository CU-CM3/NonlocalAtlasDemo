module
public import NonLocalLib.Application.P19PhaseCompact
public import NonLocalLib.Kernel.IntegratedControl
public import NonLocalLib.Kernel.KineticCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The integrated energy balance for a phase-field evolution
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Phase
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Kernel.PhaseField NonLocalLib.Kernel.FractureScale
variable {U : Set (Body 2)} {u : SliceField U ℝ} {ε η μ γ T B C M : ℝ}
open NonLocalLib.Kernel.Trajectory
variable {X V : ℕ → ℝ → SliceField U ℝ} {Y L dL : ℝ → SliceField U ℝ}
    {δ l : ℕ → ℝ} {s : ∀ n t, State U (X n t)} {σ : ℕ → ℕ}

def damping (s : State U u) (η : ℝ) (Z : Body 2 → Body 2) :=
  ∫ x in U, (s.v x ^ 2 + η) * ‖Z x‖ ^ 2

/-- Kinematics and (7.10) are the only evolution identities needed.
Z represents the gradient of the velocity. Its identification is not used:
the argument works for any such field in the nonnegative dissipation. -/
structure Balance (X V : ℝ → SliceField U ℝ) (s : ∀ t, State U (X t))
    (L dL : ℝ → SliceField U ℝ) (T ε η μ γ : ℝ) : Prop where
  velocity : ∀ t ∈ Icc 0 T, HasDerivWithinAt X (V t) (Icc 0 T) t
  work : ∃ Z : ℝ → Body 2 → Body 2,
    IntervalIntegrable (fun r => damping (s r) η (Z r)) volume 0 T ∧
    ∀ t ∈ Icc 0 T, (s t).energy ε η μ γ + ‖V t‖ ^ 2 / 2 - ⟪L t,X t⟫ =
      (s 0).energy ε η μ γ + ‖V 0‖ ^ 2 / 2 - ⟪L 0,X 0⟫ -
        (∫ r in (0:ℝ)..t, damping (s r) η (Z r)) - ∫ r in (0:ℝ)..t, ⟪dL r,X r⟫

theorem Balance.upper {x y : ℝ → SliceField U ℝ} {r : ∀ t, State U (x t)}
    (h : Balance x y r L dL T ε η μ γ) (hr : 0 ≤ η) (t : ℝ) (ht : t ∈ Icc 0 T) :
    (r t).energy ε η μ γ + ‖y t‖ ^ 2 / 2 - ⟪L t,x t⟫ ≤
      (r 0).energy ε η μ γ + ‖y 0‖ ^ 2 / 2 - ⟪L 0,x 0⟫ -
        ∫ τ in (0:ℝ)..t, ⟪dL τ,x τ⟫ := by
  obtain ⟨Z,_,he⟩ := h.work
  rw [he t ht]
  exact sub_le_sub (sub_le_self _
    (intervalIntegral.integral_nonneg_of_forall ht.1
      (fun _ => integral_nonneg fun _ => by positivity))) le_rfl

#print axioms Balance.upper

end NonLocalLib.Application.P19.Phase
