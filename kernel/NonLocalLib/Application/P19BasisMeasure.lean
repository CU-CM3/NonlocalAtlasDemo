module
public import NonLocalLib.Application.P19ReturnRay
public import NonLocalLib.Application.AmbientUnique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · From finitely many actual section families to the intrinsic deformation measures
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.BoundedTest
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {e ξ : Body d} {r : ℝ}

/-- Only the prescribed pairwise sums (including twice a basis vector)
are tested. No common ambient jump set is assumed. -/
def BasisData (U : Set (Body d)) (w : Body d → Body d)
    (B : Module.Basis (Fin d) ℝ (Body d)) : Prop :=
  ∀ i j, B i + B j ≠ 0 → RayData U w (B i + B j) (‖B i + B j‖⁻¹ • (B i + B j))

-- claim: P19-t6-8@1
/-- Reverse implication up to BD. The measures are finite and charge
neither the exterior nor the boundary. Identifying the singular part
with the two-sided jump measure is a further geometric assertion. -/
theorem bd_of_basis (ho : IsOpen U) (hi : IntegrableOn w U)
    (B : Module.Basis (Fin d) ℝ (Body d)) (h : BasisData U w B) :
    BD U w := by
  apply measure_of_mixed ho hi
  apply basis_to_bd hi B
  intro i j
  by_cases hn : B i + B j = 0
  · rw [hn]
    exact ⟨0,fun φ _ => by simp [work]⟩
  exact diagonal_of_data ho hi hn (h i j hn)

def BD.entry (h : BD U w) (p q : Body d) : SignedMeasure (Body d) :=
  (h.2 p q).choose

theorem BD.acts (h : BD U w) (p q : Body d) :
    Represents U (component U w p q) (h.entry p q) :=
  (h.2 p q).choose_spec.1

theorem BD.finite (h : BD U w) (p q : Body d) :
    (h.entry p q).totalVariation univ < ∞ :=
  (h.2 p q).choose_spec.2.1

theorem BD.exterior (h : BD U w) (p q : Body d) :
    (h.entry p q).totalVariation Uᶜ = 0 :=
  (h.2 p q).choose_spec.2.2

theorem BD.unique (h : BD U w) (ho : IsOpen U) {σ : SignedMeasure (Body d)}
    (hw : Represents U (component U w p q) σ) :
    h.entry p q = σ := Represents.unique ho (h.acts p q) hw

theorem BD.symm (h : BD U w) (ho : IsOpen U) (p q : Body d) :
    h.entry p q = h.entry q p := by
  apply Represents.ext ho (h.acts _ _) (h.acts _ _)
  intro φ _
  rw [component,component,add_comm]

#print axioms bd_of_basis
#print axioms BD.acts
#print axioms BD.finite
#print axioms BD.exterior
#print axioms BD.unique
#print axioms BD.symm

end NonLocalLib.Application.P19.BoundedDeformation
