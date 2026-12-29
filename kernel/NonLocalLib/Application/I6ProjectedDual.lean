module
public import NonLocalLib.Application.I6BaseProjection
public import NonLocalLib.Application.I6GradedStrong
public import NonLocalLib.Application.I6GradedTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · The projected adjoint in Proposition 4.7 of the cited v3

The boundary load for (4.17) belongs to the horizontal space. The
other projection in this argument acts on the cylinder. No elliptic
regularity of all L² loads is used by the two estimates below.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Slab
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Base H F} {s Y h K L γ R : ℝ} {M : ℕ}

open NonLocalLib.Kernel.ProjectedTrace
variable [CompleteSpace H] [CompleteSpace E]
    {V : Submodule ℝ E} [V.HasOrthogonalProjection]
    {W : Submodule ℝ H} [W.HasOrthogonalProjection]
    (D : Slab B E s Y)

theorem adjoint_projected (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (V : Submodule ℝ E) [V.HasOrthogonalProjection] (w : E) :
    let E₀ := w-V.starProjection w
    let e := D.J E₀
    let p := W.starProjection e
    let z := D.J.adjoint p
    p ∈ W ∧ (∀ φ, ⟪φ,z⟫ = ⟪D.J φ,p⟫) ∧
    ‖p‖^2 = ⟪E₀,z-V.starProjection z⟫ ∧
    ‖e‖^2 = ‖e-p‖^2 + ‖p‖^2 := by
  refine ⟨W.starProjection_apply_mem _,fun φ => D.J.adjoint_inner_right φ _,
    projected_identity W D.J (NonLocalLib.Kernel.Energy.projected V w) (V.starProjection_apply_mem _),split_sq W _⟩

variable [CompleteSpace F]

/-- An approximation estimate on the projected load alone is sufficient. -/
theorem restricted_error {w : E} {A C : ℝ} (hK : 0 < K)
    (hA : 0 < A) (hC : 0 ≤ C) (pa : B.Means W A) (iv : B.Inverse W K)
    (du : ∀ p ∈ W, ∀ r : ℝ, B.sob (1-s) p r →
      ∃ v ∈ V, ‖D.J.adjoint p - v‖ ≤ C * r) :
    ‖D.J w - D.J (V.starProjection w)‖ ≤
      (A^s + C * K^(1-s)) * ‖w - V.starProjection w‖ := by
  apply NonLocalLib.Kernel.ProjectedTrace.error W D.J (NonLocalLib.Kernel.Energy.projected V w) (by positivity)
  · exact pa.fractional hA D.order (D.strong _)
  intro p hp
  obtain ⟨v,hv,he⟩ := du p hp _ (iv.fractional hK D.order hp)
  exact ⟨v,hv,he.trans_eq (mul_assoc _ _ _).symm⟩

theorem projected_data {x : H} {A C : ℝ} (hK : 0 < K)
    (hA : 0 < A) (hC : 0 ≤ C) (pa : B.Means W A) (iv : B.Inverse W K)
    (du : ∀ p ∈ W, ∀ r : ℝ, B.sob (1-s) p r →
      ∃ v ∈ V, ‖D.J.adjoint p - v‖ ≤ C * r)
    (pr : ‖D.J.adjoint x - extension D.J V x‖ ≤ R) :
    ‖Mesh.state D.J x - Mesh.discrete D.J V x‖ ≤ (A^s + C*K^(1-s)) * R := by
  apply (restricted_error D hK hA hC pa iv du).trans
  exact mul_le_mul_of_nonneg_left pr (by positivity)

#print axioms adjoint_projected
#print axioms restricted_error
#print axioms projected_data

end NonLocalLib.Application.I6.Graded.Slab
