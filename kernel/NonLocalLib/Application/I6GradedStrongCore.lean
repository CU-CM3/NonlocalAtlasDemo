module

public import NonLocalLib.Application.I6GradedRealization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extending the elliptic estimate from the strong domain
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open H7Continue Reference
variable {d N M : ℕ} {h C A ρ s Y γ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {H F E Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup Z]
    {B : Base H F} {U : Submodule ℝ F} {W : Submodule ℝ H}
    {T : Board d h C N ι σ}

namespace Coordinates
variable (P : Coordinates T B U W Z A ρ) [CompleteSpace H] [CompleteSpace F]


/-- On a strong core the estimate for H² functions must be distinguished
from density of the corresponding right-hand sides. This extension uses
both hypotheses, with no bound assumed on the inverse outside the core. -/
theorem regular_of_dense (core : Set F) (rhs : F → H)
    (consistent : ∀ v ∈ core, B.inc.adjoint (rhs v) = v)
    (bound : ∀ v ∈ core, P.hasTwo v (A*‖rhs v‖^2))
    (incl : Continuous P.incl) (dense : Dense (rhs '' core)) : P.Regular := by
  intro x δ hd
  have d : 0 < δ/4 := by positivity
  have ha : ∀ᶠ y in 𝓝 x, ‖P.incl (B.inc.adjoint x) - P.incl (B.inc.adjoint y)‖^2 < δ/4 := by
    have hc : Continuous (fun y => ‖P.incl (B.inc.adjoint x) - P.incl (B.inc.adjoint y)‖^2) :=
      (continuous_const.sub (incl.comp B.inc.adjoint.continuous)).norm.pow 2
    apply hc.continuousAt.eventually (gt_mem_nhds _)
    simpa using d
  have hb : ∀ᶠ y in 𝓝 x, A * ‖y‖^2 < A * ‖x‖^2 + δ/4 := by
    have hc : Continuous (fun y : H => A * ‖y‖^2) :=
      continuous_const.mul (continuous_id.norm.pow 2)
    exact hc.continuousAt.eventually (gt_mem_nhds (lt_add_of_pos_right _ d))
  obtain ⟨y,⟨hy,hy'⟩,v,hv,rfl⟩ := mem_closure_iff_nhds.mp (dense x) _ (ha.and hb)
  rw [consistent v hv] at hy
  obtain ⟨f,h₁,h₂,h₃⟩ := bound v hv (δ/4) d
  refine ⟨f,?_,by linarith only [h₂,hy',hd],?_⟩
  · have h := aux_sq (u:=P.incl (B.inc.adjoint x)) (v:=P.incl v) (z:=P.field f)
    exact h.trans (by linarith only [hy,h₁])
  · intro j hj
    exact (h₃ j hj).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

#print axioms regular_of_dense

end Coordinates

end NonLocalLib.Application.I6.Graded
