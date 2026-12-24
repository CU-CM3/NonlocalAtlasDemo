module

public import NonLocalLib.Kernel.Variational
public import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Linarith

/-!
# Coarse and fine test spaces for the S06 abstract

The correction is computed with a fixed load. The resulting trial set
is an affine image. Its linear part has a separate basis representation.
-/

@[expose] public section

noncomputable section

open NonLocalLib.Kernel.Variational

namespace NonLocalLib.Application.S06

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)
    (W : Submodule ℝ E) [CompleteSpace W] (f : StrongDual ℝ E)

/-- Solve the fine-scale residual equation. -/
def reconstruct (v : E) : E :=
  v + (galerkin B hB W (f - B v) : E)

/-- Correcting a test basis uses the homogeneous fine problem. -/
def linearPart : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - W.subtypeL.comp
    ((solve _ (coerciveOn B hB W)).comp (B.bilinearComp (.id ℝ E) W.subtypeL))

theorem affine (v : E) :
    reconstruct B hB W f v = linearPart B hB W v + (galerkin B hB W f : E) := by
  have split : (f - B v).comp W.subtypeL =
      f.comp W.subtypeL - (B v).comp W.subtypeL := by ext; rfl
  unfold reconstruct galerkin
  rw [split, map_sub, Submodule.coe_sub]
  change v + (_ - _) = (v - _) + _
  abel

theorem fine (v w : E) (hw : w ∈ W) : B (reconstruct B hB W f v) w = f w := by
  rw [reconstruct, map_add]
  change B v w + B (galerkin B hB W (f - B v)) w = f w
  rw [galerkin_apply B hB W _ _ hw]
  exact add_sub_cancel _ _

variable [CompleteSpace E]

-- claim: S06-result-1@1
/-- Model for the abstract, guided by (4.1)–(4.3) of the separate 2017
review manuscript. Construct the fine correction and prove unique recovery
from coarse tests in a coercive Hilbert direct sum. For a fixed load the
trial set here is the affine image under reconstruction. Identifying
it with a span of basis vectors requires an additional argument.
No peridynamic DG space or localization estimate is assumed proved. -/
theorem recovery (H : Submodule ℝ E) (direct : IsCompl H W) :
    (∀ v : H, (∀ w ∈ H, B (reconstruct B hB W f v) w = f w) ↔
      reconstruct B hB W f v = solve B hB f) ∧
    ∃! v : H, ∀ w ∈ H, B (reconstruct B hB W f v) w = f w := by
  have iff (v : H) : (∀ w ∈ H, B (reconstruct B hB W f v) w = f w) ↔
      reconstruct B hB W f v = solve B hB f := by
    constructor
    · intro coarse
      apply eq_solve
      intro x
      obtain ⟨y, z, rfl, _⟩ := Submodule.existsUnique_add_of_isCompl direct x
      rw [map_add, map_add, coarse y y.property, fine B hB W f v z z.property]
    · intro eq w _
      rw [eq, solve_apply]
  obtain ⟨u, z, total, unique⟩ :=
    Submodule.existsUnique_add_of_isCompl direct (solve B hB f)
  have sub : z = galerkin B hB W (f - B u) := by
    apply eq_solve _ (coerciveOn B hB W)
    intro w
    change B z w = f w - B u w
    rw [eq_sub_iff_add_eq']
    change (B u + B z) w = f w
    rw [← map_add, total, solve_apply]
  refine ⟨iff, u, (iff u).mpr ?_, fun v h => (unique v _ ((iff v).mp h)).1⟩
  rw [reconstruct, ← sub, total]

-- claim: S06-result-2@2
/-- Conditional mixed-model estimate for the abstract. A fine correction
annihilates the fine residual. Bounding the remaining coarse residual by
ε times the coarse test norm and assuming a bounded splitting P gives an
energy error at most ε‖P‖/c. Establishing this residual bound and a uniform
splitting for a specific pair of local and nonlocal models remains open. -/
theorem mixedError (H : Submodule ℝ E) (P : E →L[ℝ] H)
    (split : ∀ x : E, x - (P x : E) ∈ W)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) (coercive : ∀ x, c * ‖x‖ ^ 2 ≤ B x x)
    (u : H) (coarse : ∀ w : H, |B (reconstruct B hB W f u) w - f w| ≤ ε * ‖w‖) :
    ‖reconstruct B hB W f u - solve B hB f‖ ≤ ε * ‖P‖ / c := by
  apply (residual_bound B hB f _ hc coercive).trans
  apply div_le_div_of_nonneg_right _ hc.le
  apply (B (reconstruct B hB W f u) - f).opNorm_le_bound (mul_nonneg hε (norm_nonneg P))
  intro x
  have small := fine B hB W f u _ (split x)
  rw [map_sub, map_sub] at small
  have eq : B (reconstruct B hB W f u) x - f x =
      B (reconstruct B hB W f u) (P x) - f (P x) := by linarith only [small]
  change ‖B (reconstruct B hB W f u) x - f x‖ ≤ _
  rw [Real.norm_eq_abs, eq, mul_assoc]
  exact (coarse (P x)).trans (mul_le_mul_of_nonneg_left (P.le_opNorm x) hε)

#print axioms affine
#print axioms recovery
#print axioms mixedError

end NonLocalLib.Application.S06
