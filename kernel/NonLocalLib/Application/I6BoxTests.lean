module

public import NonLocalLib.Application.I6OppositeFaces
public import NonLocalLib.Kernel.BoxMinor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Smooth tests on a box

The zero-th and pure second derivatives vanish on all faces. Tangential first derivatives then vanish there as well.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open Metric NonLocalLib.Kernel BoxFlux
open H7Continue Reference
open scoped NNReal ContDiff

local notation "dx" => NonLocalLib.Kernel.BoxFlux.deriv

variable {d : ℕ}
namespace Axes
variable {E : Axes d} {f g : Plane d → ℝ}

structure Test (E : Axes d) (f : Plane d → ℝ) : Prop where
  regular : ContDiff ℝ ∞ f
  edge : ∀ i, E.faceZero i f
  twice : ∀ i j, E.faceZero i (dx j (dx j f))

theorem tangent {i j : Fin d} (hij : i ≠ j) (hf : ContDiff ℝ 1 f)
    (hz : E.faceZero i f) : E.faceZero i (dx j f) := by
  intro x he
  have hu : (fun t : ℝ => f (x+t • e d j)) = fun _ => 0 := by
    funext t
    apply hz
    have h : E.angle i (x+t • e d j) = E.angle i x := by
      rw [angle,angle,inner_add_right,real_inner_smul_right,(frame d).orthonormal.inner_eq_zero hij]
      ring
    exact h.symm ▸ he
  have ht := ((hf.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt (e d j))
  change HasDerivAt (fun t : ℝ => f (x+t • e d j)) (dx j f x) 0 at ht
  rw [hu] at ht
  exact ht.unique (hasDerivAt_const _ _)

theorem dx_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin d) :
    dx i (f+g) = dx i f + dx i g := by
  funext x
  unfold BoxFlux.deriv
  rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem dx_smul (hf : ContDiff ℝ ∞ f) (r : ℝ) (i : Fin d) :
    dx i (r • f) = r • dx i f := by
  funext x
  unfold BoxFlux.deriv
  rw [fderiv_const_smul (hf.differentiable (by simp) x)]
  rfl

namespace Test
theorem plus (p : E.Test f) (q : E.Test g) : E.Test (f + g) := by
  refine ⟨p.regular.add q.regular,fun i x h => ?_,fun i j => ?_⟩
  · simp only [Pi.add_apply,p.edge i x h,q.edge i x h,add_zero]
  rw [dx_add p.regular q.regular,dx_add (smooth p.regular j) (smooth q.regular j)]
  intro x h
  simp only [Pi.add_apply,p.twice i j x h,q.twice i j x h,add_zero]

theorem scale (p : E.Test f) (r : ℝ) : E.Test (r • f) := by
  refine ⟨contDiff_const.smul p.regular,fun i x h => ?_,fun i j => ?_⟩
  · simp only [Pi.smul_apply,p.edge i x h,smul_zero]
  rw [dx_smul p.regular,dx_smul (smooth p.regular j)]
  intro x h
  simp only [Pi.smul_apply,p.twice i j x h,smul_zero]

#print axioms scale
#print axioms plus

end Test
end Axes

end NonLocalLib.Application.I6.Graded.Fifth
