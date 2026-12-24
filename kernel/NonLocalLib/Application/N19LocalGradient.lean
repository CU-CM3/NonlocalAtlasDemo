module

public import NonLocalLib.Application.N19LocalEdges
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N19.Local
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} [Fintype ι]
    {u v A c p B D hx hy X Y : ℝ}

variable {b : ι → H} {l : ι → V}

variable {J : Type*} [Fintype J]

-- claim: N19-t4-7@2
/-- Derivative on interior cells. A horizontal direction is some j.
The vertical direction is none. One common reciprocal-mass bound
is used for all directions. -/
theorem derivatives (q : Option J → Edge ι H V A c) (e : H)
    (X Y : Option J → ℝ) (unit : ∀ j, (q j).exactUnit e)
    (osc : ∀ j, (q j).interiorCost e (p*(hx*X j + hy*Y j))) :
    horizontal (fun j => (q (some j)).derivative) ≤ cost ι A c *
      horizontal (fun j => (q (some j)).w) ∧
    ‖(q none).derivative‖ ≤ cost ι A c * ‖(q none).w‖ ∧
    ∀ j, ‖(q j).R (q j).w-(q j).derivative‖ ≤
      (1+cost ι A c)*p*(hx*X j + hy*Y j) := by
  refine ⟨(gradient q).1,(gradient q).2,fun j => ?_⟩
  rw [mul_assoc]
  exact (q j).normal e (unit j) (osc j)

#print axioms derivatives

-- claim: N19-t4-8@2
/-- Lateral faces: the normal derivative can be nonzero on the face.
Use scalar reproduction in this direction and zero trace in the
tangential directions, including the extended variable. -/
theorem lateral (q : Option J → Edge ι H V A c) (e : H)
    (X Y : Option J → ℝ) (normal : J)
    (unit : (q (some normal)).exactUnit e)
    (osc : (q (some normal)).interiorCost e
      (p*(hx*X (some normal) + hy*Y (some normal))))
    (tang : ∀ j, j ≠ some normal → ‖(q j).w‖ ≤ p*(hx*X j + hy*Y j)) :
    horizontal (fun j => (q (some j)).derivative) ≤ cost ι A c *
      horizontal (fun j => (q (some j)).w) ∧
    ‖(q none).derivative‖ ≤ cost ι A c * ‖(q none).w‖ ∧
    ∀ j, ‖(q j).R (q j).w-(q j).derivative‖ ≤
      (1+cost ι A c)*p*(hx*X j + hy*Y j) := by
  refine ⟨(gradient q).1,(gradient q).2,fun j => ?_⟩
  rw [mul_assoc]
  by_cases h : j = some normal
  · subst j
    exact (q _).normal e unit osc
  · exact (q j).tangent (tang j h)

#print axioms lateral
end NonLocalLib.Application.N19.Local
