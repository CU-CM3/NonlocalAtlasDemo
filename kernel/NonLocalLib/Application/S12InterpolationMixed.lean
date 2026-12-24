module

public import NonLocalLib.Application.S12InterpolationPropagation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Two-axis consistency of the mixed gradient

For i ≠ j, the i derivative of the interpolation along i
and j is the i slope rule applied to the j value rule.
The j derivative is the product of the two slope rules.
The scalar slope estimate and its derivative stability
suffice, without interchanging mixed partials.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι]
variable {h x : ι → ℝ} {i j : ι} {u v : ScalarMap ι}

variable {B Hmax : ℝ}

theorem mixed_chain (ne : i ≠ j) (h : ι → ℝ) (u : ScalarMap ι) :
    Partial i (V h i (V h j u)) (G h i (V h j u)) ∧
    Partial j (G h i (V h j u)) (G h i (G h j u)) :=
  ⟨self_V h i _,(self_V h j u).off_G ne.symm h⟩

theorem mixed_bound (m : Mesh h Hmax) (ne : i ≠ j) (hb : 0 ≤ B)
    (r : Regular u) (b : Order4 u B) :
    BoundedBy (G h i (G h j u) - PD j (PD i u)) (80*B*Hmax^2) := by
  have c := control_G (m.pos j) (r.four i i i j) hb (b i i i j)
  have s := estimate_G (m.pos i) ((r.one i).off_G ne h) ((r.two i i).off_G ne h)
    ((r.three i i i).off_G ne h) (by positivity) c
  have t := estimate_G (m.pos j) (r.two i j) (r.three i j j)
    (r.four i j j j) hb (b i j j j)
  apply pair_error s t
  linarith only [mul_le_mul_of_nonneg_left (m.sq i) hb,
    mul_le_mul_of_nonneg_left (m.sq j) hb]

#print axioms mixed_bound

end NonLocalLib.Application.S12.Interpolation
