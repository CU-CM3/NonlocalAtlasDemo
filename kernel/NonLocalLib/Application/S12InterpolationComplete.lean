module

public import NonLocalLib.Application.S12InterpolationNorm
public import NonLocalLib.Application.S12InterpolationSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Synchronized convergence for the published RK shape

Leng, Tian, Trask and Foster, arXiv:2001.00649v2 (2020),
Lemma 4.6 on p. 16, Cartesian lattice (23) and cubic
tensor factors (24)–(25) on pp. 10–11. The seminorms
are actual suprema of the indicated partial derivatives.
The data are C⁴ and the three right-hand seminorms are
finite. No Taylor estimates, knot matching, or interpolation
error estimates are assumptions.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι]
variable {h x : ι → ℝ} {i j : ι} {u v : ScalarMap ι}

variable [Fintype ι] [Nonempty ι] {Hmax : ℝ}

-- claim: S12-L4.6@1
/-- Lemma 4.6 for the all-lattice interpolant. Here Hmax
can be any common upper bound for the positive side lengths.
Thus the result includes h = hmax ĥ without using a lower
bound on the aspect ratio. The dimension-only constant
80 + 4d works for values, all first partials and all ordered
pairs of second partials, including mixed derivatives. -/
theorem synchronized_RK (m : Mesh h Hmax) (c : ContDiff ℝ 4 u)
    (b₂ : BddAbove (magnitudes (family2 u)))
    (b₃ : BddAbove (magnitudes (family3 u)))
    (b₄ : BddAbove (magnitudes (family4 u))) :
    let C : ℝ := 80 + 4*Fintype.card ι
    supAbs (RK h u - u) ≤ C * supAbs (family2 u) * Hmax^2 ∧
    (∀ i, supAbs (PD i (RK h u - u)) ≤ C * supAbs (family3 u) * Hmax^2) ∧
    (∀ i j, supAbs (PD j (PD i (RK h u - u))) ≤ C * supAbs (family4 u) * Hmax^2) := by
  have d : (axes ι).Nodup := Finset.nodup_toList _
  have a : ∀ i, i ∈ axes ι := by simp [axes]
  have r := smooth c
  have dim : constant (axes ι) = 80 + 4*Fintype.card ι := by
    simp [constant,axes]
  dsimp only
  rw [← tensor_RK m.pos,← dim]
  exact ⟨(tensor_value m r (majorant_nonneg b₂) (majorant2 b₂) (axes ι)).sup,
    fun i => (tensor_gradient m r (majorant_nonneg b₃) (majorant3 b₃) d (a i)).sup,
    fun i j => (tensor_second m r (majorant_nonneg b₄) (majorant4 b₄) d (a i) (a j)).sup⟩

#print axioms synchronized_RK

end NonLocalLib.Application.S12.Interpolation
