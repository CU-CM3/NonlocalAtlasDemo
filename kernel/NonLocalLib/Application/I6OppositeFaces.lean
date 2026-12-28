module

public import NonLocalLib.Application.I6FifthScalarBox
public import NonLocalLib.Kernel.BoxFlux
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Opposite faces

Express the geometric box by its endpoint vectors. A single component may have nonzero tangential traces.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open Metric NonLocalLib.Kernel BoxFlux
open H7Continue Reference
open scoped NNReal ContDiff

variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

namespace Axes
variable (E : Axes d)

def leftEnd : Plane d := WithLp.toLp 2 fun i => E.shift i / E.freq i
def rightEnd : Plane d := WithLp.toLp 2 fun i => (Real.pi + E.shift i) / E.freq i

theorem interval (i : Fin d) : E.leftEnd i ≤ E.rightEnd i :=
  div_le_div_of_nonneg_right (le_add_of_nonneg_left Real.pi_pos.le) (E.pos i).le

theorem coord (i : Fin d) (x : Plane d) :
    E.angle i x = E.freq i * x i - E.shift i := by
  simp [angle,frame,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]

theorem window (hx : E.region T) : body T = side E.leftEnd E.rightEnd := by
  rw [hx]
  ext x
  apply forall_congr'
  intro i
  change E.angle i x ∈ Icc (0:ℝ) Real.pi ↔
    E.shift i/E.freq i ≤ x i ∧ x i ≤ (Real.pi + E.shift i)/E.freq i
  rw [coord,mem_Icc,div_le_iff₀ (E.pos i),le_div_iff₀ (E.pos i),mul_comm (E.freq i),
    sub_nonneg,sub_le_iff_le_add]

def faceZero (i : Fin d) (f : Plane d → ℝ) :=
  ∀ x : Plane d, E.angle i x = 0 ∨ E.angle i x = Real.pi → f x = 0

theorem vanish_integral (hx : E.region T) (i : Fin d) {f : Plane d → ℝ}
    (hf : ContDiff ℝ 1 f) (hz : E.faceZero i f) :
    (∫ x, BoxFlux.deriv i f x ∂baseVol T) = 0 := by
  rw [baseVol,E.window hx]
  apply BoxFlux.zero E.interval i hf
  intro x he
  apply hz
  rw [coord,mul_comm]
  rcases he with e|e
  · rw [e]
    left
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (E.pos i).ne')
  rw [e]
  right
  exact sub_eq_iff_eq_add.mpr (div_mul_cancel₀ _ (E.pos i).ne')

#print axioms vanish_integral

end Axes

end NonLocalLib.Application.I6.Graded.Fifth
