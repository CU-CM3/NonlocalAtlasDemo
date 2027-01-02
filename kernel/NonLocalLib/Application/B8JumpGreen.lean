module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import NonLocalLib.Kernel.JumpFormSupport
public import NonLocalLib.Kernel.JumpFormClosure
public import NonLocalLib.Application.B8JumpKernel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# B8 · Testing the displayed Marchaud differences
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.B8.Jump

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm

variable {l r x y α c T : ℝ}

def row (α : ℝ) (u : ℝ → ℝ) (x y : ℝ) :=
  (u x-u y) * (α/Real.Gamma (1-α)) * |x-y|^(-α-1)

def marchaud (α : ℝ) (u : ℝ → ℝ) (x : ℝ) :=
  ((∫ y in Iio x, row α u x y) + ∫ y in Ioi x, row α u x y)/2

def tested (α : ℝ) (u v : ℝ → ℝ) (z : ℝ × ℝ) :=
  v z.1 * (row α u z.1 z.2/2)

theorem signs (α : ℝ) (u : ℝ → ℝ) (x y : ℝ) :
    (u y-u x)*intensity α (y-x) = -(row α u x y/2) := by
  rw [intensity,abs_sub_comm,row]
  ring

theorem symmetrize (α : ℝ) (u v : ℝ → ℝ) (z : ℝ × ℝ) :
    product (kernel α (coeff α)) u v z =
      (tested α u v z + tested α u v z.swap)/2 := by
  rcases z with ⟨x,y⟩
  rw [product,half]
  simp only [tested,row,Prod.swap_prod_mk,intensity,abs_sub_comm y x]
  ring

theorem halves {u v : ℝ → ℝ} (hi : Integrable (fun y => tested α u v (x,y))) :
    v x * marchaud α u x = ∫ y, tested α u v (x,y) := by
  have he := integral_add_compl (measurableSet_Iio (a := x)) hi
  rw [compl_Iio,integral_Ici_eq_integral_Ioi] at he
  rw [← he]
  simp only [tested,integral_const_mul,integral_div,marchaud]
  ring

/-- The weak sign of the sum on p. 351 follows from the two p. 349
definitions whenever the tested integrand is absolutely integrable. -/
theorem green {u v : ℝ → ℝ}
    (hi : Integrable (tested α u v) (volume.prod volume)) :
    (∫ x, v x * marchaud α u x) =
      ∫ z, product (kernel α (coeff α)) u v z ∂volume.prod volume := by
  have he : (∫ x, v x * marchaud α u x) =
      ∫ z, tested α u v z ∂volume.prod volume := by
    rw [integral_prod _ hi]
    exact integral_congr_ae (hi.prod_right_ae.mono fun _ h => halves h)
  have hj : Integrable (fun z => tested α u v z.swap) (volume.prod volume) := hi.swap
  simp_rw [symmetrize,he]
  rw [integral_div,integral_add hi hj,integral_prod_swap]
  ring

#print axioms green

end NonLocalLib.Application.B8.Jump
