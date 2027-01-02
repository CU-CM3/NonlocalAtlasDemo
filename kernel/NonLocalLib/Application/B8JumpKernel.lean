module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import NonLocalLib.Kernel.JumpFormSupport
public import NonLocalLib.Kernel.JumpFormClosure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# B8 · the symmetric intensity and its half in the tested equation
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.B8.Jump

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm

variable {l r x y α c T : ℝ}

def coeff (α : ℝ) := α/(4*Real.Gamma (1-α))

def kernel (α c : ℝ) (z : ℝ × ℝ) := c*|z.1-z.2|^(-α-1)

def intensity (α : ℝ) (s : ℝ) :=
  (1/2:ℝ) * (α/Real.Gamma (1-α)) * |s|^(-α-1)

theorem positive (ha : 0 < α) (ha' : α < 1) : 0 < coeff α := by
  have h := Real.Gamma_pos_of_pos (sub_pos.mpr ha')
  unfold coeff
  positivity

theorem half (α x y : ℝ) : kernel α (coeff α) (x,y) = intensity α (x-y)/2 := by
  unfold kernel coeff intensity
  dsimp
  ring

theorem measurable (α c : ℝ) : Measurable (kernel α c) := by
  unfold kernel
  fun_prop

theorem nonneg (α : ℝ) (hc : 0 < c) (z : ℝ × ℝ) : 0 ≤ kernel α c z :=
  mul_nonneg hc.le (Real.rpow_nonneg (abs_nonneg _) _)

theorem swap (α c : ℝ) (z : ℝ × ℝ) : kernel α c z.swap = kernel α c z := by
  simp [kernel,abs_sub_comm z.2 z.1]

def step (l r : ℝ) := (Ioo l r).indicator (fun _ => (1:ℝ))

def oneWay (l r α c : ℝ) (z : ℝ × ℝ) :=
  if z.1 ∈ Ioo l r then (if z.2 ∈ Ioo l r then 0 else kernel α c z) else 0

theorem split (l r α c : ℝ) :
    integrand (kernel α c) (step l r) = fun z => oneWay l r α c z + oneWay l r α c z.swap := by
  funext z
  rw [integrand,step,oneWay,oneWay,swap]
  by_cases hx : z.1 ∈ Ioo l r <;> by_cases hy : z.2 ∈ Ioo l r <;>
    simp [hx,hy,indicator]

end NonLocalLib.Application.B8.Jump
