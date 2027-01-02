module

public import NonLocalLib.Application.A7BallWeights
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Radial and angular terms of the quartic kernel
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

def raw (a : ℝ) (x y : Space) := p a (q (x-y))
def K (a : ℝ) (f : Space → ℝ) (x : Space) := ∫ y, raw a x y * f y ∂μ
def squarePart (x y : Space) := ⟪x,y⟫^2
def linearPart (a : ℝ) (x y : Space) := (h a x + h a y) * ⟪x,y⟫
def angularPart (a : ℝ) (x y : Space) := 4*squarePart x y + linearPart a x y

@[fun_prop] theorem raw_cont (a : ℝ) : Continuous (Function.uncurry (raw a)) := by
  unfold Function.uncurry raw p
  fun_prop

@[fun_prop] theorem raw_row (a : ℝ) (x : Space) : Continuous (raw a x) := by
  unfold raw p
  fun_prop

theorem raw_symm (a : ℝ) (x y : Space) : raw a x y = raw a y x := by
  unfold raw q
  rw [norm_sub_rev x y]

theorem polynomial (a : ℝ) (x y : Space) :
    raw a x y = p a (q x) + D a y + (2*q x-2)*q y + angularPart a x y := by
  unfold raw p D angularPart linearPart squarePart h q
  rw [norm_sub_sq_real]
  ring

variable {f : Space → ℝ}

theorem decompose (a : ℝ) (hf : Integrable f μ) (x : Space) :
    K a f x = p a (q x)*(∫ y, f y ∂μ) + (∫ y, D a y * f y ∂μ) +
      (2*q x-2)*(∫ y, q y * f y ∂μ) + 4*(∫ y, ⟪x,y⟫^2 * f y ∂μ) +
      ∫ y, linearPart a x y * f y ∂μ := by
  have hc : Continuous (fun _ : Space => p a (q x)) := continuous_const
  have hb : Continuous (fun y => (2*q x-2)*q y) := continuous_const.mul q_cont
  have hs : Continuous (fun y => 4*⟪x,y⟫^2) := by fun_prop
  have hl : Continuous (linearPart a x) := by unfold linearPart; fun_prop
  have hu : Continuous (fun y => p a (q x) + D a y) := hc.add (D_cont a)
  have hv : Continuous (fun y => p a (q x) + D a y + (2*q x-2)*q y) := hu.add hb
  have hw : Continuous (fun y => 4*⟪x,y⟫^2 + linearPart a x y) := hs.add hl
  unfold K
  simp_rw [polynomial,angularPart,squarePart]
  rw [int_add hf hv hw,
    int_add hf hu hb,int_add hf hc (D_cont a),int_add hf hs hl,
    int_factor,int_factor,integral_const_mul]
  ring

end NonLocalLib.Application.A7.Threshold
