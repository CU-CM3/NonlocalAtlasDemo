module

public import NonLocalLib.Application.I6FifthRounded
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identifying the gradient of the rounded maximum
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ} {ε : ℝ}

structure First (d : ℕ) where
  u : Plane d → ℝ
  grad : Plane d → Plane d
  derivative : ∀ x, HasFDerivAt u (innerSL ℝ (grad x)) x
  cgrad : Continuous grad

namespace First
variable (f g : First d)

theorem cont : Continuous f.u :=
  continuous_iff_continuousAt.mpr fun x => (f.derivative x).continuousAt

def lift (f : Field d) : First d := ⟨f.u,f.grad,f.first,f.cgrad⟩

theorem rounded_derivative (he : 0 < ε) (x : Plane d) :
    HasFDerivAt (fun y => rounded ε (f.u y) (g.u y))
      (tilt ε (f.u x) (g.u x) • (innerSL ℝ (f.grad x) - innerSL ℝ (g.grad x))) x := by
  have hp : ((f.u-g.u) x)^2 + ε^2 ≠ 0 := by positivity
  have hh := ((((f.derivative x).sub (g.derivative x)).pow 2).add_const (ε^2)).sqrt hp
  convert hh using 1
  · rfl
  rw [smul_smul]
  congr 1
  simp only [tilt,rounded,Pi.sub_apply,Nat.reduceSub,pow_one,two_smul]
  ring

theorem larger_derivative (he : 0 < ε) (x : Plane d) :
    HasFDerivAt (fun y => larger ε (f.u y) (g.u y))
      (innerSL ℝ (blend (tilt ε (f.u x) (g.u x)) (f.grad x) (g.grad x))) x := by
  have hh := ((((f.derivative x).add (g.derivative x)).add
    (f.rounded_derivative g he x)).sub_const ε).const_smul (1/2:ℝ)
  convert hh using 1
  · funext y
    simp only [larger,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [blend,map_add,map_smul,map_smul]
  module

def join (he : 0 < ε) : First d where
  u x := larger ε (f.u x) (g.u x)
  grad x := blend (tilt ε (f.u x) (g.u x)) (f.grad x) (g.grad x)
  derivative := f.larger_derivative g he
  cgrad := by
    have hc : Continuous (fun x => tilt ε (f.u x) (g.u x)) :=
      (f.cont.sub g.cont).div (((f.cont.sub g.cont).pow 2).add continuous_const).sqrt
        (fun x => (rounded_pos he _ _).ne')
    exact (((continuous_const.add hc).div_const _).smul f.cgrad).add
      (((continuous_const.sub hc).div_const _).smul g.cgrad)

#print axioms join

end First

end NonLocalLib.Application.I6.Graded.Fifth
