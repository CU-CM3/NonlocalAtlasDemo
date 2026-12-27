module

public import NonLocalLib.Application.H7SideWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two improvements of the error estimate using the commutator
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
    {B R W h β δ s α : ℝ} {m : X →ₗ[ℝ] X}
variable {P : Response a i V} {D : Response a.flip i V} {C : ℝ}

def improve (B R W C : ℝ) := 2*B*(B^2*R)*((1+B^2)*W+C)

theorem upgrade (K : Bounds a i B) (L : Accuracy P m R W)
    (J : Accuracy D (LinearMap.id-m) R W) (hm : Commutator a i m B)
    (hr : 0 ≤ R) (hw : 0 ≤ W) (hc : 0 ≤ C) (E : Estimate P C) :
    Estimate P (improve B R W C) := by
  have hb := K.nonneg
  intro f
  apply inner_estimate (by unfold improve; positivity)
  intro g
  apply (split_bound K L J hm hw f g).trans
  calc
    _ ≤ B * ((1+B^2)*W*‖f‖) * (B^2*R*‖g‖) + B * (B^2*R*‖f‖) * ((1+B^2)*W*‖g‖) +
        B * (C*‖f‖ * (B^2*R*‖g‖) + (B^2*R*‖f‖) * (C*‖g‖)) := by
        have h₁ := P.energy K L f
        have h₂ := D.energy K.flip J g
        have h₃ := E f
        have h₄ := E.dual hc D g
        gcongr
    _ = _ := by unfold improve; ring

theorem twice (K : Bounds a i B) (L : Accuracy P m R W)
    (J : Accuracy D (LinearMap.id-m) R W) (hm : Commutator a i m B)
    (hr : 0 ≤ R) (hw : 0 ≤ W) :
    Estimate P (improve B R W (improve B R W (B*(B^2*R)^2))) := by
  have hb := K.nonneg
  apply upgrade K L J hm hr hw (by unfold improve; positivity)
  exact upgrade K L J hm hr hw (by positivity) (basic K L J)

end NonLocalLib.Application.H7.OneSided
