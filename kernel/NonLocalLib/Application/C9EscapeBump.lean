module

public import NonLocalLib.Application.C9ScaleIdentification
public import NonLocalLib.Application.C9EmbeddingRadial
public import NonLocalLib.Application.C10Blowup
public import NonLocalLib.Application.C9DirichletTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import NonLocalLib.Application.C9EscapeLoad
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · A positive test away from the excluded ball
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.C9.Escape

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open NonLocalLib.Application.C10 (grad normalization)
open NonLocalLib.Application.C10.Compact (Khomogeneous)
open scoped ContDiff
open Scale

variable {n : ℕ} {s p q a b r : ℝ}
local notation "X" => Space n
variable {f : Space n → ℝ}

def Smooth (f : X → ℝ) :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ exterior n

theorem Smooth.out (hf : Smooth f) (x : X) (h : f x ≠ 0) : 1 < ‖x‖ :=
  hf.2.2 (subset_tsupport f h)

theorem base [NeZero n] (s q : ℝ) :
    ∃ f : X → ℝ, Smooth f ∧ 0 < ∫ x, load s q x * f x := by
  let a : X := (3:ℝ) • EuclideanSpace.basisFun (Fin n) ℝ 0
  have ha : ‖a‖ = 3 := by simp [a,norm_smul]
  let χ : ContDiffBump a := ⟨1/2,1,by norm_num,by norm_num⟩
  have hs : Smooth (χ : X → ℝ) := by
    refine ⟨χ.contDiff,χ.hasCompactSupport,?_⟩
    rw [χ.tsupport_eq]
    intro x hx
    have h : dist x a ≤ 1 := hx
    change 1 < ‖x‖
    rw [dist_eq_norm] at h
    linarith only [h,ha,norm_sub_le x (x-a),show ‖x-(x-a)‖ = ‖a‖ by rw [sub_sub_cancel]]
  let w := fun x : X => (max 1 ‖x‖)^(exponent n s q)
  have hw : Continuous w := by
    unfold w
    exact (continuous_const.max continuous_norm).rpow_const (fun x => .inl
      (by positivity : max (1:ℝ) ‖x‖ ≠ 0))
  have he : (fun x => load s q x * χ x) = w * (χ : X → ℝ) := by
    funext x
    by_cases hx : χ x = 0
    · simp [hx]
    have h := hs.out x hx
    simp [w,load,h,max_eq_right h.le]
  refine ⟨χ,hs,?_⟩
  rw [he]
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := a)
    (hw.mul χ.continuous) χ.hasCompactSupport.mul_left
  · intro x
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) χ.nonneg
  · rw [Pi.mul_apply,χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le),mul_one]
    unfold w
    positivity

end NonLocalLib.Application.C9.Escape
