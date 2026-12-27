module

public import NonLocalLib.Application.H7SideBootstrap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balancing the weighted and unweighted endpoint approximation scales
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

def initial (B K : ℝ) := B*(B^2*K)^2

def cost (B K : ℝ) := improve B K K (improve B K K (initial B K))

theorem balance {r w K : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ K) (hr : r ∈ Icc (0:ℝ) 1)
    (hw : 0 ≤ w) (h : r^3 ≤ w) :
    improve B (K*r) (K*w) (improve B (K*r) (K*w) (initial B (K*r))) ≤ cost B K * (r*w) := by
  have hr₀ := hr.1
  have hi : improve B (K*r) (K*w) (initial B (K*r)) ≤ improve B K K (initial B K)*w := by
    calc
      _ = 2*B*(B^2*K)*((1+B^2)*K*(r*w) + initial B K * r^3) := by
        unfold improve initial
        ring
      _ ≤ 2*B*(B^2*K)*((1+B^2)*K*w + initial B K * w) := by
        have h₁ := mul_le_of_le_one_left hw hr.2
        have : 0 ≤ initial B K := by unfold initial; positivity
        gcongr
      _ = _ := by unfold improve; ring
  apply le_trans (b:=improve B (K*r) (K*w) (improve B K K (initial B K)*w))
  · unfold improve at *
    exact mul_le_mul_of_nonneg_left (add_le_add_right hi _) (by positivity)
  unfold cost improve
  exact le_of_eq (by ring)

theorem balanced {r w K : ℝ} (J : Bounds a i B) (L : Accuracy P m (K*r) (K*w))
    (L' : Accuracy D (LinearMap.id-m) (K*r) (K*w)) (hm : Commutator a i m B)
    (hk : 0 ≤ K) (hr : r ∈ Icc (0:ℝ) 1) (hw : 0 ≤ w) (h : r^3 ≤ w) :
    Estimate P (cost B K * (r*w)) :=
  (twice J L L' hm (mul_nonneg hk hr.1) (mul_nonneg hk hw)).weaken
    (balance J.nonneg hk hr hw h)

end NonLocalLib.Application.H7.OneSided
