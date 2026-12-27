module

public import NonLocalLib.Application.I6GradedMesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy rates for primal and dual right-hand sides
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}
variable {M k : ℕ} {γ : ℝ}
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {B : Base H F}

open NonLocalLib.Kernel.Energy
variable [CompleteSpace H] [CompleteSpace F] [CompleteSpace E]
    {U : Submodule ℝ F} [U.HasOrthogonalProjection] {V : Submodule ℝ E}
    [V.HasOrthogonalProjection] {L : ℝ} {D : Slab B E s Y}

namespace Mesh
variable (G : Mesh D U V γ M L)


def rate (Y s t : ℝ) (M : ℕ) := Y^s / (M:ℝ)^t

def firstFactor (s γ L c : ℝ) := Real.sqrt (2 * primalFactor s γ (L^2) c)

def secondFactor (s γ L : ℝ) := Real.sqrt (2 * dualFactor s γ (L^2))

def traceFactor (s γ L c : ℝ) := firstFactor s γ L c * secondFactor s γ L

theorem rate_sq (hY : 0 < Y) (M : ℕ) (s t : ℝ) :
    rate Y s t M ^ 2 = Y^(2*s)/((M:ℝ)^2)^t := by
  unfold rate
  rw [div_pow,← Real.rpow_mul_natCast hY.le, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    ← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
  push_cast
  rw [mul_comm (2:ℝ) s,mul_comm (2:ℝ) t]

theorem rate_nonneg (hY : 0 < Y) (M : ℕ) (s t : ℝ) :
    0 ≤ rate Y s t M := by unfold rate; positivity

include G

theorem abstract_rate {r t C R : ℝ} {x : H} (hx : B.sob r x R) (hc : 0 ≤ C)
    (cost : ∀ i, fullCost s (B.e i) Y γ (L^2) M (test s (B.e i) Y γ M) ≤
      C * (Y^(2*s)/((M:ℝ)^2)^t) * (B.e i)^r) :
    ‖D.J.adjoint x - extension D.J V x‖ ≤
      Real.sqrt (2*C) * rate Y s t M * R := by
  have hp := D.height
  have hm := hx.1
  have h := G.error_sq hx (by positivity : 0 ≤ C * (Y^(2*s)/((M:ℝ)^2)^t)) cost
  have hz : 0 ≤ Real.sqrt (2*C) * rate Y s t M * R :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (rate_nonneg hp _ _ _)) hm
  apply le_of_sq_le_sq _ hz
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),rate_sq hp]
  exact h.trans_eq (by ring)

theorem primal {R : ℝ} {x : H} (hx : B.sob (1-s) x R) :
    ‖D.J.adjoint x - extension D.J V x‖ ≤ firstFactor s γ L B.c * rate Y s 1 M * R := by
  apply G.abstract_rate hx (primalFactor_pos D.order G.grade (sq_nonneg _) B.pos).le
  intro i
  rw [Real.rpow_one]
  exact primal_mode D.order B.pos (B.low i) G.height G.grade G.layers (sq_nonneg _)

theorem dual (x : H) :
    ‖D.J.adjoint x - extension D.J V x‖ ≤ secondFactor s γ L * rate Y s s M * ‖x‖ := by
  apply G.abstract_rate (B.at_zero x) (dualFactor_pos D.order G.grade (sq_nonneg _)).le
  intro i
  rw [Real.rpow_zero,mul_one]
  exact dual_mode D.order (B.e_pos i) G.height G.grade G.layers (sq_nonneg _)

end Mesh

end NonLocalLib.Application.I6.Graded
