module

public import NonLocalLib.Application.I6GradedRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trace accuracy and the number of cells in the tensor product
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


theorem rate_product (hY : 0 < Y) (hM : 0 < M) (s : ℝ) :
    rate Y s 1 M * rate Y s s M = rate Y (2*s) (1+s) M := by
  unfold rate
  rw [div_mul_div_comm,← Real.rpow_add hY,← Real.rpow_add (Nat.cast_pos.mpr hM),
    two_mul]

def countRate (Y t u N : ℝ) (n : ℕ) := Y^t * N^(-(u/((n:ℝ)+1)))

theorem by_count (hY : 0 < Y) (hM : 0 < M) {N Q : ℝ} {n : ℕ} (hN : 0 < N) (hq : 0 ≤ Q)
    (count : N ≤ (Q * M)^(n+1)) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    rate Y t u M ≤ Q^u * countRate Y t u N n := by
  have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  have h := Real.rpow_le_rpow (inv_nonneg.mpr hm.le)
    (NonLocalLib.Kernel.Grading.inverse_layers hm hN hq count) hu
  rw [Real.inv_rpow hm.le,Real.mul_rpow hq (Real.rpow_nonneg hN.le _),
    ← Real.rpow_mul hN.le,show -((n:ℝ)+1)⁻¹*u = -(u/((n:ℝ)+1)) by ring] at h
  rw [rate,div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hY.le _)).trans_eq (by
    unfold countRate
    ring)

theorem traceFactor_nonneg (s γ L c : ℝ) : 0 ≤ traceFactor s γ L c :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

include G

theorem trace_bound {R : ℝ} {x : H} (hx : B.sob (1-s) x R) :
    ‖D.J (D.J.adjoint x) - D.J (extension D.J V x)‖ ≤
      traceFactor s γ L B.c * rate Y (2*s) (1+s) M * R := by
  have h := Galerkin.trace_error D.J (projected V (D.J.adjoint x))
    (mul_nonneg (show 0 ≤ secondFactor s γ L from Real.sqrt_nonneg _)
      (rate_nonneg D.height M s s))
    ⟨_,extension_mem D.J V x,G.primal hx⟩
    (fun z => ⟨_,extension_mem D.J V z,G.dual z⟩)
  apply h.trans_eq
  rw [traceFactor,← rate_product D.height G.layers]
  ring

theorem trace_count {N Q R : ℝ} {n : ℕ} (hN : 0 < N) (hq : 0 ≤ Q)
    (count : N ≤ (Q * M)^(n+1)) {x : H} (hx : B.sob (1-s) x R) :
    ‖D.J (D.J.adjoint x) - D.J (extension D.J V x)‖ ≤
      (traceFactor s γ L B.c * Q^(1+s)) * countRate Y (2*s) (1+s) N n * R := by
  apply (G.trace_bound hx).trans
  rw [mul_assoc (traceFactor _ _ _ _) (Q^(1+s))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by_count D.height G.layers hN hq count (2*s) (by linarith [D.order.1] : 0 ≤ 1+s))
    (traceFactor_nonneg _ _ _ _)) hx.1

#print axioms trace_count

end Mesh

end NonLocalLib.Application.I6.Graded
