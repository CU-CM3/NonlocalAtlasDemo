module

public import NonLocalLib.Application.P9Bond
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology NonLocalLib.Kernel.SecondOrder
open scoped ENNReal RealInnerProductSpace

namespace NonLocalLib.Application.P9.Linear

/-!
# P9 · Well-posedness with the coefficient in (2.13) at unit density
-/

variable {d : ℕ} [NeZero d] {Ω : Set (V d)} {T : ℝ} (K : Kernel d)

/-- Surface factor obtained by polar coordinates. -/
def sigma (d : ℕ) := (d : ℝ) * volume.real (Metric.ball (0 : V d) 1)

/-- The radial absolute moment. The influence is zero from δ on. -/
def moment (K : Kernel d) := ∫ r in Ioi (0 : ℝ), |K.modulus r| * r ^ (d+1)

theorem radial : K.mass = moment K * sigma d := by
  have h := integral_fun_norm_addHaar (volume : Measure (V d))
    (fun r : ℝ => |K.modulus r| * r ^ 2)
  have e : Module.finrank ℝ (V d) = d := by simp [V]
  rw [e, nsmul_eq_mul, smul_eq_mul, ← mul_assoc] at h
  unfold sigma moment
  rw [mul_comm]
  refine h.trans (congrArg ((d : ℝ) * volume.real (Metric.ball (0 : V d) 1) * ·) ?_)
  apply integral_congr_ae
  refine .of_forall fun r => ?_
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  change r ^ (d - 1) • (|K.modulus r| * r ^ 2) = |K.modulus r| * r ^ (d+1)
  rw [smul_eq_mul, show d+1 = (d-1)+2 by omega, pow_add]
  ring

-- claim: P9-t2-2@2
/-- Theorem 2.2 with unit density. Construct the rank-one integral
operator on L∞ and prove the estimate with the hyperbolic
constant in (2.13) for the maximum C¹ norm. -/
theorem boundedData [IsFiniteMeasure (volume.restrict Ω)] (x y : Field ∞ Ω)
    {b : ℝ → Field ∞ Ω} (hT : 0 ≤ T) (hb : IntervalIntegrable b volume 0 T) :
    ∃ A : Field ∞ Ω →L[ℝ] Field ∞ Ω,
      (∀ u, ⇑(A u) =ᵐ[volume.restrict Ω] K.act Ω u) ∧
      ‖A‖ ≤ 2 * moment K * sigma d ∧ Sharp A x y b (2 * moment K * sigma d) T := by
  obtain ⟨A,hA,act⟩ := K.assemble (Ω := Ω) K.infinity
  rw [radial, ← mul_assoc] at hA
  exact ⟨A, act, hA, sharp hA x y hT hb⟩

#print axioms boundedData

-- claim: P9-t2-4@2
/-- Theorem 2.4 with unit density. Construct the rank-one integral
operator on L² and prove the estimate with the hyperbolic
constant in (2.13) for the maximum C¹ norm. -/
theorem squareData (x y : Field 2 Ω)
    {b : ℝ → Field 2 Ω} (hT : 0 ≤ T) (hb : IntervalIntegrable b volume 0 T) :
    ∃ A : Field 2 Ω →L[ℝ] Field 2 Ω,
      (∀ u, ⇑(A u) =ᵐ[volume.restrict Ω] K.act Ω u) ∧
      ‖A‖ ≤ 2 * moment K * sigma d ∧ Sharp A x y b (2 * moment K * sigma d) T := by
  obtain ⟨A,hA,act⟩ := K.assemble (Ω := Ω) K.square
  rw [radial, ← mul_assoc] at hA
  exact ⟨A, act, hA, sharp hA x y hT hb⟩

#print axioms squareData

end NonLocalLib.Application.P9.Linear

end
