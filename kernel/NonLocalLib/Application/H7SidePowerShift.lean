module

public import NonLocalLib.Application.H7SideOverlap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sharp endpoint translation bound by cancellation of the two square tails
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
variable [CompleteSpace H] {t p q : ℝ}
variable {L : Direction i m} {Rgt : Direction i (LinearMap.id-m)} {c F : ℝ}
variable {n : X →ₗ[ℝ] X} {T : Direction i n} {P : Response a i V} {e k : H}
open Slide

namespace Power

def edgeFactor (p : ℝ) := Real.sqrt (2 / (2*p-1))

omit [CompleteSpace H] in
theorem mass_sq (Z : Power L e k p) : ‖k‖^2 = ∫ r in (0:ℝ)..1, kernel (2*p-1) r := by
  have he := Z.overlap 0 ⟨le_rfl,zero_le_one⟩
  simp only [L.S.zero,real_inner_self_eq_norm_sq,sub_zero] at he
  rw [he]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le zero_le_one]
  exact Eventually.of_forall fun r hr => le_antisymm (kernel_pair Z.range.2 hr.1 le_rfl).2
    (kernel_pair Z.range.2 hr.1 le_rfl).1

omit [CompleteSpace H] in
theorem power_shift (Z : Power L e k p) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖L.S.move t k-k‖ ≤ edgeFactor p * t^(p-1/2) := by
  have hq : 0 < 2*p-1 := by linarith [Z.order.1]
  have hs := intervalIntegral.integral_add_adjacent_intervals (kernel_int hq 0 t)
    (kernel_int hq t 1)
  rw [kernel_mass hq,← Z.mass_sq] at hs
  have he : (edgeFactor p * t^(p-1/2))^2 = 2 * (t^(2*p-1)/(2*p-1)) := by
    rw [mul_pow,edgeFactor,Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast ht.1]
    rw [show (p-1/2)*((2:ℕ):ℝ) = 2*p-1 by push_cast; ring]
    ring
  have ht₀ := ht.1
  apply le_of_sq_le_sq _ (by unfold edgeFactor; positivity)
  rw [he,norm_sub_sq_real,Z.overlap _ ht]
  linarith only [hs,lower Z.order ht,pow_le_pow_left₀
    (norm_nonneg _) (L.S.short _ ht.1 k) 2]

#print axioms power_shift
end Power

end NonLocalLib.Application.H7.OneSided
