module

public import NonLocalLib.Application.H7SidePowers
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrating one-sided translations against a singular power

The translation is killed at the endpoint of the unit interval. The potential omits
1 / Γ(p), so its L² bound has the simple constant 1 / p. The direction can be reversed.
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
variable {t p q : ℝ}

structure Slide (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  move : ℝ → H →L[ℝ] H
  zero : ∀ u, move 0 u = u
  vanish : ∀ t, 1 ≤ t → ∀ u, move t u = 0
  add : ∀ t r, 0 ≤ t → 0 ≤ r → ∀ u, move t (move r u) = move (t+r) u
  cont : ∀ u, Continuous (fun t => move t u)
  short : ∀ t, 0 ≤ t → ∀ u, ‖move t u‖ ≤ ‖u‖

namespace Slide
variable (S : Slide H)

def kernel (p : ℝ) (t : ℝ) := t^(p-1)

theorem kernel_int (hp : 0 < p) (u v : ℝ) :
    IntervalIntegrable (kernel p) volume u v :=
  intervalIntegral.intervalIntegrable_rpow' (by linarith)

theorem kernel_mass (hp : 0 < p) (t : ℝ) : (∫ r in (0:ℝ)..t, kernel p r) = t^p/p := by
  unfold kernel
  rw [integral_rpow (Or.inl (by linarith)),sub_add_cancel,Real.zero_rpow hp.ne',sub_zero]

def field (p : ℝ) (u : H) (t : ℝ) := kernel p t • S.move t u

def potential (p : ℝ) (u : H) := ∫ r in (0:ℝ)..1, S.field p u r

theorem field_int (hp : 0 < p) (u : H) (a b : ℝ) :
    IntervalIntegrable (S.field p u) volume a b :=
  (kernel_int hp a b).smul_continuousOn (S.cont u).continuousOn

theorem field_bound (hp : 0 < p) (ht : 0 ≤ t) (u : H) :
    ‖∫ r in (0:ℝ)..t, S.field p u r‖ ≤ t^p/p * ‖u‖ := by
  rw [← kernel_mass hp,← intervalIntegral.integral_mul_const]
  apply intervalIntegral.norm_integral_le_of_norm_le ht _
    ((kernel_int hp 0 t).mul_const _)
  apply Eventually.of_forall
  intro r hr
  have hk : 0 ≤ kernel p r := Real.rpow_nonneg hr.1.le _
  rw [field,norm_smul,Real.norm_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left (S.short r hr.1.le u) hk

theorem potential_bound (hp : 0 < p) (u : H) :
    ‖S.potential p u‖ ≤ 1/p * ‖u‖ := by
  simpa only [potential,Real.one_rpow] using S.field_bound hp zero_le_one u

end Slide

end NonLocalLib.Application.H7.OneSided
