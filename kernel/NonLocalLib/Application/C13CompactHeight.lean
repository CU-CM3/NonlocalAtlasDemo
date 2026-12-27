module

public import NonLocalLib.Application.C13CompactAbove
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recover a uniform bound from the oscillation and a global moment
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C13.Compact
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open NonLocalLib.Kernel
open C9 C9.Scale C9.Dirichlet C9.Rotation C9.Embedding
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ} {s t r p q a b c C ε δ B R : ℝ}
local notation "X" => Space n
variable {u v f k : Space n → ℝ} {Ω S : Set (Space n)} {F : ℕ → Space n → ℝ}

def massBall (n : ℕ) (R : ℝ) := volume.real (ball (0 : Space n) R)

theorem mass_pos (n : ℕ) (hR : 0 < R) : 0 < massBall n R :=
  ENNReal.toReal_pos (measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne

theorem height (hp : 0 < p) (hR : 0 < R) (ha : 0 < a) (hC : 0 ≤ C) (hf : InP p f)
    (hv : v =ᵐ[volume] f) (hb : ∀ x y, ‖v x - v y‖ ≤ C * ‖x-y‖^a) (x : X) :
    ‖v x‖ ≤ C*R^a + (moment p f / massBall n R)^p⁻¹ := by
  have hM := mass_pos n hR
  have hz := moment_nn p f
  rw [add_comm,← sub_le_iff_le_add]
  by_cases h : ‖v x‖ - C*R^a ≤ 0
  · exact h.trans (by positivity)
  have ht := (not_le.mp h).le
  have b : ∀ᵐ y ∂volume.restrict (ball x R), (‖v x‖-C*R^a)^p ≤ ‖f y‖^p := by
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae hv] with y hy he
    have r : ‖x-y‖ < R := by rwa [← dist_eq_norm,dist_comm,← mem_ball]
    apply Real.rpow_le_rpow ht _ hp.le
    rw [← he]
    linarith only [norm_sub_norm_le (v x) (v y),hb x y,
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) r.le ha.le) hC]
  have i := (mem_iff hp hf.aestronglyMeasurable).mp hf
  have u := (integral_mono_ae (integrableOn_const measure_ball_lt_top.ne) i.integrableOn b).trans
    (setIntegral_le_integral i (ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg _) _))
  rw [setIntegral_const,smul_eq_mul,measureReal_def,Measure.addHaar_ball_center] at u
  have hh : (‖v x‖ - C*R^a)^p ≤ moment p f / massBall n R :=
    (le_div_iff₀ hM).mpr (by rw [mul_comm];exact u)
  exact (Real.rpow_rpow_inv ht hp.ne').symm.le.trans
    (Real.rpow_le_rpow (by positivity) hh (by positivity))

end NonLocalLib.Application.C13.Compact
