module

public import NonLocalLib.Application.C9ScaleInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Both graph maps have Lp bounds on the intersection with L²
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Scale
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


def Controlled (r : ℝ) (T : Field n →L[ℝ] Field n) : Prop := ∃ C, Bounded T r C

theorem Controlled.mem (h : Controlled r T) (hu : InP r U) : InP r (T U) := by
  obtain ⟨_,h⟩ := h
  exact (h U hu).1

theorem control_D (n : ℕ) [NeZero n] (hs : 0 < s) (hl : s < 1)
    (hr : 1 < r) (j : Fin n) : Controlled r (componentD s j) := by
  obtain ⟨C,hC,h⟩ := riesz_bound n hr
  refine ⟨C*2,?_⟩
  intro U hu
  have h1 := power_bound n (half_pos hs).le (by linarith) hr.le U hu
  obtain ⟨h2,h3⟩ := h j _ h1.1
  rw [fwd hs]
  refine ⟨h2.neg.ae_eq (Lp.coeFn_neg _).symm,?_⟩
  rw [size_congr _ (Lp.coeFn_neg _),size,eLpNorm_neg,mul_assoc]
  exact h3.trans (mul_le_mul_of_nonneg_left h1.2 hC.le)

theorem control_inverse (n : ℕ) [NeZero n] (hs : 0 < s) (hl : s < 1)
    (hr : 1 < r) (j : Fin n) : Controlled r (inverseD s j) := by
  obtain ⟨C,_,h⟩ := riesz_bound n hr
  refine ⟨2*C,?_⟩
  intro U hu
  have h1 := h j U hu
  obtain ⟨h2,h3⟩ := power_bound n (show 0 ≤ 1-s/2 by linarith) (by linarith) hr.le _ h1.1
  rw [inverseD,ContinuousLinearMap.comp_apply,mul_assoc]
  exact ⟨h2,h3.trans (mul_le_mul_of_nonneg_left h1.2 (by norm_num))⟩

#print axioms inverse
#print axioms control_D
#print axioms control_inverse

end NonLocalLib.Application.C9.Scale
