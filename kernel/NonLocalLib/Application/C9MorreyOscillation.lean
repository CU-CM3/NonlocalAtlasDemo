module

public import NonLocalLib.Application.C9MorreyTranslation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translation of the actual represented function
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Morrey
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c d C t r : ℝ}
local notation "X" => Space n

open C9.Embedding Scale Rotation
open Dirichlet hiding far
open C10.Inversion (area)
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


theorem difference (he : Represents s f u) (x y : X) :
    u x - u y = ∫ z, changeK s (x-y) z * f (x-z) := by
  obtain ⟨hi,hi'⟩ := he x
  obtain ⟨hj,hj'⟩ := he y
  let h := x-y
  have e : (fun z => raw s (z-h) * f (y-(z-h))) = fun z => raw s (z-h) * f (x-z) := by
    funext z
    rw [show y-(z-h) = x-z by unfold h;abel]
  have hk := hj.comp_sub_right h
  have hh : (∫ z, raw s (z-h) * f (x-z)) = u y := by
    rw [← e]
    exact (integral_sub_right_eq_self (fun z => raw s z * f (y-z)) h).trans hj'
  rw [e] at hk
  rw [← hi',← hh,← integral_sub hi hk]
  simp only [changeK,h,sub_mul]

theorem oscillation [NeZero n] (hc : r.HolderConjugate a)
    (hl : s < 1) (hsup : (n:ℝ) < s*r) (hf : InP r f) (he : Represents s f u)
    (x y : X) :
    ‖u x-u y‖ ≤ bound n s r a * ‖x-y‖^(s-n/r) * size r f := by
  by_cases h : x = y
  · subst y
    rw [sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg (bound_nn _ _ _ _) (by positivity)) (size_nn _ _)
  have hn : s < n := hl.trans_le (by exact_mod_cast (NeZero.one_le : 1 ≤ n))
  obtain ⟨hi,hb⟩ := envelope_norm hc hl hsup (sub_ne_zero.mpr h)
  have hm : AEStronglyMeasurable (changeK s (x-y)) volume := by
    apply Measurable.aestronglyMeasurable
    unfold changeK raw
    fun_prop
  have hj := hi.mono' hm (ae_of_all _ (envelope_bound hn (x-y)))
  have hk : size a (changeK s (x-y)) ≤ size a (envelope s (x-y)) :=
    ENNReal.toReal_mono hi.eLpNorm_ne_top (eLpNorm_mono_ae hm (ae_of_all _ fun z =>
      (envelope_bound hn (x-y) z).trans (le_abs_self _)))
  have hF := hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have eq : size r (fun z => f (x-z)) = size r f := congrArg ENNReal.toReal
    (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (Measure.measurePreserving_sub_left volume x))
  rw [difference he x y,Real.norm_eq_abs]
  exact (pair_bound hc.symm hj hF).trans
    (mul_le_mul (hk.trans hb) eq.le (size_nn _ _) ((size_nn _ _).trans hb))

theorem morrey_test [NeZero n] [Fact (1 ≤ ENNReal.ofReal r)]
    (hs : 0 < s) (hl : s < 1) (hr : 1 < r) (hsup : (n:ℝ) < s*r) :
    ∃ M : ℝ, 0 < M ∧ ∀ (u : X → ℝ) (V : LpV n r),
      ContDiff ℝ ∞ u → HasCompactSupport u → (V : X → X) =ᵐ[volume] C10.grad s u →
      ∀ x y, ‖u x-u y‖ ≤ M * ‖x-y‖^(s-n/r) * ‖V‖ := by
  obtain ⟨B,hB,h⟩ := represent_tests (n:=n) hs hl hr
  let A := bound n s r (r/(r-1))
  have hA : 0 ≤ A := bound_nn _ _ _ _
  refine ⟨A*B+1,by positivity,?_⟩
  intro u V hd hv he x y
  obtain ⟨f,_,hi,hb,hf⟩ := h u V hd hv he
  refine (oscillation (conj_ex hr) hl hsup hi hf x y).trans ?_
  have h1 := mul_le_mul_of_nonneg_left hb (show 0 ≤ A * ‖x-y‖^(s-n/r) by positivity)
  rw [← mul_assoc,mul_right_comm A _ B] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (by positivity)) (norm_nonneg _))

#print axioms morrey_test

end NonLocalLib.Application.C9.Morrey
