module

public import NonLocalLib.Application.C9EmbeddingSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Only the large part of the source can reach the output threshold
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Embedding
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Scale Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


def threshold (n : ℕ) (s a : ℝ) := headMass n s + tailMass n s a + 1

theorem head_nn (n : ℕ) (hs : 0 < s) : 0 ≤ headMass n s := by
  unfold headMass area
  positivity

theorem threshold_pos (n : ℕ) (hs : 0 < s) (a : ℝ) : 0 < threshold n s a := by
  unfold threshold headMass tailMass area
  positivity

theorem size_shift (hi : InP r f) (x : X) :
    InP r (fun y => ‖f (x-y)‖) ∧ size r (fun y => ‖f (x-y)‖) = size r f := by
  have h := Measure.measurePreserving_sub_left volume x
  refine ⟨hi.norm.comp_measurePreserving h,?_⟩
  have he := eLpNorm_comp_measurePreserving (p:=ENNReal.ofReal r) hi.norm.aestronglyMeasurable h
  rw [eLpNorm_norm] at he
  · exact congrArg ENNReal.toReal he
  exact hi.aestronglyMeasurable

variable [NeZero n]

theorem control_far (hc : r.HolderConjugate a) (hsub : s*r < n)
    (hi : InP r f) (hn : size r f ≤ 1) (ht : 0 < t) (x : X) :
    (∫ y, far s (cutoff n r t) y * ‖f (x-y)‖) ≤ tailMass n s a * t^theta n s r := by
  have hb : 0 < cutoff n r t := by unfold cutoff; positivity
  obtain ⟨hj,hk⟩ := far_mass (exp_pos hc.symm) (expo_neg hc hsub) hb
  obtain ⟨hi',he⟩ := size_shift hi x
  exact (le_abs_self _).trans ((pair_bound hc.symm hj hi').trans
    ((mul_le_of_le_one_right (size_nn _ _) (he.trans_le hn)).trans_eq
      (by rw [hk,far_scale ht hc])))

theorem reaches (hs : 0 < s) (hc : r.HolderConjugate a) (hsub : s*r < n)
    (hf : Measurable f) (hi : InP r f) (hn : size r f ≤ 1) (h : Controls s f u)
    (ht : 0 < t) (x : X) (hx : threshold n s a * t^theta n s r ≤ ‖u x‖) :
    t^theta n s r ≤ high s (cutoff n r t) f t x := by
  have hb : 0 < cutoff n r t := by unfold cutoff; positivity
  have hy := (split_value hs hb ht hf h x).trans (add_le_add_left
    (add_le_add_right (control_far hc hsub hi hn ht x) _) _)
  rw [near_scale ht,Real.rpow_sub_one ht.ne',mul_assoc,div_mul_cancel₀ _ ht.ne'] at hy
  unfold threshold at hx
  linarith

end NonLocalLib.Application.C9.Embedding
