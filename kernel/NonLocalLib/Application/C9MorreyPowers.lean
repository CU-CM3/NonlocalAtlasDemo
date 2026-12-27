module

public import NonLocalLib.Application.C9MorreyDifference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The near and far dual norms scale at the Morrey exponent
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


theorem near_pow (ha : 0 < a) (he : 0 < expo n s a) :
    (fun x : X => ‖near s b x‖ ^ a) = fun x : X => shell n (expo n s a) b ‖x‖ := by
  funext x
  simp only [Real.norm_of_nonneg (near_nn _ _ _),shell,ite_eq_left he]
  by_cases h : ‖x‖ ≤ b
  · rw [near,ite_eq_left h,ite_eq_left h,raw,← Real.rpow_mul (norm_nonneg _),expo,add_sub_cancel_right]
  simp [near,h,Real.zero_rpow ha.ne']

theorem power_pos (hc : r.HolderConjugate a) (hsup : (n:ℝ) < s*r) :
    0 < s - n/r := sub_pos.mpr ((div_lt_iff₀ (exp_pos hc)).mpr hsup)

theorem power_one (hc : r.HolderConjugate a) (hsup : (n:ℝ) < s*r) :
    0 < expo n s a := by
  have hp := power_pos hc hsup
  rw [← expo_scale hc] at hp
  exact pos_of_mul_pos_left hp (inv_nonneg.mpr (exp_pos hc.symm).le)

theorem power_two (hc : r.HolderConjugate a) (hl : s < 1) : expo n (s-1) a < 0 :=
  expo_neg hc ((mul_neg_of_neg_of_pos (sub_neg.mpr hl) (exp_pos hc)).trans_le (by positivity))

variable [NeZero n]

theorem near_size (hc : r.HolderConjugate a) (hsup : (n:ℝ) < s*r) (hb : 0 < b) :
    InP a (near (n:=n) s b) ∧ size a (near (n:=n) s b) = tailMass n s a * b^(s-n/r) := by
  have ha := exp_pos hc.symm
  have he := power_one hc hsup
  obtain ⟨hi,h⟩ := shells (n:=n) hb he.ne'
  have hm := (mem_iff ha (near_meas (n:=n) s b).aestronglyMeasurable).mpr (by
    rw [near_pow ha he];exact hi)
  refine ⟨hm,?_⟩
  rw [size_moment ha hm,moment,near_pow ha he,h,
    show area n * (b^expo n s a/|expo n s a|) = (area n / |expo n s a|) * b^expo n s a by ring,
    Real.mul_rpow (by unfold area; positivity) (by positivity),
    ← Real.rpow_mul hb.le,expo_scale hc,tailMass]

theorem far_size (hc : r.HolderConjugate a) (hl : s < 1) (hb : 0 < b) :
    InP a (far (n:=n) (s-1) b) ∧
    size a (far (n:=n) (s-1) b) = tailMass n (s-1) a * b^(s-1-n/r) := by
  obtain ⟨hi,h⟩ := far_mass (exp_pos hc.symm) (power_two (n:=n) hc hl) hb
  rw [expo_scale hc] at h
  exact ⟨hi,h⟩

end NonLocalLib.Application.C9.Morrey
