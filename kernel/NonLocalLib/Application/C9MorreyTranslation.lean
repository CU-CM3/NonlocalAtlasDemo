module

public import NonLocalLib.Application.C9MorreyPowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The uniform translation estimate for the Riesz kernel, with no regularity assumption on the input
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


theorem norm_add (ha : 1 ≤ a) (hf : InP a f) (hu : InP a u) :
    size a (f+u) ≤ size a f + size a u := by
  unfold size
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hu.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top,hu.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (ep_one ha))

theorem shift_norm (hf : InP a f) (h : X) :
    InP a (fun x => f (x-h)) ∧ size a (fun x => f (x-h)) = size a f := by
  have he : MeasurePreserving (fun x => x-h) volume volume := by
    simpa only [Function.comp_def,neg_sub] using
      (Measure.measurePreserving_neg volume).comp (Measure.measurePreserving_sub_left volume h)
  exact ⟨hf.comp_measurePreserving he,congrArg ENNReal.toReal
    (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable he)⟩

def bound (n : ℕ) (s r a : ℝ) :=
  tailMass n s a * (2:ℝ)^(s-n/r) + tailMass n s a * (3:ℝ)^(s-n/r) +
    coeff n s * tailMass n (s-1) a * (2:ℝ)^(s-1-n/r)

theorem bound_nn (n : ℕ) (s r a : ℝ) : 0 ≤ bound n s r a := by
  unfold bound coeff tailMass area
  positivity

variable [NeZero n]

theorem envelope_norm (hc : r.HolderConjugate a) (hl : s < 1) (hsup : (n:ℝ) < s*r)
    {h : X} (hh : h ≠ 0) :
    InP a (envelope s h) ∧ size a (envelope s h) ≤ bound n s r a * ‖h‖^(s-n/r) := by
  have hp := norm_pos_iff.mpr hh
  have ha := (exp_gt hc.symm).le
  obtain ⟨hi,ei⟩ := near_size hc hsup (by positivity : 0 < 2*‖h‖)
  obtain ⟨hj,ej⟩ := near_size hc hsup (by positivity : 0 < 3*‖h‖)
  obtain ⟨hk,ek⟩ := far_size (n:=n) hc hl (by positivity : 0 < 2*‖h‖)
  obtain ⟨hj',ej'⟩ := shift_norm hj h
  have h3 := hk.const_smul (coeff n s * ‖h‖)
  refine ⟨(hi.add hj').add h3,?_⟩
  refine (norm_add ha (hi.add hj') h3).trans ?_
  refine (add_le_add_left (norm_add ha hi hj') _).trans_eq ?_
  rw [ei,ej',ej,scale_norm,ek,abs_of_nonneg (by unfold coeff;positivity),
    Real.mul_rpow (by norm_num) hp.le,Real.mul_rpow (by norm_num) hp.le,
    Real.mul_rpow (by norm_num) hp.le,
    show s-1-(n:ℝ)/r = s-n/r-1 by ring,Real.rpow_sub_one hp.ne',bound]
  rw [show s-1-(n:ℝ)/r = s-n/r-1 by ring]
  field_simp

end NonLocalLib.Application.C9.Morrey
