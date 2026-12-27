module

public import NonLocalLib.Application.C9WeightedFactor
public import NonLocalLib.Application.C9WeightedHolder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute integrability and the second Schur bound
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Weighted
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


variable [NeZero n]

theorem columns (hs : 0 < s) (hd : s < d) (hn : d < n) (hr : 0 < r)
    (hf : Measurable f) (hi : InP r f) :
    (∀ᵐ x, Integrable (cost s d r f x)) ∧
    Integrable (fun x => ∫ y, cost s d r f x y) ∧
    (∫ x, ∫ y, cost s d r f x y) ≤ schur n s d * moment r f := by
  have hm := cost_meas s d r hf
  have hp := ((mem_iff hr hf.aestronglyMeasurable).mp hi).const_mul (schur n s d)
  have he : ∀ᵐ y, (∫ x, cost s d r f x y) ≤ schur n s d * ‖f y‖^r := by
    filter_upwards [outside (0:X)] with y hy
    unfold cost
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (bal_int hs hd hn hy).2 (by positivity)
  have hj : Integrable (Function.uncurry (cost s d r f)) (volume.prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [outside (0:X)] with y hy
      exact (bal_int hs hd hn hy).1.mul_const (‖f y‖^r)
    apply hp.mono' (hm.stronglyMeasurable.norm.integral_prod_left').aestronglyMeasurable
    filter_upwards [he] with y hy
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (cost_nn _ _ _ _ _ _)]
    exact hy
  refine ⟨hj.prod_right_ae,hj.integral_prod_left,?_⟩
  rw [integral_integral_swap hj,moment,← integral_const_mul]
  exact integral_mono_ae hj.integral_prod_right hp he

theorem weighted_point (hs : 0 < s) (hb : s < b) (hn : b < n)
    (hc : r.HolderConjugate a) (hu : Controls s f u) {x : X}
    (hx : x ≠ 0) (hi : Integrable (cost s (offset s b r) r f x)) :
    ‖weight s x * u x‖^r ≤ schur n s b ^ (a⁻¹*r) * ∫ y, cost s (offset s b r) r f x y := by
  have hp := roots_power hc (bal_int hs hb hn hx).1 hi (bal_nn _ _ _)
    (cost_nn _ _ _ _ _) (bal_int hs hb hn hx).2
  have he := integral_congr_ae (cost_factor hc s b hx f)
  rw [he,integral_const_mul] at hp
  refine (Real.rpow_le_rpow (norm_nonneg _) ?_ (exp_pos hc).le).trans hp
  rw [norm_mul,Real.norm_of_nonneg (weight_nn _ _)]
  apply mul_le_mul_of_nonneg_left _ (weight_nn _ _)
  have he' := integral_sub_left_eq_self (fun y => raw s (x-y) * ‖f y‖) volume x
  rw [← he']
  simpa only [sub_sub_cancel] using (hu x).2

end NonLocalLib.Application.C9.Weighted
