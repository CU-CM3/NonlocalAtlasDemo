module

public import NonLocalLib.Application.C9RotationHilbert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rotation invariance of the Gaussian direction weight
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Rotation
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}

variable [NeZero n]

def weight (v d : X) := ⟪v,d⟫ * heat 1 d
def signed (ξ v d : X) := weight v d * polarity ⟪ξ,d⟫
def mass (n : ℕ) [NeZero n] := ∫ d, |weight (C10.Inversion.axis n) d|

omit [NeZero n] in
theorem weight_cont (v : X) : Continuous (weight v) := by
  unfold weight heat
  fun_prop

theorem weight_int (v : X) : Integrable (weight v) := by
  have h := (C10.Inversion.first (n:=n) one_pos).const_mul ‖v‖
  apply h.mono' (weight_cont v).aestronglyMeasurable
  filter_upwards with d
  rw [weight,norm_mul,Gnorm,Real.norm_of_nonneg (show 0 ≤ heat 1 d by unfold heat; positivity),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (by unfold heat; positivity)

theorem signed_int (ξ v : X) : Integrable (signed ξ v) := by
  apply (weight_int v).norm.mono' (((weight_cont v).measurable.mul
    (polarity_meas.comp (continuous_const.inner continuous_id).measurable)).aestronglyMeasurable)
  filter_upwards with d
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (polarity_bound _)

theorem mass_pos (n : ℕ) [NeZero n] : 0 < mass n := by
  let e := C10.Inversion.axis n
  apply integral_pos_of_integrable_nonneg_ne_zero (x:=e) (weight_cont e).abs (weight_int e).abs
    (fun _ => abs_nonneg _)
  simp [weight,e,C10.Inversion.unit,heat,Real.exp_ne_zero]

theorem mass_eq (v : X) (hv : ‖v‖ = 1) :
    (∫ d, |weight v d|) = mass n := by
  let e := C10.Inversion.axis n
  let A := (Submodule.span ℝ {e-v})ᗮ.reflection
  have h : A e = v := Submodule.reflection_sub ((C10.Inversion.unit n).trans hv.symm)
  refine Eq.trans (A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding
    (fun d => |weight v d|)).symm ?_
  apply integral_congr_ae
  filter_upwards with d
  simp only [weight,← h,A.inner_map_map,heat,A.norm_map,e]

omit [NeZero n] in
theorem signed_perp (ξ v : X) (hp : ⟪v,ξ⟫ = 0) : (∫ d, signed ξ v d) = 0 := by
  let R := (Submodule.span ℝ {v})ᗮ.reflection
  have h1 : R ξ = ξ := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hp)
  have h2 : R v = -v := Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  have he : (fun d => signed ξ v (R d)) = fun d => -signed ξ v d := by
    funext d
    have hx : ⟪ξ,R d⟫ = ⟪ξ,d⟫ := by rw [← R.inner_map_map ξ d,h1]
    have hy : ⟪v,R d⟫ = -⟪v,d⟫ := by rw [← R.inner_map_map v d,h2,inner_neg_left,neg_neg]
    simp [signed,weight,hx,hy,heat,R.norm_map]
  have h := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding (signed ξ v)
  rw [he,integral_neg] at h
  linarith

end NonLocalLib.Application.C9.Rotation
