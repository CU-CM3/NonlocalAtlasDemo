module

public import NonLocalLib.Application.S15CartesianVariation
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# S15 · The divided symmetric remainder

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), 607–625.
https://doi.org/10.1093/imanum/dry011

The divided defect is |z|₁ times the centered residual divided by |z|².
We subtract an affine correction whose interpolation error vanishes.
Separate estimates at mesh scale and away from the origin control every
interpolation sample using only the fourth derivative bound.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15.Cartesian
open MeasureTheory Set NonLocalLib.Kernel NonLocalLib.Kernel.SymmetricMoments

variable {d : ℕ} {h R M K B : ℝ} {x y z v : Site d} {D : Set (Site d)} {u : Site d → ℝ}

def pairing (y v : Site d) : ℝ := ∑ j, y j * v j

lemma norm_le_oneNorm (y : Site d) : ‖y‖ ≤ oneNorm y := by
  apply (pi_norm_le_iff_of_nonneg (oneNorm_nonneg y)).mpr
  intro j
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun i => |y i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

lemma oneNorm_difference (z y : Site d) :
    |oneNorm z - oneNorm y| ≤ (d : ℝ) * ‖z-y‖ := by
  rw [oneNorm,oneNorm,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hi (i : Fin d) : |(|z i| - |y i|)| ≤ ‖z-y‖ := by
    apply (abs_abs_sub_abs_le_abs_sub _ _).trans
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (z-y) i
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i).trans_eq (by simp)

lemma pairing_bound (y v : Site d) : |pairing y v| ≤ (d : ℝ) * ‖y‖ * ‖v‖ := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hi (i : Fin d) : |y i * v i| ≤ ‖y‖ * ‖v‖ := by
    rw [← Real.norm_eq_abs,norm_mul]
    exact mul_le_mul (norm_le_pi_norm y i) (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg _)
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i).trans_eq (by simp [mul_assoc])

lemma square_difference (z y : Site d) :
    lengthSq z - lengthSq y = 2 * pairing y (z-y) + lengthSq (z-y) := by
  simp only [lengthSq,pairing,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib,Pi.sub_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

structure Nearby (y z : Site d) (K h : ℝ) : Prop where
  left : ‖y‖ ≤ K
  right : ‖z‖ ≤ K
  step : ‖z-y‖ ≤ h

lemma Nearby.step_nonneg (n : Nearby y z K h) : 0 ≤ h := (norm_nonneg _).trans n.step

lemma Nearby.dist (n : Nearby y z K h) : ‖z‖ ≤ ‖y‖ + h := by
  have ha := norm_le_norm_add_norm_sub y z
  rw [norm_sub_rev] at ha
  exact ha.trans (add_le_add_right n.step _)

lemma Nearby.square_change (n : Nearby y z K h) (hf : h ≤ ‖y‖) :
    |lengthSq z - lengthSq y| ≤ 3 * d * ‖y‖ * h := by
  have hp := n.step_nonneg
  rw [square_difference]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (lengthSq_nonneg _)]
  have ha := (pairing_bound y (z-y)).trans
    (mul_le_mul_of_nonneg_left n.step (by positivity))
  have hb := lengthSq_le_norm _ n.step
  linarith only [ha,hb,mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (d:ℝ) * h)]

def ratio (u : Site d → ℝ) (x y : Site d) := defect u x y / lengthSq y

lemma ratio_identity (u : Site d → ℝ) (x y : Site d) :
    lengthSq y * ratio u x y = defect u x y := by
  by_cases hy : lengthSq y = 0
  · have hz := zero_of_lengthSq hy
    subst y
    simp [defect, increment, directional, iteratedFDeriv_two_apply, lengthSq, two_mul]
  · exact mul_div_cancel₀ _ hy

def tangent (u : Site d → ℝ) (x y : Site d) : Site d →ₗ[ℝ] ℝ where
  toFun v := (slope u x y v - 2 * ratio u x y * pairing y v) / lengthSq y
  map_add' a b := by
    simp only [map_add,pairing,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' r a := by
    have he : pairing y (r • a) = r * pairing y a := by
      simp only [pairing,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [map_smul,he,RingHom.id_apply,smul_eq_mul]
    ring

def residual (u : Site d → ℝ) (x y z : Site d) :=
  oneNorm z * (ratio u x z - ratio u x y) - oneNorm y * tangent u x y (z-y)

def variationConstant (d : ℕ) : ℝ := 10 + 12 * (d : ℝ)^2

def divisionConstant (d : ℕ) : ℝ := 8 + (d : ℝ)^2 + 3 * d * variationConstant d

lemma variation_pos (d : ℕ) : 0 < variationConstant d := by unfold variationConstant; positivity

lemma division_pos (d : ℕ) : 0 < divisionConstant d := by
  have h := variation_pos d
  unfold divisionConstant
  positivity

lemma cancel_radial {r C : ℝ} (hy : 0 < ‖y‖) (hr : 0 ≤ r)
    (h : lengthSq y * r ≤ ‖y‖^2 * C) : r ≤ C :=
  le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right (norm_le_lengthSq y) hr).trans h)
    (sq_pos_of_pos hy)

variable (hu : SmoothAround D K u) (hb : FourthBound D K u B) (hB : 0 ≤ B) (hx : x ∈ D)
include hu hb hB hx

lemma ratio_bound (hy : ‖y‖ ≤ K) : |ratio u x y| ≤ B * d * ‖y‖^2 := by
  by_cases h : lengthSq y = 0
  · rw [ratio,h,div_zero,abs_zero]
    positivity
  have hi : 0 < lengthSq y := lt_of_le_of_ne (lengthSq_nonneg _) (Ne.symm h)
  apply le_trans _ (show B * lengthSq y ≤ B * d * ‖y‖^2 from
    (mul_le_mul_of_nonneg_left (lengthSq_le_norm y le_rfl) hB).trans_eq (by ring))
  rw [ratio,abs_div,abs_of_pos hi,div_le_iff₀ hi,mul_assoc,← sq]
  exact symmetric_remainder hu hb hB hx hy

lemma tangent_bound (hy : ‖y‖ ≤ K) (v : Site d) :
    |tangent u x y v| ≤ (2 + 2 * (d : ℝ)^2) * B * ‖y‖ * ‖v‖ := by
  rcases eq_or_lt_of_le (norm_nonneg y) with he|he
  · have hz := norm_eq_zero.mp he.symm
    subst y
    simp [tangent,lengthSq]
  have hi := (sq_pos_of_pos he).trans_le (norm_le_lengthSq y)
  apply cancel_radial he (abs_nonneg _)
  change lengthSq y * |(_ - _)/lengthSq y| ≤ _
  rw [abs_div,abs_of_pos hi,mul_div_cancel₀ _ hi.ne']
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hp := mul_le_mul (mul_le_mul_of_nonneg_left (ratio_bound hu hb hB hx hy)
    (by norm_num : (0:ℝ) ≤ 2)) (pairing_bound y v) (abs_nonneg _) (by positivity)
  exact (add_le_add (slope_length hu hb hB hx hy v) hp).trans_eq (by ring)

lemma ratio_difference (n : Nearby y z K h) (hh : 0 < h) (hf : h ≤ ‖y‖) :
    |ratio u x z - ratio u x y| ≤ variationConstant d * B * ‖y‖ * h := by
  have hy : 0 < ‖y‖ := hh.trans_le hf
  have hz : ‖z‖ ≤ 2 * ‖y‖ := n.dist.trans (by linarith)
  have ht := ratio_bound hu hb hB hx n.right
  have hq := ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2)
    (by positivity))
  have hp := (slope_length hu hb hB hx n.left (z-y)).trans
    (mul_le_mul_of_nonneg_left n.step (by positivity))
  have hr := (defect_estimate hu hb hB hx n.left n.right
    (show ‖y‖ ≤ 2*‖y‖ by linarith) hz).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) n.step 2) (by positivity))
  have hc := mul_le_mul (n.square_change hf) hq (abs_nonneg _) (by positivity)
  have he : lengthSq y * (ratio u x z - ratio u x y) =
      (defect u x z - defect u x y - slope u x y (z-y)) + slope u x y (z-y) -
      (lengthSq z - lengthSq y) * ratio u x z := by
    rw [← ratio_identity u x z, ← ratio_identity u x y]
    ring
  apply cancel_radial hy (abs_nonneg _)
  rw [← abs_of_nonneg (lengthSq_nonneg y),← abs_mul,he]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add hr hp)) hc).trans
  unfold variationConstant
  linarith only [mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ B * ‖y‖^2 * h)]

lemma divided_estimate (n : Nearby y z K h) (hh : 0 < h) (hf : h ≤ ‖y‖) :
    |ratio u x z - ratio u x y - tangent u x y (z-y)| ≤ divisionConstant d * B * h^2 := by
  have hy : 0 < ‖y‖ := hh.trans_le hf
  have hi := (sq_pos_of_pos hy).trans_le (norm_le_lengthSq y)
  have hz : ‖z‖ ≤ 2 * ‖y‖ := n.dist.trans (by linarith)
  have hr := (defect_estimate hu hb hB hx n.left n.right
    (show ‖y‖ ≤ 2*‖y‖ by linarith) hz).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) n.step 2) (by positivity))
  have hc := mul_le_mul (n.square_change hf) (ratio_difference hu hb hB hx n hh hf)
    (abs_nonneg _) (by positivity)
  have hb' := mul_le_mul (lengthSq_le_norm _ n.step) (ratio_bound hu hb hB hx n.left)
    (abs_nonneg _) (by positivity)
  have he : lengthSq y * (ratio u x z - ratio u x y - tangent u x y (z-y)) =
      (defect u x z - defect u x y - slope u x y (z-y)) -
      (lengthSq z - lengthSq y) * (ratio u x z - ratio u x y) -
      lengthSq (z-y) * ratio u x y := by
    have ht : lengthSq y * tangent u x y (z-y) =
        slope u x y (z-y) - 2 * ratio u x y * pairing y (z-y) := mul_div_cancel₀ _ hi.ne'
    rw [mul_sub,ht,← ratio_identity u x z,← ratio_identity u x y]
    linarith only [congrArg (fun c => c * ratio u x y) (square_difference z y)]
  apply cancel_radial hy (abs_nonneg _)
  rw [← abs_of_nonneg (lengthSq_nonneg y),← abs_mul,he]
  apply (abs_sub _ _).trans
  apply (add_le_add_left (abs_sub _ _) _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (lengthSq_nonneg _)]
  apply (add_le_add (add_le_add hr hc) hb').trans_eq
  unfold divisionConstant
  ring

lemma residual_outer (n : Nearby y z K h) (hh : 0 < h) (hf : h ≤ ‖y‖) :
    |residual u x y z| ≤
      (divisionConstant d + d * variationConstant d) * B * h^2 * oneNorm y := by
  have he : residual u x y z =
      oneNorm y * (ratio u x z - ratio u x y - tangent u x y (z-y)) +
      (oneNorm z - oneNorm y) * (ratio u x z - ratio u x y) := by unfold residual; ring
  have h₁ := mul_le_mul_of_nonneg_left (divided_estimate hu hb hB hx n hh hf)
    (oneNorm_nonneg y)
  have hl := (oneNorm_difference z y).trans (mul_le_mul_of_nonneg_left n.step (by positivity))
  have hv := variation_pos d
  have hq := (ratio_difference hu hb hB hx n hh hf).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_le_oneNorm _) (by positivity)) hh.le)
  have h₂ := mul_le_mul hl hq (abs_nonneg _) (by positivity)
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (oneNorm_nonneg y)]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

lemma residual_inner (n : Nearby y z K h) (hf : ‖y‖ ≤ h) :
    |residual u x y z| ≤ (5*d) * B * h^2 * oneNorm z +
      (2 + 2 * (d : ℝ)^2) * B * h^2 * oneNorm y := by
  have hh := n.step_nonneg
  have hz := n.dist.trans (show ‖y‖ + h ≤ 2*h by linarith)
  have hy' := (ratio_bound hu hb hB hx n.left).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf 2) (by positivity))
  have hz' := (ratio_bound hu hb hB hx n.right).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) (by positivity))
  have ht := (tangent_bound hu hb hB hx n.left (z-y)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hf (by positivity)) n.step (norm_nonneg _) (by positivity))
  rw [residual]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (oneNorm_nonneg z),abs_of_nonneg (oneNorm_nonneg y)]
  have hl := mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hz' hy'))
    (oneNorm_nonneg z)
  exact (add_le_add hl (mul_le_mul_of_nonneg_left ht (oneNorm_nonneg y))).trans_eq (by ring)

def interpolationConstant (d : ℕ) : ℝ :=
  max (max (5 * d) (2 + 2 * (d : ℝ)^2)) (divisionConstant d + d * variationConstant d)

omit hu hb hB hx in
lemma interpolation_pos (d : ℕ) : 0 < interpolationConstant d :=
  lt_of_lt_of_le (by positivity : 0 < 2 + 2 * (d : ℝ)^2)
    ((le_max_right _ _).trans (le_max_left _ _))

/-- A single estimate valid even for tensor cells touching the origin.
Averaging the correction in tangent gives zero by linear reproduction. -/
theorem residual_bound (n : Nearby y z K h) (hh : 0 < h) :
    |residual u x y z| ≤ interpolationConstant d * B * h^2 * (oneNorm z + oneNorm y) := by
  have hl {c : ℝ} (hc : c ≤ interpolationConstant d) (v : Site d) :
      c * B * h^2 * oneNorm v ≤ interpolationConstant d * B * h^2 * oneNorm v :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hB)
        (sq_nonneg _)) (oneNorm_nonneg v)
  rw [mul_add]
  rcases le_total h ‖y‖ with hf|hf
  · have hi := interpolation_pos d
    exact (residual_outer hu hb hB hx n hh hf).trans <|
      (hl (le_max_right _ _) y).trans (le_add_of_nonneg_left
        (mul_nonneg (by positivity) (oneNorm_nonneg _)))
  · exact (residual_inner hu hb hB hx n hf).trans (add_le_add
      (hl ((le_max_left _ _).trans (le_max_left _ _)) z)
      (hl ((le_max_right _ _).trans (le_max_left _ _)) y))

#print axioms ratio_difference
#print axioms divided_estimate
#print axioms residual_bound

end NonLocalLib.Application.S15.Cartesian
