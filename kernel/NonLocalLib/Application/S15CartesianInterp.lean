module

public import NonLocalLib.Application.S15CartesianRatio
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# S15 · Tensor interpolation on every Cartesian cell

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), 607–625.
https://doi.org/10.1093/imanum/dry011

Tensor hats reproduce coordinates and the one-norm. The divided affine
correction has zero interpolation average. This yields an order h²
error times the exact second moment density.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15.Cartesian
open MeasureTheory Set NonLocalLib.Kernel NonLocalLib.Kernel.SymmetricMoments

variable {d N : ℕ} {h R M K B : ℝ} {x y z v : Site d} {D : Set (Site d)} {u : Site d → ℝ}

lemma reproduce_affine {t : ℝ} (hh : 0 < h) (ht : |t| < (N : ℝ) * h) :
    ∑ i : Axis N, (h * (i : ℤ)) * hat h i t = t := by
  obtain ⟨a, b, ha, hb, he⟩ := axis_sum hh ht (fun i => h * (i : ℤ))
  rw [he, ha, hb, Int.cast_add, Int.cast_one]
  field_simp
  ring

/-- Tensor-product interpolation reproduces the signed coordinate. -/
lemma reproduce_signed (hh : 0 < h) {y : Fin d → ℝ}
    (hy : ∀ j, |y j| < (N : ℝ) * h) (k : Fin d) :
    ∑ p : Box d N, point h p k * tensor h p y = y k := by
  let f (j : Fin d) (i : Axis N) :=
    (if j = k then h * (i : ℤ) else 1) * hat h i (y j)
  have hv (j : Fin d) : ∑ i, f j i = if j = k then y j else 1 := by
    by_cases hj : j = k
    · simp only [f, ite_eq_left hj]
      exact reproduce_affine hh (hy j)
    · simp only [f, ite_eq_right hj, one_mul]
      exact partition hh (hy j)
  have hp (p : Box d N) : ∏ j, f j (p j) = point h p k * tensor h p y := by
    simp only [f, Finset.prod_mul_distrib]
    rw [Fintype.prod_ite_eq' k (fun j => h * (p j : ℤ))]
    rfl
  calc
    _ = ∑ p : Box d N, ∏ j, f j (p j) := Finset.sum_congr rfl fun p _ => (hp p).symm
    _ = ∏ j, ∑ i, f j i := (Fintype.prod_sum f).symm
    _ = y k := by
      simp only [hv]
      exact Fintype.prod_ite_eq' k (fun j => y j)

lemma tensor_partition (hh : 0 < h) (hy : ∀ j, |y j| < (N : ℝ) * h) :
    ∑ p : Box d N, tensor h p y = 1 := by
  let f (j : Fin d) (i : Axis N) := hat h i (y j)
  have hv (j : Fin d) : ∑ i, f j i = 1 := partition hh (hy j)
  exact (Fintype.prod_sum f).symm.trans (by simp only [hv, Finset.prod_const_one])

lemma tensor_nonnegative (h : ℝ) (p : Box d N) (y : Site d) : 0 ≤ tensor h p y :=
  Finset.prod_nonneg fun _ _ => le_max_right _ _

lemma tensor_oneNorm (hh : 0 < h) (hy : ∀ j, |y j| < (N : ℝ) * h) :
    ∑ p : Box d N, oneNorm (point h p) * tensor h p y = oneNorm y := by
  simp only [oneNorm,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => reproduce_coordinate hh hy j

lemma tensor_distance (hh : 0 < h) (p : Box d N) (hp : tensor h p y ≠ 0) :
    ‖point h p - y‖ ≤ h := by
  apply (pi_norm_le_iff_of_nonneg hh.le).mpr
  intro j
  have hm : 0 < hat h (p j) (y j) := lt_of_le_of_ne (le_max_right _ _)
    (fun he => hp (Finset.prod_eq_zero (Finset.mem_univ j) he.symm))
  have he : |y j / h - (p j : ℤ)| ≤ 1 := by
    rw [hat,lt_max_iff] at hm
    rcases hm with ha|ha <;> linarith
  rw [Pi.sub_apply,point,Real.norm_eq_abs,abs_sub_comm]
  have eq : y j - h * (p j : ℤ) = h * (y j / h - (p j : ℤ)) := by
    rw [mul_sub,mul_div_cancel₀ _ hh.ne']
  rw [eq,abs_mul,abs_of_pos hh]
  exact mul_le_of_le_one_right hh.le he

lemma affine_cancels (hh : 0 < h) (hy : ∀ j, |y j| < (N : ℝ) * h) (L : Site d →ₗ[ℝ] ℝ) :
    ∑ p : Box d N, L (point h p - y) * tensor h p y = 0 := by
  have hz : (∑ p : Box d N, tensor h p y • (point h p - y)) = 0 := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Pi.zero_apply]
    simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,tensor_partition hh hy]
    have hi := reproduce_signed hh hy i
    simp_rw [mul_comm (tensor h _ y)]
    rw [hi,one_mul,sub_self]
  have hm := congrArg L hz
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hm
  simpa only [mul_comm (tensor h _ y)] using hm

def divided (u : Site d → ℝ) (x z : Site d) := oneNorm z * ratio u x z

def interpolateDefect (N : ℕ) (h : ℝ) (u : Site d → ℝ) (x y : Site d) :=
  ∑ p : Stencil d N, divided u x (offset h p) * basis h p y

lemma divided_times_weight (u : Site d → ℝ) (x y : Site d) :
    divided u x y * W y = defect u x y := by
  rw [divided,mul_right_comm,oneNorm_mul_W,ratio_identity]

lemma stencil_sum (u : Site d → ℝ) (x y : Site d) (N : ℕ) (h : ℝ) :
    interpolateDefect N h u x y =
      ∑ p : Box d N, divided u x (point h p) * tensor h p y := by
  let f (p : Box d N) := divided u x (point h p) * tensor h p y
  let P (p : Box d N) := ∃ j, (p j : ℤ) ≠ 0
  have hz : ∑ p : {p : Box d N // ¬ P p}, f p.val = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have he (j : Fin d) : (p.val j : ℤ) = 0 :=
      Classical.byContradiction fun hj => p.property ⟨j, hj⟩
    simp [f,divided,oneNorm,point,he]
  have hs := Fintype.sum_subtype_add_sum_subtype P f
  rw [hz, add_zero] at hs
  exact hs

lemma average_residual (hh : 0 < h) (hy : ∀ j, |y j| < (N : ℝ) * h)
    (u : Site d → ℝ) (x : Site d) :
    ∑ p : Box d N, residual u x y (point h p) * tensor h p y =
      interpolateDefect N h u x y - divided u x y := by
  have he (p : Box d N) : residual u x y (point h p) * tensor h p y =
      divided u x (point h p) * tensor h p y -
      ratio u x y * (oneNorm (point h p) * tensor h p y) -
      oneNorm y * (tangent u x y (point h p - y) * tensor h p y) := by
    unfold residual divided
    ring
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,affine_cancels hh hy,
    tensor_oneNorm hh hy,mul_zero,sub_zero]
  rw [stencil_sum,divided,mul_comm (oneNorm y)]

lemma norm_of_radial {y : Site d} (hR : 0 < R) (hy : lengthSq y < R^2) : ‖y‖ < R := by
  have h := (norm_le_lengthSq y).trans_lt hy
  nlinarith [norm_nonneg y]

lemma stencil_interior (hh : 0 < h) (hr : 0 < R) (hy : lengthSq y < R^2) :
    ∀ j, |y j| < (⌈R/h⌉₊ : ℝ) * h := by
  intro j
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm y _).trans_lt ((norm_of_radial hr hy).trans_le (horizon_lower R hh))

lemma interpolated_bound (hu : SmoothAround D K u) (hb : FourthBound D K u B)
    (hB : 0 ≤ B) (hx : x ∈ D) (hK : R+h ≤ K) (hh : 0 < h) (hr : 0 < R)
    (hy : lengthSq y < R^2) :
    |interpolateDefect ⌈R/h⌉₊ h u x y - divided u x y| ≤
      2 * interpolationConstant d * B * h^2 * oneNorm y := by
  let N := ⌈R/h⌉₊
  have hii : ∀ j, |y j| < (N : ℝ) * h := stencil_interior hh hr hy
  have hc (p : Box d N) :
      |residual u x y (point h p) * tensor h p y| ≤
        interpolationConstant d * B * h^2 * (oneNorm (point h p) + oneNorm y) * tensor h p y := by
    by_cases hp : tensor h p y = 0
    · simp [hp]
    have hd := tensor_distance hh p hp
    have hy' := norm_of_radial hr hy
    have hz : ‖point h p‖ ≤ K := by
      have hq := norm_le_norm_add_norm_sub y (point h p)
      rw [norm_sub_rev] at hq
      linarith
    rw [abs_mul,abs_of_nonneg (tensor_nonnegative _ _ _)]
    exact mul_le_mul_of_nonneg_right
      (residual_bound hu hb hB hx ⟨by linarith,hz,hd⟩ hh) (tensor_nonnegative _ _ _)
  rw [← average_residual hh hii]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun p _ => hc p)).trans_eq
  simp only [mul_assoc,add_mul,← Finset.mul_sum,Finset.sum_add_distrib]
  rw [tensor_oneNorm hh hii,tensor_partition hh hii]
  ring

/-- Actual divided interpolation error, pointwise throughout the open
interaction ball, with no restriction on the ratio R/h. -/
theorem weighted_error (hu : SmoothAround D K u) (hb : FourthBound D K u B)
    (hB : 0 ≤ B) (hx : x ∈ D) (hK : R+h ≤ K) (hh : 0 < h) (hr : 0 < R)
    (hy : lengthSq y < R^2) :
    |interpolateDefect ⌈R/h⌉₊ h u x y * W y - defect u x y| ≤
      2 * interpolationConstant d * B * h^2 * lengthSq y := by
  have hi := interpolated_bound hu hb hB hx hK hh hr hy
  rw [← divided_times_weight,← sub_mul,abs_mul,abs_of_nonneg (W_nonneg _)]
  exact (mul_le_mul_of_nonneg_right hi (W_nonneg _)).trans_eq
    (by rw [mul_assoc _ (oneNorm y),oneNorm_mul_W])

#print axioms affine_cancels
#print axioms interpolated_bound
#print axioms weighted_error

end NonLocalLib.Application.S15.Cartesian
