module

public import NonLocalLib.Application.S12InterpolationRows
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · A common second-moment estimate for continuous and atomic bonds

The positive measure carries the kernel density or the
quadrature masses, including the normalization in (3)
or (12). No bound on its total mass is required. The
Euclidean square length is the physical moment, while
the coordinate norm was used in the path estimates.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

def lengthSq (s : ι → ℝ) := ∑ i, s i ^ 2

structure Moment (ν : Measure (ι → ℝ)) : Prop where
  finite : Integrable lengthSq ν
  unit : ∫ s, lengthSq s ∂ν = dim ι

omit [DecidableEq ι] in
theorem length_nonneg (s : ι → ℝ) : 0 ≤ lengthSq s :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

omit [DecidableEq ι] in
theorem coordinate_bound (s : ι → ℝ) (i : ι) : |s i| ≤ ‖s‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm s i

omit [DecidableEq ι] in
theorem length_dom (s : ι → ℝ) : ‖s‖^2 ≤ lengthSq s := by
  have d : ‖s‖ ≤ Real.sqrt (lengthSq s) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => s j^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg _) d 2).trans_eq (Real.sq_sqrt (length_nonneg _))

omit [DecidableEq ι] in
theorem bond_factor (s : ι → ℝ) (i j : ι) :
    |s i*s j / lengthSq s| ≤ 1 := by
  by_cases e : lengthSq s = 0
  · simp [e]
  have p := lt_of_le_of_ne (length_nonneg s) (Ne.symm e)
  rw [abs_div,abs_mul,abs_of_pos p,div_le_iff₀ p,one_mul]
  have b := mul_le_mul (coordinate_bound s i) (coordinate_bound s j)
    (abs_nonneg _) (norm_nonneg s)
  rw [← sq] at b
  exact b.trans (length_dom _)

omit [DecidableEq ι] in
theorem Moment.integrable (m : Moment ν) {f : ScalarMap ι} {A : ℝ} (a : Measurable f)
    (b : ∀ s, |f s| ≤ A*‖s‖^2) (ha : 0 ≤ A) :
    Integrable f ν := by
  apply (m.finite.const_mul A).mono' a.aestronglyMeasurable
  exact ae_of_all _ (fun s => (Real.norm_eq_abs _).le.trans
    ((b s).trans (mul_le_mul_of_nonneg_left (length_dom s) ha)))

omit [DecidableEq ι] in
theorem Moment.estimate (m : Moment ν) {f : ScalarMap ι} {A : ℝ} (a : Integrable f ν)
    (b : ∀ s, |f s| ≤ A*‖s‖^2) (ha : 0 ≤ A) :
    |∫ s, f s ∂ν| ≤ A*dim ι := by
  have d (s : ι → ℝ) : ‖f s‖ ≤ A*lengthSq s :=
    (Real.norm_eq_abs _).le.trans ((b s).trans (mul_le_mul_of_nonneg_left (length_dom s) ha))
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono a.norm (m.finite.const_mul A) d).trans_eq ?_)
  rw [integral_const_mul,m.unit]

#print axioms Moment.estimate

end NonLocalLib.Application.S12.Interpolation
