module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sobolev and absolute summability criteria for periodic coefficients

The weight is one at the origin and the absolute frequency elsewhere.
No statement constrains the value of the prescribed mean. An inverse
multiplier only needs to control the nonzero frequencies.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FourierWeight
open Real Filter

def weight (n : ℤ) : ℝ := max 1 |(n:ℝ)|

def Sobolev (s : ℝ) (a : ℤ → ℂ) : Prop :=
  Summable (fun n => (weight n ^ s * ‖a n‖)^2)

def Absolute (k : ℕ) (a : ℤ → ℂ) : Prop :=
  Summable (fun n => weight n ^ k * ‖a n‖)

theorem one (n : ℤ) : 1 ≤ weight n := le_max_left _ _
theorem pos (n : ℤ) : 0 < weight n := zero_lt_one.trans_le (one n)

theorem frequency {n : ℤ} (h : n ≠ 0) : weight n = |(n:ℝ)| := by
  have ha : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs h
  exact max_eq_right ha

theorem nonzero : ∀ᶠ n : ℤ in cofinite, n ≠ 0 :=
  Set.finite_singleton (0:ℤ) |>.compl_mem_cofinite

variable {s β B : ℝ} {a f : ℤ → ℂ}

theorem multiplier (hf : Sobolev s f)
    (bound : ∀ n : ℤ, n ≠ 0 → weight n ^ β * ‖a n‖ ≤ B * ‖f n‖) :
    Sobolev (s+β) a := by
  refine Summable.of_norm_bounded_eventually (hf.mul_left (B^2)) ?_
  filter_upwards [nonzero] with n hn
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← mul_pow,rpow_add (pos n)]
  apply pow_le_pow_left₀ (by have := pos n; positivity)
  have h := mul_le_mul_of_nonneg_left (bound n hn) (rpow_nonneg (pos n).le s)
  linarith only [h]

theorem absolute (ha : Sobolev s a) (hs : 1/2 < s) : Absolute 0 a := by
  have hw := summable_abs_int_rpow (b := 2*s) (by linarith)
  refine Summable.of_norm_bounded_eventually (ha.add hw) ?_
  filter_upwards [nonzero] with n hn
  rw [pow_zero,one_mul,norm_norm,← frequency hn,
    show -(2*s) = -s+ -s by ring,rpow_add (pos n)]
  have hi := rpow_pos_of_pos (pos n) s
  have hid : weight n^s * ‖a n‖ * weight n^(-s) = ‖a n‖ := by
    rw [mul_right_comm,← rpow_add (pos n),add_neg_cancel,rpow_zero,one_mul]
  nlinarith only [sq_nonneg (weight n^s * ‖a n‖ - weight n^(-s)),hid,norm_nonneg (a n)]

variable {k : ℕ} {b : ℤ → ℂ}

theorem Absolute.norm (ha : Absolute k a) : Summable fun n => ‖a n‖ :=
  .of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one n))) ha

theorem Absolute.succ (hf : Absolute k f)
    (bound : ∀ n : ℤ, n ≠ 0 → weight n * ‖a n‖ ≤ B * ‖f n‖) :
    Absolute (k+1) a := by
  refine Summable.of_norm_bounded_eventually (hf.mul_left B) ?_
  filter_upwards [nonzero] with n hn
  have hw := pos n
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),pow_succ,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (bound n hn) (pow_nonneg hw.le k)).trans_eq (by ring)

theorem Absolute.sub (ha : Absolute k a) (hb : Absolute k b) :
    Absolute k (fun n => a n - b n) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg (pos n).le _) (norm_nonneg _))
    ?_ (ha.add hb)
  intro n
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg (pos n).le _)

theorem Absolute.scale (ha : Absolute k a) (z : ℂ) :
    Absolute k (fun n => z * a n) := by
  unfold Absolute
  simpa only [norm_mul,mul_left_comm ‖z‖] using ha.mul_left ‖z‖

end NonLocalLib.Kernel.FourierWeight
