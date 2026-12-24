module

public import NonLocalLib.Kernel.Profile
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A power profile on the unit horizon

Even when the kernel is not integrable at zero the moment on each
short segment can be computed exactly. This yields a lower bound on
the symbol at every nonzero integer mode without splitting the
singular integral or invoking an oscillatory asymptotic expansion.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PowerProfile
open MeasureTheory Set Real Symbol Filter

def density (α x : ℝ) := (3-α)*x^(-α)
def gain (α : ℝ) := max 0 (α-1)
def fraction (δ : ℝ) := min 1 (π / δ)
def scale (α δ : ℝ) := 4 / π^2 * fraction δ ^ (3-α)

variable {α δ r n : ℝ}

theorem truncated (ha : α < 3) (hr : 0 < r) :
    IntegrableOn (fun x => density α x * x^2) (Ioc (0:ℝ) r) ∧
    (∫ x in Ioc (0:ℝ) r, density α x * x^2) = r^(3-α) := by
  have h : -1 < 2-α := by linarith
  have he : (fun x => density α x * x^2) =ᵐ[volume.restrict (Ioc (0:ℝ) r)]
      (fun x => (3-α)*x^(2-α)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    rw [density,show 2-α = -α+2 by ring,rpow_add hx.1,rpow_two,mul_assoc]
  have hi : IntegrableOn (fun x => x^(2-α)) (Ioc (0:ℝ) r) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp (intervalIntegral.intervalIntegrable_rpow' h)
  refine ⟨(hi.const_mul (3-α)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,← intervalIntegral.integral_of_le hr.le,
    integral_rpow (Or.inl h),show 2-α+1 = 3-α by ring,
    zero_rpow (sub_pos.mpr ha).ne',sub_zero]
  exact mul_div_cancel₀ _ (sub_pos.mpr ha).ne'

theorem normalized (ha : α < 3) : Normalized (density α) where
  nonneg _ hx := mul_nonneg (sub_nonneg.mpr ha.le) (rpow_nonneg hx.1.le _)
  finite := (truncated ha zero_lt_one).1
  mass := (truncated ha zero_lt_one).2.trans (one_rpow _)

theorem decreasing (ha : 0 < α) (ha' : α < 3) :
    AntitoneOn (density α) (Ioc (0:ℝ) 1) := by
  intro x hx y _ h
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx.1 h (neg_nonpos.mpr ha.le))
    (sub_nonneg.mpr ha'.le)

theorem inner (ha : α < 3) {b r : ℝ} (hb : 0 ≤ b)
    (hr : 0 < r) (h1 : r ≤ 1) (hπ : b*r ≤ π) :
    2 / π^2 * b^2 * r^(3-α) ≤ half (density α) b := by
  have H := normalized ha
  have hi := H.integrable b
  have hs : Ioc (0:ℝ) r ⊆ Ioc 0 1 := Ioc_subset_Ioc_right h1
  have c := (truncated ha hr).1.const_mul (2/π^2*b^2)
  have h := setIntegral_mono_on c (hi.mono_set hs) measurableSet_Ioc (fun x hx => by
    have he : |b*x| ≤ π := by
      rw [abs_of_nonneg (mul_nonneg hb hx.1.le)]
      exact (mul_le_mul_of_nonneg_left hx.2 hb).trans hπ
    unfold mode
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (Symbol.lower he) (H.nonneg x (hs hx))))
  rw [integral_const_mul,(truncated ha hr).2] at h
  apply h.trans
  apply setIntegral_mono_set hi _ (Eventually.of_forall fun _ => @hs _)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  exact H.mode_nonneg b hx

theorem scale_pos (α : ℝ) (hd : 0 < δ) : 0 < scale α δ := by
  unfold scale fraction
  positivity

theorem lower (ha : α < 3) (hd : 0 < δ) (hn : 1 ≤ |n|) :
    scale α δ * |n|^(α-1) ≤ eigen (density α) δ n := by
  have h := zero_lt_one.trans_le hn
  have hc : 0 < fraction δ := by unfold fraction; positivity
  have hr : 0 < fraction δ / |n| := div_pos hc h
  have h1 : fraction δ / |n| ≤ 1 := (div_le_one h).mpr ((min_le_left _ _).trans hn)
  have hπ : δ * |n| * (fraction δ / |n|) ≤ π := by
    rw [mul_assoc,mul_div_cancel₀ _ h.ne',mul_comm]
    exact (le_div_iff₀ hd).mp (min_le_right _ _)
  have hl := inner ha (mul_pos hd h).le hr h1 hπ
  have hpow : |n|^(α-1) = |n|^2 / |n|^(3-α) := by
    rw [show α-1 = 2-(3-α) by ring,rpow_sub h,rpow_two]
  rw [scale,hpow,eigen,le_div_iff₀ (by positivity)]
  rw [div_rpow hc.le h.le] at hl
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ 2 by norm_num))
  exact le_of_eq (by ring)

def inverseConstant (α δ : ℝ) := max (1+δ^2/2) (1 / scale α δ)

theorem bound (ha : 0 < α) (ha' : α < 3) (hd : 0 < δ) (hn : 1 ≤ |n|) :
    |n|^(gain α) * |1/eigen (density α) δ n| ≤ inverseConstant α δ := by
  have hn' : n ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hn)
  have H := normalized ha'
  have ht := decreasing ha ha'
  have hp := H.eigen_pos ht hd hn'
  rw [abs_of_pos (by positivity : 0 < 1/eigen (density α) δ n),gain]
  rcases le_total α 1 with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),rpow_zero,one_mul]
    apply le_trans _ (le_max_left _ _)
    have hl := (abs_le.mp (H.inverse_gap ht hd hn')).2
    have h2 : 1 ≤ n^2 := by simpa [sq_abs] using one_le_pow₀ hn (n := 2)
    linarith only [hl,(div_le_one (show 0 < n^2 by positivity)).mpr h2]
  · rw [max_eq_right (sub_nonneg.mpr h)]
    apply le_trans _ (le_max_right _ _)
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hp (scale_pos α hd),one_mul,mul_comm]
    exact lower ha' hd hn

end NonLocalLib.Kernel.PowerProfile
