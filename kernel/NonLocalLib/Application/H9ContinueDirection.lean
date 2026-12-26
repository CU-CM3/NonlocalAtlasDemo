module

public import NonLocalLib.Application.H9ContinueAdmissible
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Controlling the BDF direction near the zero at ζ = 1

We retain the unit direction of 1−ζ as a second coordinate. On the
closed unit disc every limiting direction at ζ = 1 has nonnegative
real part. The fractional power of such a direction cannot lie on
the negative axis for 1 < α < 2.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k : ℕ} {α β ρ τ δ R θ s : ℝ} {z u : ℂ} {cfl : Prop}

/-- Polynomial factor after dividing δ by 1−ζ. -/
def factor (k : ℕ) (z : ℂ) := ∑ j ∈ range k, (1-z)^j / ((j:ℂ)+1)

theorem bdf_factor (k : ℕ) (z : ℂ) : bdf k z = (1-z)*factor k z := by
  unfold bdf factor
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring

theorem factor_one (hk : 1 ≤ k) : factor k 1 = 1 := by
  unfold factor
  rw [Finset.sum_eq_single_of_mem 0 (mem_range.mpr hk)]
  · simp
  · intro j _ hj
    simp [zero_pow hj]

theorem factor_continuous (k : ℕ) : Continuous (factor k) := by
  unfold factor
  fun_prop

theorem bdf_continuous (k : ℕ) : Continuous (bdf k) := by
  rw [show bdf k = symbol k 1 by funext z; simp [symbol]]
  exact (symbol_diff _ _).continuous

theorem bdf_closed (hk : 1 ≤ k) (hk' : k ≤ 6) (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) :
    bdf k z ∈ slitPlane := by
  have hr : z.im = 0 → z.re < 1 := by
    intro hi
    exact ((re_le_norm _).trans hz).lt_of_ne fun he =>
      hne (Complex.ext (by simpa using he) (by simpa using hi))
  simpa [symbol] using symbol_slit hk hk' zero_lt_one
    (by nlinarith only [hz,norm_nonneg z]) hr

theorem power_angle (hz : z ≠ 0) (ha : 0 < α) (harg : |arg z| * α < Real.pi) :
    z^(α:ℂ) ∈ slitPlane := by
  have hp : |(log z * (α:ℂ)).im| < Real.pi := by
    rwa [mul_im,ofReal_im,mul_zero,zero_add,ofReal_re,log_im,abs_mul,abs_of_pos ha]
  obtain ⟨hl,hu⟩ := abs_lt.mp hp
  rw [cpow_def_of_ne_zero hz,mem_slitPlane_iff_arg]
  exact ⟨by rw [← log_im,log_exp hl hu.le]; exact hu.ne,exp_ne_zero _⟩

theorem power_right (hz : z ≠ 0) (hr : 0 ≤ z.re) (ha : 0 < α) (ha' : α < 2) :
    z^(α:ℂ) ∈ slitPlane := by
  apply power_angle hz ha
  refine (mul_le_mul_of_nonneg_right (abs_arg_le_pi_div_two_iff.mpr hr) ha.le).trans_lt ?_
  nlinarith only [Real.pi_pos,ha']

theorem positive_slit (h : 0 < ρ) (z : ℂ) : (ρ:ℂ)*z ∈ slitPlane ↔ z ∈ slitPlane := by
  rw [mem_slitPlane_iff_arg,mem_slitPlane_iff_arg,arg_ofReal_mul h,mul_ne_zero_iff]
  simp [h.ne']

theorem positive_power (h : 0 < ρ) (z : ℂ) (α : ℝ) :
    ((ρ:ℂ)*z)^(α:ℂ) ∈ slitPlane ↔ z^(α:ℂ) ∈ slitPlane := by
  rw [ofReal_mul_cpow h.le,← ofReal_cpow h.le,positive_slit (Real.rpow_pos_of_pos h _)]

def radialUnit (z : ℂ) := (‖1-z‖:ℂ)⁻¹ * (1-z)

theorem direction_norm (hz : z ≠ 1) : ‖radialUnit z‖ = 1 := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.symm)
  rw [radialUnit,Complex.norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hn]

theorem direction_eq (hz : z ≠ 1) : (‖1-z‖:ℂ) * radialUnit z = 1-z := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.symm)
  rw [radialUnit,mul_inv_cancel_left₀ (ofReal_ne_zero.mpr hn)]

theorem direction_lower (hz : z ≠ 1) (h : -β*‖1-z‖ ≤ (1-z).re) : -β ≤ (radialUnit z).re := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  rwa [radialUnit,← div_eq_inv_mul,div_ofReal_re,le_div_iff₀ hp]

theorem direction_right (hz : ‖z‖ ≤ 1) (hn : z ≠ 1) : 0 ≤ (radialUnit z).re := by
  simpa only [neg_zero] using direction_lower (β := 0) hn (by
    simp [show z.re ≤ 1 from (re_le_norm z).trans hz])

/-- Either the transformed parameter is off the nonpositive axis,
or in the CFL regime its norm exceeds the scaled spectral radius. -/
def safe (k : ℕ) (α : ℝ) (cfl : Prop) (β : ℝ) (z : ℂ) : Prop :=
  (bdf k z)^(α:ℂ) ∈ slitPlane ∨ cfl ∧ β < ‖bdf k z‖^α

def regularDirection (α : ℝ) (w : ℂ) : Prop :=
  w ∈ slitPlane ∧ w^(α:ℂ) ∈ slitPlane

def safePair (k : ℕ) (α : ℝ) (cfl : Prop) (β : ℝ) (x : ℂ × ℂ) : Prop :=
  regularDirection α (x.2 * factor k x.1) ∨ cfl ∧ β < ‖bdf k x.1‖^α

theorem safePair_at_one (hk : 1 ≤ k) (ha : 0 < α) (ha' : α < 2)
    (hu : ‖u‖ = 1) (hr : 0 ≤ u.re) : safePair k α cfl β (1,u) := by
  have hn := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  left
  rw [factor_one hk,mul_one]
  refine ⟨?_,power_right hn hr ha ha'⟩
  rcases hr.eq_or_lt with he|he
  · exact mem_slitPlane_iff.mpr (.inr fun hi => hn (Complex.ext (by simp [he.symm]) (by simpa using hi)))
  · exact mem_slitPlane_iff.mpr (.inl he)

theorem safePair_iff (hz : z ≠ 1) (h : bdf k z ∈ slitPlane)
    (he : (‖1-z‖:ℂ)*u = 1-z) : safePair k α cfl β (z,u) ↔ safe k α cfl β z := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  have hf : bdf k z = (‖1-z‖:ℂ) * (u*factor k z) := by
    rw [bdf_factor,← mul_assoc,he]
  rw [hf,positive_slit hp] at h
  unfold safePair regularDirection safe
  simp only [h,true_and,hf,positive_power hp]

#print axioms safePair_iff

end NonLocalLib.Application.H9Continue
