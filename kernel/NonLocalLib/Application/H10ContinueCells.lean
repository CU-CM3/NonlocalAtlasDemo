module

public import NonLocalLib.Application.H10ContinuePowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H10 · Cell estimates underlying Lemma 2.2

For decreasing densities the point where the slope equals its average
gives a one-dimensional covariance proof. For increasing densities
the next time cell controls the right endpoint of the current one.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H10Continue
open MeasureTheory Set Real NonLocalLib.Kernel.CaputoCell NonLocalLib.Kernel.L1Formula

variable {α β t a b c ρ : ℝ}

/-- Decreasing and increasing factors give a nonpositive covariance.
The proof does not require continuity at either endpoint. -/
theorem cell_decreasing (hα : 0 < α) (hα' : α < 1) (hβ : 0 < β) (hβ' : β ≤ 1)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ t) :
    (∫ s in a..b, kernel α t s * density β s) ≤
      (∫ s in a..b, kernel α t s) * ((power β b - power β a)/(b-a)) := by
  have hf : ContinuousOn (power β) (Icc a b) :=
    (continuousOn_id.rpow_const (fun _ _ => Or.inr hβ.le)).div_const _
  obtain ⟨x, hx, hx'⟩ := exists_hasDerivAt_eq_slope (power β) (density β) hab hf
    (fun s hs => density_deriv hβ (ha.trans_lt hs.1))
  have hnt := cell_integrable hα' hβ ((ha.trans_lt hab).trans_le hb) ha hab.le hb
  have hf₁ := integrable_kernel (t := t) (a := a) (b := b) hα'
  have hg₁ := density_integrable (a := a) (b := b) hβ
  let d := density β x
  let k := kernel α t x
  have key (s : ℝ) (hs : s ∈ Ioo a b) :
      kernel α t s * density β s - kernel α t s * d ≤
      k * density β s - k * d := by
    have leD {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : density β v ≤ density β u :=
      div_le_div_of_nonneg_right (rpow_le_rpow_of_nonpos hu huv (sub_nonpos.mpr hβ'))
        (Gamma_pos_of_pos hβ).le
    have leK {u v : ℝ} (huv : u ≤ v) (hv : v < t) : kernel α t u ≤ kernel α t v :=
      rpow_le_rpow_of_nonpos (sub_pos.mpr hv) (sub_le_sub_left huv _) (neg_nonpos.mpr hα.le)
    rw [← mul_sub, ← mul_sub]
    rcases le_total s x with h | h
    · exact mul_le_mul_of_nonneg_right (leK h (hx.2.trans_le hb))
        (sub_nonneg.mpr (leD (ha.trans_lt hs.1) h))
    · exact mul_le_mul_of_nonpos_right (leK h (hs.2.trans_le hb))
        (sub_nonpos.mpr (leD (ha.trans_lt hx.1) h))
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hab.le
    (hnt.sub (hf₁.mul_const d)) ((hg₁.const_mul k).sub intervalIntegrable_const) key
  rw [intervalIntegral.integral_sub hnt (hf₁.mul_const d),
    intervalIntegral.integral_sub (hg₁.const_mul k) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const, density_integral hβ, smul_eq_mul] at h
  have he : (b-a) * d = power β b - power β a := by
    unfold d
    rw [hx', mul_div_cancel₀ _ (sub_pos.mpr hab).ne']
  rw [show (b-a) * (k*d) = k * ((b-a)*d) by ring, he, sub_self, sub_nonpos] at h
  exact hx' ▸ h

/-- Increasing densities use exactly one adjacent step ratio. -/
theorem cell_increasing (hα : α < 1) (hβ : 1 ≤ β)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ t) (hbc : b < c)
    (hr : b-a ≤ ρ * (c-b)) :
    (∫ s in a..b, kernel α t s * density β s) ≤
      (∫ s in a..b, kernel α t s) * (ρ * ((power β c - power β b)/(b-a))) := by
  have hp := zero_lt_one.trans_le hβ
  have hd {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : density β u ≤ density β v :=
    div_le_div_of_nonneg_right (rpow_le_rpow hu huv (sub_nonneg.mpr hβ))
      (Gamma_pos_of_pos hp).le
  have hρ := pos_of_mul_pos_left ((sub_pos.mpr hab).trans_le hr) (sub_pos.mpr hbc).le
  have hbc' : (c-b) * density β b ≤ power β c - power β b := by
    have h := intervalIntegral.integral_mono_on hbc.le
      (intervalIntegrable_const (c := density β b)) (density_integrable hp)
      (fun _ hx => hd (ha.trans hab.le) hx.1)
    rwa [intervalIntegral.integral_const, smul_eq_mul, density_integral hp] at h
  have hdb : density β b ≤ ρ * ((power β c - power β b)/(b-a)) := by
    rw [← mul_div_assoc, le_div_iff₀ (sub_pos.mpr hab)]
    exact (mul_le_mul_of_nonneg_left hr (density_nonneg hp (ha.trans hab.le))).trans
      (by rw [show density β b * (ρ * (c-b)) = ρ * ((c-b) * density β b) by ring]
          exact mul_le_mul_of_nonneg_left hbc' hρ.le)
  rw [← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hab.le
    (cell_integrable hα hp ((ha.trans_lt hab).trans_le hb) ha hab.le hb)
    ((integrable_kernel hα).mul_const _) (fun s hs => mul_le_mul_of_nonneg_left
      ((hd (ha.trans hs.1.le) hs.2.le).trans hdb)
      (rpow_nonneg (sub_nonneg.mpr (hs.2.le.trans hb)) _))

/-- The L1 coefficient in A2 is precisely the normalized mass of
the kernel on a cell, with the derivative increment left outside. -/
theorem normalized_mass {t : ℕ → ℝ} {j k : ℕ} (ha : α < 1) (ht : t k < t (k+1)) (d : ℝ) :
    ((∫ s in t k..t (k+1), kernel α (t j) s) * (d/(t (k+1)-t k))) / Gamma (1-α) =
      weight α t j k * d := by
  have hp := sub_pos.mpr ha
  have hm := sub_pos.mpr ht
  have hG := Gamma_pos_of_pos hp
  rw [intervalIntegral.integral_of_le ht.le, mass ha ht.le, weight,
    show (2:ℝ)-α = 1-α+1 by ring, Gamma_add_one hp.ne']
  field_simp

end NonLocalLib.Application.H10Continue
