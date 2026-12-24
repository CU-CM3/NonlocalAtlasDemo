module

public import NonLocalLib.Application.N9ProjectionLow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N9 · Uniform Fourier multiplier estimates

Du and Tian, arXiv:1805.08261v2 (2019), pp. 9–16.
https://arxiv.org/pdf/1805.08261v2

The same constant applies to both radial symbols for every nonzero mode
and every horizon. The inverse estimates include the large-horizon case.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N9.LocalLimit
open MeasureTheory Set Real Filter Topology NonLocalLib.Application.N9.FixedHorizon

variable {d : ℕ} {δ β ν η t a b : ℝ} {q g ω w : ℝ → ℝ}

variable {r K L : ℝ}

lemma Data.laplace_envelope (H : Data d ω w β) (hδ : 0 < δ) (hr : 0 < r) :
    (1 - (δ*r)^2 / 2) * r^2 ≤ laplace d ω δ r ∧ laplace d ω δ r ≤ r^2 := by
  have h := H.diffusion_low (mul_pos hδ hr).le
  unfold laplace
  rw [le_div_iff₀ (by positivity : 0 < δ^2), div_le_iff₀ (by positivity : 0 < δ^2)]
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

lemma Data.gradient_envelope (H : Data d ω w β) (hδ : 0 < δ) (hr : 0 < r) :
    (1 - (δ*r)^2 / 2) * r ≤ LocalLimit.gradient d w δ r ∧ LocalLimit.gradient d w δ r ≤ r := by
  have h := H.gradient_low (mul_pos hδ hr).le
  unfold LocalLimit.gradient
  rw [le_div_iff₀ hδ, div_le_iff₀ hδ]
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

lemma low_comparison {x X : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (hh : t ≤ 1)
    (hK : 2 ≤ K) (h : (1 - t^2/2) * x ≤ X ∧ X ≤ x) :
    0 < X ∧ x ≤ K * X ∧ |x - X| ≤ K * t^2 * x := by
  have h1 := mul_le_mul_of_nonneg_right (pow_le_one₀ ht hh (n := 2)) hx.le
  have h2 : x/2 ≤ X := by linarith only [h1,h.1]
  have hX : 0 < X := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr h.2)]
  have h3 := mul_le_mul_of_nonneg_right hK (mul_nonneg (sq_nonneg t) hx.le)
  exact ⟨hX, (by linarith only [h2,mul_le_mul_of_nonneg_right hK hX.le]),
    by linarith only [h.1,h3,mul_nonneg (sq_nonneg t) hx.le]⟩

lemma Data.low_bounds (H : Data d ω w β) (hδ : 0 < δ) (hr : 0 < r) (hK : 2 ≤ K)
    (hh : δ * r ≤ 1) :
    0 < laplace d ω δ r ∧ 0 < LocalLimit.gradient d w δ r ∧
      r^2 ≤ K * laplace d ω δ r ∧ |r^2 - laplace d ω δ r| ≤ K * δ^2 * r^4 ∧
      r ≤ K * LocalLimit.gradient d w δ r ∧ |r - LocalLimit.gradient d w δ r| ≤ K * δ^2 * r^3 := by
  have hd := low_comparison (sq_pos_of_pos hr) (mul_pos hδ hr).le hh hK
    (H.laplace_envelope hδ hr)
  have hg := low_comparison hr (mul_pos hδ hr).le hh hK (H.gradient_envelope hδ hr)
  exact ⟨hd.1,hg.1,hd.2.1,hd.2.2.trans_eq (by ring),hg.2.1,hg.2.2.trans_eq (by ring)⟩

lemma scaling (hδ : 0 < δ) (hr : 0 < r) (β : ℝ) :
    δ ^ (1 - β) * r ^ (-β) * ((δ*r)^β / δ) = 1 := by
  rw [rpow_sub hδ, rpow_one, rpow_neg hr.le, mul_rpow hδ.le hr.le]
  field_simp

lemma Data.high_bounds (H : Data d ω w β) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ δ r : ℝ, 0 < δ → 0 < r → 1 < δ * r →
      1 ≤ K * δ^2 * laplace d ω δ r ∧
        1 ≤ K * (δ ^ (1 - β) * r ^ (-β)) * LocalLimit.gradient d w δ r := by
  obtain ⟨L,hL,hD⟩ := diffusion_lower H.diffusion
  obtain ⟨B,hB,hG⟩ := gradient_lower H.gradient
  let A := angular d / (4 * π)
  have hA : 0 < A := div_pos (angular_pos d) (by positivity)
  let K := max 2 (max (A * L)⁻¹ (A * B)⁻¹)
  have h2 : 2 ≤ K := le_max_left _ _
  have hK : 0 < K := by linarith
  have hl : (A * L)⁻¹ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hb : (A * B)⁻¹ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  rw [inv_le_iff_one_le_mul₀ (by positivity : 0 < A * L)] at hl
  rw [inv_le_iff_one_le_mul₀ (by positivity : 0 < A * B)] at hb
  refine ⟨K,h2,?_⟩
  intro δ r hδ hr hh
  constructor
  · have h := (mul_le_mul_of_nonneg_left (hD _ hh.le) hA.le).trans
      (unitDiff_compare H.diffusion d (δ*r))
    apply (hl.trans (mul_le_mul_of_nonneg_left h hK.le)).trans_eq
    unfold laplace
    field_simp
  · have h := (mul_le_mul_of_nonneg_left (hG _ hh.le) hA.le).trans
      (unitGrad_compare H.gradient d (mul_pos hδ hr).le)
    calc
      1 ≤ K * (A * B) := hb
      _ = K * (A * B) * (δ ^ (1 - β) * r ^ (-β) * ((δ*r)^β / δ)) := by
        rw [scaling hδ hr, mul_one]
      _ = K * (δ ^ (1 - β) * r ^ (-β)) * (A * (B * (δ*r)^β) / δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hδ.le) (by positivity)

/-- The low and high mode hypotheses of the reciprocal estimate follow
from the radial kernels, uniformly for all positive horizons. -/
theorem Data.uniform (H : Data d ω w β) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ δ r, 0 < δ → 1 ≤ r →
      Mode δ r (laplace d ω δ r) (LocalLimit.gradient d w δ r) K β := by
  obtain ⟨K,hK,hhigh⟩ := H.high_bounds
  refine ⟨K,hK,?_⟩
  intro δ r hδ hr
  have hr' := zero_lt_one.trans_le hr
  have hp : 0 < laplace d ω δ r ∧ 0 < LocalLimit.gradient d w δ r := by
    rcases le_or_gt (δ*r) 1 with h|h
    · have h0 := H.low_bounds hδ hr' hK h
      exact ⟨h0.1,h0.2.1⟩
    · have h0 := hhigh δ r hδ hr' h
      have hp : 0 < K := by linarith
      exact ⟨pos_of_mul_pos_right (zero_lt_one.trans_le h0.1) (by positivity),
        pos_of_mul_pos_right (zero_lt_one.trans_le h0.2) (by positivity)⟩
  exact ⟨hr,hp.1,hp.2,fun h => (H.low_bounds hδ hr' hK h).2.2,hhigh δ r hδ hr'⟩

theorem all_horizons (h : Mode δ r L b K β) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hβ : β ∈ Ioo (-1 : ℝ) 1) (hη : -β ≤ η) :
    |1 / L - 1 / r ^ 2| ≤ factor K * δ ^ 2 ∧
    |1 / b - 1 / r| ≤ factor K * rate δ η * r ^ η := by
  rcases le_or_gt δ 1 with hsmall | hlarge
  · exact h.reciprocals hδ hsmall hK hβ.2.le hη
  have hr := h.frequency
  have hr0 := zero_lt_one.trans_le hr
  have hh := hlarge.trans_le (le_mul_of_one_le_right hδ.le hr)
  obtain ⟨hL,hb⟩ := h.high hh
  constructor
  · have hsq := one_le_pow₀ hh.le (n := 2)
    rw [mul_pow] at hsq
    exact reciprocalHigh (sq_pos_of_pos hr0) h.diffusion (sq_nonneg _) hsq hL
  · have he : 1 - β ≤ min (2 : ℝ) (1 + η) :=
      le_min (by linarith [hβ.1]) (by linarith)
    have ha : 1 ≤ δ ^ (1 - β) * r ^ (-β) * r := by
      have hp := Real.one_le_rpow hh.le (sub_nonneg.mpr hβ.2.le)
      rw [Real.mul_rpow hδ.le hr0.le] at hp
      rw [mul_assoc, ← Real.rpow_add_one hr0.ne', show -β + 1 = 1 - β by ring]
      exact hp
    apply (reciprocalHigh hr0 h.gradient (by positivity) ha hb).trans
    rw [mul_assoc (factor K) (rate δ η)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le hlarge.le he)
      (Real.rpow_le_rpow_of_exponent_le hr hη) (by positivity) (Real.rpow_nonneg hδ.le _))
      (factor_nonneg hK)

#print axioms Data.uniform
#print axioms all_horizons

end NonLocalLib.Application.N9.LocalLimit
