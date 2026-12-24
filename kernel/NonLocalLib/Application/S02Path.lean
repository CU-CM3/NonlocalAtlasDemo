module

public import NonLocalLib.Application.S02Fourier
public import NonLocalLib.Kernel.Truncation
import Mathlib.Tactic.Positivity

/-!
# Du–Yang (2016), Remark 2, (2.18), p. 1905

Compare a finite nonlocal Fourier solution to the full periodic local
solution in normalized Haar L². The zero mode is removed. The projection
may also retain modes outside the prescribed cutoff.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S02
open NonLocalLib.Kernel NonLocalLib.Kernel.Symbol AddCircle Set Real MeasureTheory Filter Topology

attribute [local instance] period_pos

/-- Fourier coordinates of data on the normalized circle. -/
def coeff (f : Periodic) (n : ℤ) := AddCircle.fourierCoeff f n

theorem expansion (f : Periodic) : HasSum (fun n => coeff f n • wave n) f :=
  AddCircle.hasSum_fourier_series_L2 f

/-- The infinite local equation on every mode, with the prescribed mean zero.
At mode zero the equation also imposes compatibility of the load. -/
structure LocalBalance (u f : Periodic) : Prop where
  mean : coeff u 0 = 0
  equation : ∀ n : ℤ, (n : ℂ) ^ 2 * coeff u n = coeff f n

variable {ρ : ℝ → ℝ} {u f : Periodic} {s : Finset ℤ} {N δ : ℝ}

theorem LocalBalance.projection (h : LocalBalance u f) (hs : (0 : ℤ) ∉ s) :
    localSolution s (coeff f) = load s (coeff u) := by
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; contradiction)
  rw [← h.equation n, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_intCast, ← mul_assoc, one_div,
    inv_mul_cancel₀ (pow_ne_zero _ hn0), one_mul]

/-- Separate model error on retained modes from truncation on omitted ones. -/
theorem compareFull (H : Normalized ρ) (hρ : AntitoneOn ρ (Ioc (0 : ℝ) 1))
    (hδ : 0 < δ) (hs : (0 : ℤ) ∉ s) (h : LocalBalance u f)
    (b : Periodic) {B : ℝ} (hB : 0 ≤ B)
    (tail : ∀ n ∉ s, ‖coeff u n‖ ≤ B * ‖coeff b n‖) :
    ‖nonlocalSolution ρ δ s (coeff f) - u‖ ≤ δ ^ 2 / 2 * ‖f‖ + B * ‖b‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (localSolution s (coeff f)) _).trans ?_
  apply add_le_add
  · apply (uniformSpectralError H hρ hδ s hs (coeff f)).trans
    exact mul_le_mul_of_nonneg_left (Spectral.partial_norm_le orthogonal (expansion f) s)
      (by positivity)
  · rw [h.projection hs, norm_sub_rev]
    exact Spectral.tail_le orthogonal (expansion u) (expansion b) s hB tail

-- claim: S02-remark-2@1
/-- First estimate of (2.18) with the explicit full-load constant, assuming
the local equation in Fourier form and the exact Galerkin inverse. The cutoff
need not be tied to the interaction radius. -/
theorem quadraticCutoff (H : Normalized ρ) (hρ : AntitoneOn ρ (Ioc (0 : ℝ) 1))
    (hδ : 0 < δ) (hs : (0 : ℤ) ∉ s) (h : LocalBalance u f) (hN : 0 < N)
    (cutoff : ∀ n : ℤ, n ≠ 0 → |(n : ℝ)| ≤ N → n ∈ s) :
    ‖nonlocalSolution ρ δ s (coeff f) - u‖ ≤ (δ ^ 2 / 2 + 1 / N ^ 2) * ‖f‖ := by
  rw [add_mul]
  apply compareFull H hρ hδ hs h f (by positivity)
  intro n hn
  by_cases hn0 : n = 0
  · subst n
    rw [h.mean, norm_zero]
    positivity
  have hbig : N < |(n : ℝ)| := lt_of_not_ge fun hle => hn (cutoff n hn0 hle)
  rw [← h.equation n, norm_mul, norm_pow, ← Complex.ofReal_intCast,
    Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
  refine le_mul_of_one_le_left (norm_nonneg _) ?_
  rw [one_div, inv_mul_eq_div, one_le_div (by positivity : 0 < N ^ 2)]
  exact pow_le_pow_left₀ hN.le hbig.le 2
#print axioms quadraticCutoff

-- claim: S02-remark-2@1
/-- Exponential alternative in (2.18) for explicit exponentially weighted
square-summable Fourier data, represented by b in L². No inference from an
unspecified notion of analyticity is made. -/
theorem exponentialCutoff (H : Normalized ρ) (hρ : AntitoneOn ρ (Ioc (0 : ℝ) 1))
    (hδ : 0 < δ) (hs : (0 : ℤ) ∉ s) (h : LocalBalance u f) {c : ℝ} (hc : 0 < c)
    (b : Periodic) (weight : ∀ n : ℤ, ‖coeff u n‖ ≤ exp (-c * |(n : ℝ)|) * ‖coeff b n‖)
    (cutoff : ∀ n : ℤ, n ≠ 0 → |(n : ℝ)| ≤ N → n ∈ s) :
    ‖nonlocalSolution ρ δ s (coeff f) - u‖ ≤ δ ^ 2 / 2 * ‖f‖ + exp (-c * N) * ‖b‖ := by
  apply compareFull H hρ hδ hs h b (by positivity)
  intro n hn
  by_cases hn0 : n = 0
  · subst n
    rw [h.mean, norm_zero]
    positivity
  have hbig : N < |(n : ℝ)| := lt_of_not_ge fun hle => hn (cutoff n hn0 hle)
  exact (weight n).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hbig.le (neg_nonpos.mpr hc.le))) (norm_nonneg _))
#print axioms exponentialCutoff

-- claim: S02-remark-2@1
/-- Asymptotic compatibility for arbitrary joint paths. The discrete solutions
are exact Fourier inverses. The local L² solution satisfies the mode equations.
There is no relation between the two limiting rates. -/
theorem spectralPath {ι : Type*} {l : Filter ι}
    (H : Normalized ρ) (hρ : AntitoneOn ρ (Ioc (0 : ℝ) 1)) (h : LocalBalance u f)
    (d R : ι → ℝ) (modes : ι → Finset ℤ) (hd : Tendsto d l (𝓝 0))
    (hdp : ∀ᶠ i in l, 0 < d i) (hR : Tendsto R l atTop)
    (hs : ∀ᶠ i in l, (0 : ℤ) ∉ modes i)
    (hcut : ∀ᶠ i in l, ∀ n : ℤ, n ≠ 0 → |(n : ℝ)| ≤ R i → n ∈ modes i) :
    Tendsto (fun i => nonlocalSolution ρ (d i) (modes i) (coeff f)) l (𝓝 u) := by
  have one : Tendsto (fun i => 1 / R i ^ 2) l (𝓝 0) := by
    simpa [Function.comp_def, one_div, inv_pow] using (tendsto_inv_atTop_zero.comp hR).pow 2
  have bound : Tendsto (fun i => (d i ^ 2 / 2 + 1 / R i ^ 2) * ‖f‖) l (𝓝 0) := by
    simpa using (((hd.pow 2).div_const 2).add one).mul_const ‖f‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) _ bound
  filter_upwards [hdp, hs, hcut, hR.eventually (eventually_gt_atTop 0)] with i hp hi hc hr
  exact quadraticCutoff H hρ hp hi h hr hc
#print axioms spectralPath

end NonLocalLib.Application.S02
