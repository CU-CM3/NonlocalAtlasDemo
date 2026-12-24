module

public import NonLocalLib.Kernel.Spectral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N9 · Error uniform in the Fourier cutoff

Du and Tian, arXiv:1805.08261v2, §§4–5, Theorems 14 and 17,
https://arxiv.org/pdf/1805.08261v2

We isolate the reciprocal-symbol and orthogonal summation steps of
(5.9)–(5.10). The real variable r represents the magnitude of a nonzero
integer frequency. Signs and the factor i can be absorbed in the complex
coefficients. Viscosity is one. The supplied amplitude bounds allow separate
longitudinal and transverse projections of the same forcing.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N9

open NonLocalLib.Kernel Real

/-- Bounds on the diffusion symbol L and scalar gradient symbol b.
At low frequency we ask for the direct Taylor defects. At high frequency
we ask only for lower bounds. K is common to all retained frequencies. -/
structure Mode (δ r L b K β : ℝ) : Prop where
  frequency : 1 ≤ r
  diffusion : 0 < L
  gradient : 0 < b
  low : δ * r ≤ 1 →
    r ^ 2 ≤ K * L ∧ |r ^ 2 - L| ≤ K * δ ^ 2 * r ^ 4 ∧
    r ≤ K * b ∧ |r - b| ≤ K * δ ^ 2 * r ^ 3
  high : 1 < δ * r →
    1 ≤ K * δ ^ 2 * L ∧ 1 ≤ K * (δ ^ (1 - β) * r ^ (-β)) * b

def factor (K : ℝ) : ℝ := K ^ 2 + K + 1

def rate (δ η : ℝ) : ℝ := δ ^ min (2 : ℝ) (1 + η)

variable {K S a b δ r L β η : ℝ}

lemma factor_nonneg (hK : 0 ≤ K) : 0 ≤ factor K := by
  unfold factor
  positivity

lemma reciprocalLow (ha : 0 < a) (hb : 0 < b) (hK : 0 ≤ K) (hS : 0 ≤ S)
    (hl : a ≤ K * b) (hd : |a - b| ≤ K * S * a ^ 2) :
    |1 / b - 1 / a| ≤ factor K * S := by
  rw [div_sub_div 1 1 hb.ne' ha.ne', one_mul, mul_one, abs_div,
    abs_of_pos (mul_pos hb ha), div_le_iff₀ (mul_pos hb ha)]
  calc
    _ ≤ K * S * a ^ 2 := hd
    _ = K * S * a * a := by ring
    _ ≤ K * S * a * (K * b) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = K ^ 2 * S * (b * a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show K ^ 2 ≤ factor K by unfold factor; linarith) hS) (by positivity)

lemma reciprocalHigh (ha : 0 < a) (hb : 0 < b) (hS : 0 ≤ S)
    (ha' : 1 ≤ S * a) (hb' : 1 ≤ K * S * b) :
    |1 / b - 1 / a| ≤ factor K * S := by
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (one_div_pos.mpr hb), abs_of_pos (one_div_pos.mpr ha)]
  refine (add_le_add ((div_le_iff₀ hb).mpr hb') ((div_le_iff₀ ha).mpr ha')).trans ?_
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by unfold factor; linarith [sq_nonneg K]) hS

lemma lowWeight (hδ : 0 < δ) (hr : 1 ≤ r) (hl : δ * r ≤ 1) (η : ℝ) :
    δ ^ 2 * r ≤ rate δ η * r ^ η := by
  unfold rate
  have hr0 := zero_lt_one.trans_le hr
  rcases le_total 1 η with h | h
  · rw [min_eq_left (by linarith : (2 : ℝ) ≤ 1 + η), Real.rpow_two]
    exact mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le hr h) (sq_nonneg _)
  rw [min_eq_right (by linarith : 1 + η ≤ 2)]
  have hp := Real.rpow_le_one (mul_nonneg hδ.le hr0.le) hl (sub_nonneg.mpr h)
  calc
    δ ^ 2 * r = δ ^ ((1 + η) + (1 - η)) * r ^ (η + (1 - η)) := by
      rw [show (1 + η) + (1 - η) = 2 by ring, show η + (1 - η) = 1 by ring,
        Real.rpow_two, Real.rpow_one]
    _ = δ ^ (1 + η) * r ^ η * (δ * r) ^ (1 - η) := by
      rw [Real.rpow_add hδ, Real.rpow_add hr0, Real.mul_rpow hδ.le hr0.le]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hp

lemma highWeight (hδ : 0 < δ) (hsmall : δ ≤ 1) (hr : 1 ≤ r)
    (hh : 1 < δ * r) (hη : -β ≤ η) :
    δ ^ (1 - β) * r ^ (-β) ≤ rate δ η * r ^ η := by
  have hr0 := zero_lt_one.trans_le hr
  have hp := Real.one_le_rpow hh.le (by linarith : 0 ≤ β + η)
  calc
    _ ≤ δ ^ (1 - β) * r ^ (-β) * (δ * r) ^ (β + η) :=
      le_mul_of_one_le_right (by positivity) hp
    _ = δ ^ ((1 - β) + (β + η)) * r ^ (-β + (β + η)) := by
      rw [Real.rpow_add hδ, Real.rpow_add hr0, Real.mul_rpow hδ.le hr0.le]
      ring
    _ = δ ^ (1 + η) * r ^ η := by
      rw [show (1 - β) + (β + η) = 1 + η by ring, show -β + (β + η) = η by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ hsmall (min_le_right _ _)) (by positivity)

/-- Both reciprocal estimates have a constant independent of the mode. -/
theorem Mode.reciprocals (h : Mode δ r L b K β) (hδ : 0 < δ) (hsmall : δ ≤ 1)
    (hK : 0 ≤ K) (hβ : β ≤ 1) (hη : -β ≤ η) :
    |1 / L - 1 / r ^ 2| ≤ factor K * δ ^ 2 ∧
    |1 / b - 1 / r| ≤ factor K * rate δ η * r ^ η := by
  have hr := h.frequency
  have hr0 := zero_lt_one.trans_le hr
  rw [mul_assoc (factor K) (rate δ η)]
  rcases le_or_gt (δ * r) 1 with hl | hh
  · obtain ⟨hL, hd, hb, he⟩ := h.low hl
    constructor
    · apply reciprocalLow (sq_pos_of_pos hr0) h.diffusion hK (sq_nonneg _) hL
      exact hd.trans_eq (by ring)
    · refine le_trans (reciprocalLow hr0 h.gradient hK (S := δ ^ 2 * r)
        (by positivity) hb (he.trans_eq (by ring))) ?_
      exact mul_le_mul_of_nonneg_left (lowWeight hδ hr hl η) (factor_nonneg hK)
  · obtain ⟨hL, hb⟩ := h.high hh
    constructor
    · have hsq := one_le_pow₀ hh.le (n := 2)
      rw [mul_pow] at hsq
      exact reciprocalHigh (sq_pos_of_pos hr0) h.diffusion (sq_nonneg _) hsq hL
    · have ha : 1 ≤ δ ^ (1 - β) * r ^ (-β) * r := by
        have hp := Real.one_le_rpow hh.le (sub_nonneg.mpr hβ)
        rw [Real.mul_rpow hδ.le hr0.le] at hp
        rw [mul_assoc, ← Real.rpow_add_one hr0.ne', show -β + 1 = 1 - β by ring]
        exact hp
      refine (reciprocalHigh hr0 h.gradient (by positivity) ha hb).trans ?_
      exact mul_le_mul_of_nonneg_left (highWeight hδ hsmall hr hh hη) (factor_nonneg hK)

variable {ι V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P]

/-- A projection may reduce each amplitude. Square summation introduces no
factor depending on the number of modes. -/
theorem projectedDifference {v : ι → V} (hv : Orthonormal ℂ v) (s : Finset ι)
    (f : ι → ℂ) (m n F w : ι → ℝ) (hS : 0 ≤ S)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ F i) (hd : ∀ i ∈ s, |m i - n i| ≤ S * w i) :
    ‖Spectral.apply s v f m - Spectral.apply s v f n‖ ≤
      S * √(∑ i ∈ s, (w i * F i) ^ 2) := by
  apply le_of_sq_le_sq _ (by positivity)
  unfold Spectral.apply
  rw [← Finset.sum_sub_distrib, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [← sub_smul, ← sub_mul, ← Complex.ofReal_sub]
  rw [Spectral.norm_sq hv, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul (hd i hi) (hf i hi) (norm_nonneg _)
    ((abs_nonneg _).trans (hd i hi))) _

-- claim: N9-result-6@1
/-- A finite-mode version of Theorem 17 at viscosity one. With the same
nonzero frequencies, orthonormal synthesis and projected forcing amplitudes
bounded by F, we derive the δ² velocity and δ^min(2,1+η) pressure estimates
uniformly in the cutoff. The right-hand sides use the projected ℓ² norm and
the homogeneous Sobolev weight r^η. The direct low-frequency defects and
high-frequency lower bounds in Mode are inputs. Their derivation from the
radial kernels and identification of the synthesis with the PDE solutions
are not covered here. -/
theorem cutoffIndependent {v : ι → V} {p : ι → P}
    (hv : Orthonormal ℂ v) (hp : Orthonormal ℂ p) (s : Finset ι)
    (r L b F : ι → ℝ) (f g : ι → ℂ) (hδ : 0 < δ) (hsmall : δ ≤ 1)
    (hK : 0 ≤ K) (hβ : β ∈ Set.Ioo (-1 : ℝ) 1) (hη : -β ≤ η)
    (hmode : ∀ i ∈ s, Mode δ (r i) (L i) (b i) K β)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ F i) (hg : ∀ i ∈ s, ‖g i‖ ≤ F i) :
    ‖Spectral.apply s v f (fun i => 1 / L i) - Spectral.apply s v f (fun i => 1 / r i ^ 2)‖ ≤
        factor K * δ ^ 2 * √(∑ i ∈ s, F i ^ 2) ∧
    ‖Spectral.apply s p g (fun i => 1 / b i) - Spectral.apply s p g (fun i => 1 / r i)‖ ≤
        factor K * rate δ η * √(∑ i ∈ s, (r i ^ η * F i) ^ 2) := by
  have h (i : ι) (hi : i ∈ s) := (hmode i hi).reciprocals hδ hsmall hK hβ.2.le hη
  constructor
  · simpa only [one_mul, mul_one] using
      projectedDifference hv s f (fun i => 1 / L i) (fun i => 1 / r i ^ 2) F (fun _ => 1)
        (mul_nonneg (factor_nonneg hK) (sq_nonneg δ)) hf (fun i hi => by simpa using (h i hi).1)
  · exact projectedDifference hp s g _ _ F (fun i => r i ^ η)
      (mul_nonneg (factor_nonneg hK) (Real.rpow_nonneg hδ.le _)) hg (fun i hi => (h i hi).2)

#print axioms Mode.reciprocals
#print axioms cutoffIndependent

end NonLocalLib.Application.N9
