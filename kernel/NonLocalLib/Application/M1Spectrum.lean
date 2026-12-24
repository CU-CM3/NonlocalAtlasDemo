module

public import NonLocalLib.Kernel.DoubleWell
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.M1Spectrum

open NonLocalLib.Kernel.DoubleWell Filter Topology

section Grid

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Real Fourier multiplier of the periodic convolution difference. -/
def symbol (a : ℝ) (J : ι → ℝ) (θ : κ → ι → ℝ) (k : κ) :=
  a * ((∑ i, J i) - ∑ i, J i * Real.cos (θ k i))

omit [Fintype κ] in
theorem symbol_nonnegative {a : ℝ} {J : ι → ℝ} (ha : 0 ≤ a) (hJ : ∀ i, 0 ≤ J i)
    (θ : κ → ι → ℝ) (k : κ) : 0 ≤ symbol a J θ k := by
  apply mul_nonneg ha
  apply sub_nonneg.mpr
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hJ i) (Real.cos_le_one _)

-- claim: M1-result-2@1
/-- Lemma 3.3(i)–(ii). Given the real multiplier representation from
(3.3), Parseval in real and imaginary components, and a common injective
Fourier transform, derive positivity, self-adjointness and commutation
on the physical grid. Evenness enters through the real diagonalization
assumption. The convolution identity (iii) remains separate. -/
theorem spectralProperties {a c : ℝ} {J : ι → ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hJ : ∀ i, 0 ≤ J i) (θ : κ → ι → ℝ) (w : κ → ℝ)
    (F : (ι → ℝ) → κ → ℝ × ℝ) (hinj : Function.Injective F)
    (L D : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hP : ∀ u v, dot u v = c * ∑ k, ((F u k).1*(F v k).1 + (F u k).2*(F v k).2))
    (hL : ∀ u k, F (L u) k = symbol a J θ k • F u k)
    (hD : ∀ u k, F (D u) k = w k • F u k) :
    (∀ k, 0 ≤ symbol a J θ k) ∧ (∀ u v, dot (L u) v = dot (L v) u) ∧
      (∀ u, 0 ≤ dot (L u) u) ∧ (∀ u, L (D u) = D (L u)) := by
  refine ⟨symbol_nonnegative ha hJ θ, fun u v => ?_, fun u => ?_, fun u => ?_⟩
  · rw [hP, hP]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [hL, hL]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · rw [hP]
    refine mul_nonneg hc (Finset.sum_nonneg fun k _ => ?_)
    rw [hL]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_assoc, ← sq, ← mul_add]
    exact mul_nonneg (symbol_nonnegative ha hJ θ k) (by positivity)
  · apply hinj
    funext k
    rw [hL, hD, hD, hL]
    exact smul_comm _ _ _
#print axioms spectralProperties

end Grid

/-- Multiplier at squared wave number represented as k²; k may be a norm. -/
def gaussian (δ k : ℝ) := (1 - Real.exp (δ^2 / 4 * -(k^2))) / (δ^2 / 4)

theorem gaussian_bound {δ : ℝ} (hδ : 0 < δ) (k : ℝ) :
    0 ≤ gaussian δ k ∧ gaussian δ k ≤ k^2 := by
  have hd : 0 < δ^2 / 4 := by positivity
  constructor
  · exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hd.le (neg_nonpos.mpr (sq_nonneg k))))) hd.le
  · apply (div_le_iff₀ hd).2
    linarith only [Real.add_one_le_exp (δ^2 / 4 * -(k^2))]

theorem gaussian_limit (k : ℝ) :
    Tendsto (fun δ => gaussian δ k) (𝓝[>] 0) (𝓝 (k^2)) := by
  have hs : Tendsto (fun δ : ℝ => δ^2 / 4) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi (0 : ℝ)) (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).pow 2).div_const 4
    · filter_upwards [self_mem_nhdsWithin] with δ h
      exact ne_of_gt (by change 0 < δ at h; positivity)
  have h := ((Real.hasDerivAt_exp _).comp (0 : ℝ)
    ((hasDerivAt_id' (0 : ℝ)).mul_const (-(k^2)))).tendsto_slope_zero
  have hh := (h.comp hs).neg
  simp only [Function.comp_def, zero_add, zero_mul, Real.exp_zero, one_mul, neg_neg,
    smul_eq_mul, ← neg_div, neg_sub, ← div_eq_inv_mul] at hh
  exact hh

-- claim: M1-result-5@1
/-- Proposition 5.1 in Fourier variables at any fixed point x. Given an
absolutely summable Laplacian series, pass the periodized Gaussian multiplier
through the sum as δ tends to zero. Here u j is the real contribution of
mode j at x. The Fourier representation, identification of the two operators,
and smoothness implying the summability hypothesis remain external. -/
theorem gaussianSeries {ι : Type*} (k u : ι → ℝ)
    (hu : Summable fun j => (k j)^2 * |u j|) :
    Tendsto (fun δ => ∑' j, gaussian δ (k j) * u j) (𝓝[>] 0)
      (𝓝 (∑' j, (k j)^2 * u j)) := by
  apply tendsto_tsum_of_dominated_convergence hu
    (fun j => (gaussian_limit (k j)).mul_const (u j))
  filter_upwards [self_mem_nhdsWithin] with δ hδ j
  obtain ⟨ha, hb⟩ := gaussian_bound hδ (k j)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
#print axioms gaussianSeries

end NonLocalLib.Application.M1Spectrum
