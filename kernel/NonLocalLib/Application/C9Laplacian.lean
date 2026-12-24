module

public import NonLocalLib.Application.C9Composition
public import NonLocalLib.Application.C10PotentialDistribution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff NNReal ENNReal Convolution

namespace NonLocalLib.Application.C9

variable {n : ℕ} {s : ℝ} {u : Space n → ℝ}

local notation "R" => Space n

open NonLocalLib.Kernel
open NonLocalLib.Application.C10.Inversion hiding riesz
open NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional NonLocalLib.Kernel.Increment
open scoped FourierTransform Real SchwartzMap

variable {v : Space n → ℝ}

/-- Pairing with an inverse Fourier integral, using the sign convention
of footnote 1. -/
theorem invPair {f g : R → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, 𝓕⁻ f x * g x) = ∫ ξ, f ξ * 𝓕 g (-ξ) := by
  simp_rw [Real.fourierInv_eq_fourier_neg]
  rw [← integral_neg_eq_self (fun ξ => f ξ * 𝓕 g (-ξ)) volume]
  simp only [neg_neg]
  rw [← flipPair hf.comp_neg hg]
  have eq (x : R) : 𝓕 f (-x) = 𝓕 (fun y => f (-y)) x := by
    rw [← phaseIntegral,← phaseIntegral,← integral_neg_eq_self
      (fun z => phase (-x) z * f z) volume]
    simp [phase]
  simp only [eq]

theorem invProd [NeZero n] (hs : 0 < s) (lt : s < 1)
    (d : ContDiff ℝ ∞ u) (c : HasCompactSupport u)
    (h : ContDiff ℝ ∞ v) (k : HasCompactSupport v) (j : Fin n) :
    let U := toC (partialRiesz s u j)
    let V := toC (partialRiesz s v j)
    Integrable (fun ξ => 𝓕 U ξ * 𝓕 V (-ξ)) ∧
    (-(fractionalAction s (partialRiesz s u j) (axis j) v) : ℂ) =
      ∫ ξ, 𝓕 U ξ * 𝓕 V (-ξ) := by
  intro U V
  have gu := partial_integrable hs lt d c j
  have gv := partial_integrable hs lt h k j
  have hi : Integrable U := gu.1.ofReal
  have hj : Integrable V := gv.1.ofReal
  have a : Integrable (𝓕 U) := componentTransform hs lt d c _
  have b : Integrable (𝓕 V) := componentTransform hs lt h k _
  have vc : Continuous V :=
    (continuous_const.inner (𝕜:=ℝ) (smoothContinuous hs lt h k)).ofReal
  have e (ξ : R) : ‖𝓕 V (-ξ)‖ ≤ ∫ y, ‖V y‖ := by
    rw [← phaseIntegral]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul,phaseNorm,one_mul]
  constructor
  · have m := continuousTransform hi
    have n := (continuousTransform hj).comp continuous_neg
    apply (a.norm.mul_const (∫ y, ‖V y‖)).mono' (m.mul n).aestronglyMeasurable
    filter_upwards with ξ
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_left (e ξ) (norm_nonneg _)
  rw [← pairParseval hi hj vc b,(outer_pair hs lt gu.1 j h k).2,Complex.ofReal_neg,neg_neg,
    ← integral_complex_ofReal]
  simp only [U,V,toC,Complex.ofReal_mul]

def frequencyLaplace (s : ℝ) (u : R → ℝ) (ξ : R) :=
  (((2 * Real.pi * ‖ξ‖) ^ (2*s) : ℝ) : ℂ) * 𝓕 (toC u) ξ

theorem laplace_integrable (hs : 0 < s) (lt : s < 1)
    (d : ContDiff ℝ ∞ u) (c : HasCompactSupport u) : Integrable (frequencyLaplace s u) := by
  have hm : HasCompactSupport (toC u) := c.comp_left (g:=Complex.ofRealCLM) (map_zero _)
  have h : ContDiff ℝ ∞ (toC u) := Complex.ofRealCLM.contDiff.comp d
  let f := hm.toSchwartzMap h
  have a := (origin d c).1
  have b : Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖𝓕 (toC u) ξ‖) := by
    change Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖𝓕 ⇑f ξ‖)
    simpa only [SchwartzMap.fourier_coe] using
      (𝓕 f : SchwartzMap R ℂ).integrable_pow_mul volume 2
  have m : Continuous (frequencyLaplace s u) := by
    have r : Continuous (fun ξ : R => (2 * Real.pi * ‖ξ‖) ^ (2*s)) :=
      (continuous_const.mul continuous_norm).rpow_const (fun _ => Or.inr (by positivity))
    exact r.ofReal.mul (continuousTransform
      (h.continuous.integrable_of_hasCompactSupport hm))
  apply ((a.norm.add b).const_mul ((2*Real.pi)^(2*s))).mono' m.aestronglyMeasurable
  filter_upwards with ξ
  rw [frequencyLaplace,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    Real.mul_rpow (by positivity) (norm_nonneg _),mul_assoc,Pi.add_apply]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖ξ‖ 1 with q | q
  · exact le_add_of_le_of_nonneg (mul_le_of_le_one_left (norm_nonneg _)
      (Real.rpow_le_one (norm_nonneg _) q (by positivity))) (by positivity)
  apply le_add_of_nonneg_of_le (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le q (by norm_num; linarith)

theorem contracted (hs : 0 < s) (ξ : R) :
    (∑ j : Fin n, positiveSymbol s ξ j * positiveSymbol s (-ξ) j) =
      ((2 * Real.pi * ‖ξ‖) ^ (2 * s) : ℝ) := by
  by_cases hz : ξ = 0
  · simp [hz,positiveSymbol,Real.zero_rpow (show 2*s ≠ 0 by positivity)]
  have b := norm_pos_iff.mpr hz
  have eq (j) : positiveSymbol s ξ j =
      Complex.I * (((2*Real.pi*‖ξ‖)^s : ℝ) : ℂ) * unitCoord ξ j := by
    unfold positiveSymbol unitCoord
    rw [Real.mul_rpow (by positivity) b.le,Real.rpow_sub_one b.ne']
    push_cast
    field_simp
  simp only [opposite,mul_neg,Finset.sum_neg_distrib,eq,← sq,mul_pow]
  rw [← Finset.mul_sum,sumUnit ξ hz,mul_one,Complex.I_sq,two_mul s,
    Real.rpow_add (by positivity) s s,Complex.ofReal_mul]
  ring

theorem duality_total [NeZero n] (hs : 0 < s) (lt : s < 1)
    (d : ContDiff ℝ ∞ u) (c : HasCompactSupport u)
    (h : ContDiff ℝ ∞ v) (k : HasCompactSupport v) :
    (∫ x, 𝓕⁻ (frequencyLaplace s u) x * (v x : ℂ)) =
      -(∑ j, fractionalAction s (partialRiesz s u j) (axis j) v : ℝ) := by
  let A := fun j ξ => 𝓕 (toC (partialRiesz s u j)) ξ * 𝓕 (toC (partialRiesz s v j)) (-ξ)
  have eq (ξ : R) : frequencyLaplace s u ξ * 𝓕 (toC v) (-ξ) = ∑ j, A j ξ := by
    simp only [A,partial_transform hs lt d c,partial_transform hs lt h k,
      frequencyLaplace,← contracted hs ξ,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have b : Integrable (toC v) := (h.continuous.integrable_of_hasCompactSupport k).ofReal
  change (∫ x, 𝓕⁻ (frequencyLaplace s u) x * toC v x) = _
  rw [invPair (laplace_integrable hs lt d c) b]
  simp_rw [eq]
  rw [integral_finsetSum _ (fun j _ => (invProd hs lt d c h k j).1),
    Complex.ofReal_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun j _ => (invProd hs lt d c h k j).2.symm)

-- claim: C9-t1-3@1
/-- Theorem 1.3, (1) and (6), arXiv:1403.7942v2, pp. 1, 3, 5, 15.
The first derivatives are L¹ and L² representatives of the normalized
weak derivative. For each one the outer Riesz potential exists almost
everywhere and is locally integrable. The negative sum of the second
actions on every smooth compact test is exactly the inverse Fourier
definition of the fractional Laplacian. This includes dimension one. -/
theorem iteratedDerivative [NeZero n] (hs : 0 < s) (lt : s < 1)
    (d : ContDiff ℝ ∞ u) (c : HasCompactSupport u) :
    Integrable (frequencyLaplace s u) ∧
    (∀ j, Integrable (partialRiesz s u j) ∧ MemLp (partialRiesz s u j) 2 volume ∧
      LocallyIntegrable (potential s (partialRiesz s u j)) volume ∧
      (∀ᵐ x ∂volume, Integrable (fun y =>
        riesz n s (gammaRiesz n (1-s)) (x-y) * partialRiesz s u j y)) ∧
      ∀ v : R → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
        fractionalAction s u (axis j) v = ∫ x, partialRiesz s u j x * v x) ∧
    ∀ v : R → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      (∀ j, Integrable (fun x => potential s (partialRiesz s u j) x * fderiv ℝ v x (axis j))) ∧
      (∫ x, 𝓕⁻ (frequencyLaplace s u) x * (v x : ℂ)) =
        -(∑ j, fractionalAction s (partialRiesz s u j) (axis j) v : ℝ) := by
  refine ⟨laplace_integrable hs lt d c,?_,fun _ h k => ⟨fun j =>
    (outer_pair hs lt (partial_integrable hs lt d c j).1 j h k).1,duality_total hs lt d c h k⟩⟩
  intro j
  obtain ⟨a,b⟩ := partial_integrable hs lt d c j
  obtain ⟨l,p⟩ := potentialLocal hs lt a
  refine ⟨a,b,?_,?_,fun _ h k => (partial_test hs lt d c j h k).2.2⟩
  · change LocallyIntegrable (fun x => potential s (partialRiesz s u j) x) volume
    simp_rw [potential_eq hs]
    exact l.smul (factor n s)
  filter_upwards [p] with x hx
  apply (hx.const_mul (factor n s)).congr
  filter_upwards with y
  simp only [riesz,factor_eq hs,C10.Inversion.riesz,smul_eq_mul,mul_assoc,
    show -((n:ℝ)-1+s) = 1-(n:ℝ)-s by ring]

#print axioms iteratedDerivative

end NonLocalLib.Application.C9
