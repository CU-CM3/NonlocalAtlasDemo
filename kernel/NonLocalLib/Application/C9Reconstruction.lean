module

public import NonLocalLib.Application.C9Composition
public import NonLocalLib.Application.C10Laplacian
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

/-- The Riesz transform is specified by the multiplier on p. 8. -/
def transformed (s : ℝ) (u : R → ℝ) (j : Fin n) (ξ : R) :=
  -Complex.I * (unitCoord ξ j : ℂ) * 𝓕 (toC (partialRiesz s u j)) ξ

def contractedRiesz (s : ℝ) (u : R → ℝ) (x : R) := ∑ j, 𝓕⁻ (transformed s u j) x

def radialSource (s : ℝ) (u : R → ℝ) (ξ : R) :=
  (((2*π*‖ξ‖)^s : ℝ) : ℂ) * 𝓕 (toC u) ξ

theorem transformed_int [NeZero n] (hs : 0 < s) (lt : s < 1)
    (d : ContDiff ℝ ∞ u) (c : HasCompactSupport u) (j : Fin n) :
    Integrable (transformed s u j) := by
  have a : Integrable (𝓕 (toC (partialRiesz s u j))) := componentTransform hs lt d c _
  have m : Measurable (fun ξ : R => -Complex.I * (unitCoord ξ j : ℂ)) := by
    unfold unitCoord
    fun_prop
  apply a.norm.mono' (m.aestronglyMeasurable.mul a.1)
  filter_upwards with ξ
  rw [Pi.mul_apply,norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,
    Complex.norm_real,unitCoord,norm_div,norm_norm]
  apply mul_le_of_le_one_left (norm_nonneg _)
  by_cases h : ξ = 0
  · simp [h]
  exact (div_le_one (norm_pos_iff.mpr h)).mpr (PiLp.norm_apply_le ξ j)

theorem sum_transform [NeZero n] (hs : 0 < s) (lt : s < 1)
    (d : ContDiff ℝ ∞ u) (c : HasCompactSupport u) (ξ : R) :
    ∑ j, transformed s u j ξ = radialSource s u ξ := by
  by_cases h : ξ = 0
  · simp [h,transformed,unitCoord,radialSource,Real.zero_rpow hs.ne']
  have b := norm_pos_iff.mpr h
  have eq (j) : positiveSymbol s ξ j =
      Complex.I * (((2*π*‖ξ‖)^s : ℝ) : ℂ) * unitCoord ξ j := by
    unfold positiveSymbol unitCoord
    rw [Real.mul_rpow (by positivity) b.le,Real.rpow_sub_one b.ne']
    push_cast
    field_simp
  calc
    _ = -Complex.I^2 * (∑ j, (unitCoord ξ j : ℂ)^2) * radialSource s u ξ := by
      simp only [Finset.mul_sum,Finset.sum_mul,transformed,partial_transform hs lt d c,
        eq,radialSource]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [Complex.I_sq,sumUnit ξ h]; ring

theorem inverse_radial [NeZero n] (hs : 0 < s) (lt : s < 1)
    (d : ContDiff ℝ ∞ u) (c : HasCompactSupport u) :
    Integrable (radialSource s u) ∧ contractedRiesz s u = 𝓕⁻ (radialSource s u) := by
  rw [show radialSource s u = fun ξ => ∑ j, transformed s u j ξ from
    (funext (sum_transform hs lt d c)).symm]
  refine ⟨integrable_finsetSum _ (fun j _ => transformed_int hs lt d c j),?_⟩
  funext x
  simp only [contractedRiesz,Real.fourierInv_eq_fourier_neg,← phaseIntegral,Finset.mul_sum]
  exact (integral_finsetSum _ (fun j _ => phaseInt (-x) (transformed_int hs lt d c j))).symm

theorem continuous_frac [NeZero n] (hs : 0 < s) (lt : s < 1)
    (hd : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    Continuous (frac s u) := by
  obtain ⟨L,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hd.continuous
  let m := fun z : R => majorant (Module.finrank ℝ R) 1 s L B ‖z‖
  have hi : Integrable m := majorant_integrable hs lt _ _ _
  have he (x z : R) : ‖rad s u x z‖ ≤ m z := by
    rw [rad,norm_mul,weight,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    unfold m
    rw [majorant,one_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    split
    · simpa using hl.norm_sub_le (x+z) x
    · exact (norm_sub_le _ _).trans ((add_le_add (hB _) (hB _)).trans_eq (two_mul B).symm)
  have h := hd.continuous
  have hm (x : R) : Measurable (rad s u x) := by unfold rad weight; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro x
  exact tendsto_integral_filter_of_dominated_convergence m
    (Eventually.of_forall fun y => (hm y).aestronglyMeasurable)
    (Eventually.of_forall fun y => ae_of_all _ (he y)) hi (ae_of_all _ fun z => by
      have ht : Continuous (fun y => rad s u y z) := by unfold rad; fun_prop
      exact ht.continuousAt)

/-- The sum of transforms has an L¹ representative, obtained from
the physical first-difference integral, as well as a uniform bound. -/
theorem contraction_int [NeZero n] (hs : 0 < s) (lt : s < 1)
    (d : ContDiff ℝ ∞ u) (c : HasCompactSupport u) :
    Integrable (contractedRiesz s u) ∧ Continuous (contractedRiesz s u) ∧
    ∃ B, ∀ x, ‖contractedRiesz s u x‖ ≤ B := by
  obtain ⟨a,e⟩ := inverse_radial hs lt d c
  rw [e]
  refine ⟨?_,?_,∫ ξ, ‖radialSource s u ξ‖,fun x => ?_⟩
  · have jump := schwartzJumps hs lt (c.toSchwartzMap d)
    have hi : Integrable (toC (frac s u)) :=
      (radInt d.continuous.measurable jump).integral_prod_left.ofReal
    have hu := d.continuous.integrable_of_hasCompactSupport (μ:=volume) c
    have nz : lapConst n s ≠ 0 := fun h => by
      have p := lapNegative (n:=n) hs lt
      rw [h,Complex.zero_re] at p
      exact lt_irrefl _ p
    let q : ℂ := (↑((2*π)^s) : ℂ) / lapConst n s
    have hn : q ≠ 0 := div_ne_zero (by exact_mod_cast (show (2*π)^s ≠ 0 by positivity)) nz
    have eq : radialSource s u =ᵐ[volume] fun ξ => q * 𝓕 (toC (frac s u)) ξ := by
      filter_upwards [nonzero] with ξ hξ
      rw [radialSource,fracSymbol d.continuous.measurable hu jump hξ,
        Real.mul_rpow (by positivity) (norm_nonneg _),Complex.ofReal_mul]
      unfold q
      field_simp
    have hj : Integrable (𝓕 (toC (frac s u))) := by
      apply (a.const_mul q⁻¹).congr
      filter_upwards [eq] with ξ hξ
      rw [hξ,inv_mul_cancel_left₀ hn]
    apply (hi.const_mul q).congr
    filter_upwards with x
    rw [← hi.fourierInv_fourier_eq hj (continuous_frac hs lt d c).ofReal.continuousAt,
      Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq_fourier_neg,← phaseIntegral,
      ← phaseIntegral,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [eq] with ξ hξ
    rw [hξ]
    ring
  · simp_rw [show 𝓕⁻ (radialSource s u) =
      fun x => 𝓕 (radialSource s u) (-x) from funext fun _ => Real.fourierInv_eq_fourier_neg ..]
    exact (continuousTransform a).comp continuous_neg
  rw [Real.fourierInv_eq_fourier_neg,← phaseIntegral]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul,phaseNorm,one_mul]

end NonLocalLib.Application.C9
