module

public import NonLocalLib.Application.S15JumpSource
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# S15 · Constant-kernel Fourier modes

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), §4.4, Figure 2, p. 622.
https://doi.org/10.1093/imanum/dry011

The positive kernel mass is denoted by C. Keeping it explicit covers
both the Section 4.1 normalization and a doubled operator. The
multiplier follows from the actual integral over the interaction
interval.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S15.FourierJump
open MeasureTheory Set Real Filter Topology

variable {N : ℕ} {δ C r t : ℝ}

def average (δ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ z in Icc (-δ) δ, u (t+z)) / (2*δ)

def diffusion (δ C : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ := C * (u t - average δ u t)

def ratio (δ : ℝ) (j : ℕ) := sin (freq j * δ) / (freq j * δ)

def directMode (δ C : ℝ) (j : ℕ) (t : ℝ) :=
  sourceMode j t / (C * (1 - ratio δ j))

def direct (δ C : ℝ) (N : ℕ) (t : ℝ) := ∑ j ∈ Finset.range N, directMode δ C j t

lemma ratio_abs_lt (hδ : 0 < δ) (j : ℕ) : |ratio δ j| < 1 := by
  have he := mul_pos (freq_pos j) hδ
  rw [ratio, abs_div, div_lt_iff₀ (abs_pos.mpr he.ne'), one_mul]
  exact abs_sin_lt_abs he.ne'

lemma ratio_lt (hδ : 0 < δ) (j : ℕ) : ratio δ j < 1 :=
  (le_abs_self _).trans_lt (ratio_abs_lt hδ j)

lemma ratio_bound (hδ : 0 < δ) (j : ℕ) : |ratio δ j| ≤ 1 / (freq j * δ) := by
  have he := mul_pos (freq_pos j) hδ
  rw [ratio,abs_div,abs_of_pos he]
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) he.le

lemma directMode_continuous (δ C : ℝ) (j : ℕ) : Continuous (directMode δ C j) :=
  (sourceMode_continuous j).div_const _

lemma direct_continuous (δ C : ℝ) (N : ℕ) : Continuous (direct δ C N) :=
  continuous_finsetSum _ fun j _ => directMode_continuous _ _ j

lemma wave_periodic (j : ℕ) : Function.Periodic (wave j) (2*π) := by
  intro x
  rw [wave,wave,mul_add,freq_cast, sin_add_nat_mul_two_pi]

lemma wave_eigenvalue (hδ : 0 < δ) (j : ℕ) (t : ℝ) :
    average δ (wave j) t = ratio δ j * wave j t := by
  let F (z : ℝ) := -cos (freq j * (t+z)) / freq j
  have hj := freq_pos j
  have hd (z : ℝ) : HasDerivAt F (wave j (t+z)) z := by
    unfold F wave
    convert (((((hasDerivAt_id' z).const_add t).const_mul (freq j)).cos).neg.div_const
      (freq j)) using 1
    field_simp
  have hc : Continuous (fun z => wave j (t+z)) :=
    (wave_continuous j).comp (continuous_const.add continuous_id)
  rw [average,integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (neg_le_self hδ.le), intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
      (hc.intervalIntegrable _ _)]
  unfold F ratio wave
  rw [← sub_eq_add_neg,mul_sub,mul_add,cos_add,cos_sub]
  field_simp
  ring

lemma directMode_equation (hδ : 0 < δ) (hC : 0 < C) (j : ℕ) (t : ℝ) :
    diffusion δ C (directMode δ C j) t = sourceMode j t := by
  let A := (4/π) / freq j / (C * (1 - ratio δ j))
  have he : directMode δ C j = fun x => A * wave j x := by
    funext x
    unfold A directMode sourceMode
    ring
  have ha : average δ (fun x => A * wave j x) t = A * average δ (wave j) t := by
    rw [average,integral_const_mul,average]
    ring
  rw [diffusion,he,ha,wave_eigenvalue hδ]
  have hm := sub_pos.mpr (ratio_lt hδ j)
  have hf := freq_pos j
  unfold A sourceMode
  field_simp

lemma average_sum (δ t : ℝ) (N : ℕ) (u : ℕ → ℝ → ℝ) (hu : ∀ j, Continuous (u j)) :
    average δ (fun x => ∑ j ∈ Finset.range N, u j x) t =
      ∑ j ∈ Finset.range N, average δ (u j) t := by
  simp only [average]
  rw [integral_finsetSum, Finset.sum_div]
  intro j _
  exact ((hu j).comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
    isCompact_Icc

lemma direct_equation (hδ : 0 < δ) (hC : 0 < C) (N : ℕ) (t : ℝ) :
    diffusion δ C (direct δ C N) t = source N t := by
  unfold diffusion direct
  rw [average_sum _ _ _ _ (directMode_continuous δ C),
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => directMode_equation hδ hC j t)

#print axioms wave_eigenvalue
#print axioms direct_equation

end NonLocalLib.Application.S15.FourierJump
