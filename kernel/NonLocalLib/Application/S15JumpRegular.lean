module

public import NonLocalLib.Application.S15JumpModes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# S15 · An absolutely summable correction

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), §4.4, Figure 2, p. 622.
https://doi.org/10.1093/imanum/dry011

The splitting removes exactly the Fourier series of the analytic
sign term. For any fixed positive horizon, all sufficiently large
correction amplitudes are bounded by a constant times the inverse
square of the frequency.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S15.FourierJump
open MeasureTheory Set Real Filter Topology

variable {N : ℕ} {δ C r t : ℝ}

def amplitude (δ C : ℝ) (j : ℕ) :=
  (4/π) / C * (1 / freq j) * (ratio δ j / (1 - ratio δ j))

def regularMode (δ C : ℝ) (j : ℕ) (t : ℝ) := amplitude δ C j * wave j t

def regularSum (δ C : ℝ) (N : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range N, regularMode δ C j t

def correction (δ C : ℝ) (t : ℝ) := ∑' j, regularMode δ C j t

def solution (δ C : ℝ) (t : ℝ) := forcing t / C + correction δ C t

def splitApprox (δ C : ℝ) (N : ℕ) (t : ℝ) := forcing t / C + regularSum δ C N t

lemma regularMode_continuous (δ C : ℝ) (j : ℕ) : Continuous (regularMode δ C j) :=
  continuous_const.mul (wave_continuous j)

lemma regularMode_bound (δ C : ℝ) (j : ℕ) (t : ℝ) : ‖regularMode δ C j t‖ ≤ |amplitude δ C j| := by
  rw [regularMode,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

lemma amplitude_estimate (hδ : 0 < δ) (hC : 0 < C) {j : ℕ}
    (hj : 2 ≤ freq j * δ) :
    |amplitude δ C j| ≤ (4/π) / C * (2/δ) * (1 / freq j ^ 2) := by
  have hf := freq_pos j
  have h₁ := ratio_bound hδ j
  have h₂ : 1/2 ≤ 1 - ratio δ j := by
    have hx := h₁.trans (one_div_le_one_div_of_le (by norm_num) hj)
    linarith [(abs_le.mp hx).2]
  have h₃ : 0 < 1 - ratio δ j := sub_pos.mpr (ratio_lt hδ j)
  have hv : |ratio δ j / (1-ratio δ j)| ≤ (1/(freq j * δ)) / (1/2) := by
    rw [abs_div,abs_of_pos h₃]
    exact (div_le_div_of_nonneg_right h₁ h₃.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) h₂)
  rw [amplitude,abs_mul,abs_of_pos (by positivity : 0 < (4/π) / C * (1 / freq j))]
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_
  field_simp

lemma freq_lower (j : ℕ) : (j:ℝ) ≤ freq j := by
  unfold freq
  linarith [Nat.cast_nonneg (α := ℝ) j]

lemma absolute (hδ : 0 < δ) (hC : 0 < C) : Summable (fun j => |amplitude δ C j|) := by
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left
    ((4/π) / C * (2/δ))
  refine Summable.of_norm_bounded_eventually hs ?_
  rw [Nat.cofinite_eq_atTop]
  have ht : Tendsto (fun j : ℕ => (j:ℝ)*δ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hδ
  filter_upwards [ht.eventually (eventually_ge_atTop 2), eventually_gt_atTop 0] with j hj hn
  have he := hj.trans (mul_le_mul_of_nonneg_right (freq_lower j) hδ.le)
  rw [Real.norm_eq_abs, abs_abs]
  refine (amplitude_estimate hδ hC he).trans ?_
  have hp : 0 < (j:ℝ) := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ hp.le (freq_lower j) _)) (by positivity)

lemma regular_uniform (hδ : 0 < δ) (hC : 0 < C) :
    TendstoUniformly (regularSum δ C) (correction δ C) atTop :=
  tendstoUniformly_tsum_nat (absolute hδ hC) (regularMode_bound δ C)

lemma continuous_correction (hδ : 0 < δ) (hC : 0 < C) : Continuous (correction δ C) :=
  continuous_tsum (regularMode_continuous _ _) (absolute hδ hC) (regularMode_bound δ C)

lemma direct_split (hδ : 0 < δ) (hC : 0 < C) (N : ℕ) (t : ℝ) :
    direct δ C N t = source N t / C + regularSum δ C N t := by
  rw [direct,source,Finset.sum_div,regularSum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hr := sub_pos.mpr (ratio_lt hδ j)
  have hf := freq_pos j
  unfold directMode sourceMode regularMode amplitude
  field_simp
  ring

lemma split_uniform (hδ : 0 < δ) (hC : 0 < C) :
    TendstoUniformly (splitApprox δ C) (solution δ C) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp (regular_uniform hδ hC) ε hε] with N hN
  intro t
  rw [solution,splitApprox,dist_add_left]
  exact hN t

lemma direct_limit (hδ : 0 < δ) (hC : 0 < C) (t : ℝ) :
    Tendsto (fun N => direct δ C N t) atTop (𝓝 (solution δ C t)) := by
  simp only [direct_split hδ hC,solution]
  exact ((source_limit t).div_const C).add ((regular_uniform hδ hC).tendsto_at t)

lemma direct_bound (hδ : 0 < δ) (hC : 0 < C) (N : ℕ) (t : ℝ) :
    |direct δ C N t| ≤ 5 / C + ∑' j, |amplitude δ C j| := by
  rw [direct_split hδ hC]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_of_pos hC]
    exact div_le_div_of_nonneg_right (source_bound _ _) hC.le
  · rw [← Real.norm_eq_abs,regularSum]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ =>
      regularMode_bound δ C j t)).trans ((absolute hδ hC).sum_le_tsum _
        (fun _ _ => abs_nonneg _)))

#print axioms absolute
#print axioms split_uniform
#print axioms direct_limit
#print axioms direct_bound

end NonLocalLib.Application.S15.FourierJump
