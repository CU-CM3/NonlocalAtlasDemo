module

public import NonLocalLib.Application.S15JumpSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# S15 · Pointwise convergence for the sign source

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), §4.4, Figure 2, p. 622.
https://doi.org/10.1093/imanum/dry011

The finite odd Fourier projections are bounded on the whole line
and converge at each point to the periodic sign, including the zero
value selected at its jumps. The uniform bound will also permit
integration against the constant horizon kernel.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S15.FourierJump
open MeasureTheory Set Real Filter Topology

variable {N : ℕ} {δ C r t : ℝ}

def sourceMode (j : ℕ) (t : ℝ) : ℝ := (4/π) * (wave j t / freq j)
def source (N : ℕ) (t : ℝ) : ℝ := ∑ j ∈ Finset.range N, sourceMode j t

lemma wave_continuous (j : ℕ) : Continuous (wave j) := by unfold wave; fun_prop

lemma sourceMode_continuous (j : ℕ) : Continuous (sourceMode j) :=
  continuous_const.mul ((wave_continuous j).div_const _)

lemma source_continuous (N : ℕ) : Continuous (source N) := by
  unfold source
  exact continuous_finsetSum _ fun j _ => sourceMode_continuous j

lemma partialWave_integrable (N : ℕ) (t : ℝ) :
    IntegrableOn (partialWave N t) (Icc (0:ℝ) 1) volume := by
  have h : Continuous (partialWave N t) := by unfold partialWave; fun_prop
  exact h.continuousOn.integrableOn_compact isCompact_Icc

lemma source_integral (N : ℕ) (t : ℝ) :
    source N t = (4/π) * ∫ r in Icc (0:ℝ) 1, partialWave N t r := by
  rw [source]
  simp only [partialWave]
  rw [integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl ?_
    intro j _
    rw [integral_mul_const]
    simp only [← pow_mul]
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num [sourceMode,freq]
    ring
  · intro j _
    have hc : Continuous (fun r : ℝ => (r^2)^j * wave j t) := by fun_prop
    exact hc.continuousOn.integrableOn_compact isCompact_Icc

lemma source_zero (ht : sin t = 0) (N : ℕ) : source N t = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have hx := wave_bound j t
  rw [ht,abs_zero,mul_zero,abs_nonpos_iff] at hx
  simp [sourceMode,hx]

lemma kernel_majorant (ht : sin t ≠ 0) :
    IntegrableOn (fun r => 5 * |kernel t r|) (Icc (0:ℝ) 1) volume :=
  (continuous_const.mul (kernel_continuous ht).abs).continuousOn.integrableOn_compact isCompact_Icc

lemma source_bound (N : ℕ) (t : ℝ) : |source N t| ≤ 5 := by
  by_cases ht : sin t = 0
  · rw [source_zero ht]
    norm_num
  rw [source_integral, abs_mul, abs_of_pos (by positivity : 0 < 4/π)]
  have hu : |∫ r in Icc (0:ℝ) 1, partialWave N t r| ≤ 5 * (π/4) := by
    rw [← kernel_abs ht, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans ?_
    exact setIntegral_mono_on (partialWave_integrable N t).abs (kernel_majorant ht)
      measurableSet_Icc (fun r hr => wave_uniform ht N r (pow_le_one₀ hr.1 hr.2))
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4/π)).trans_eq ?_
  field_simp

lemma source_limit (t : ℝ) : Tendsto (fun N => source N t) atTop (𝓝 (forcing t)) := by
  by_cases ht : sin t = 0
  · simpa only [source_zero ht,forcing,ht,lt_self_iff_false,ite_false]
      using (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))
  have h : Tendsto (fun N => ∫ r in Icc (0:ℝ) 1, partialWave N t r) atTop
      (𝓝 (∫ r in Icc (0:ℝ) 1, kernel t r)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun r => 5 * |kernel t r|) (fun N => (partialWave_integrable N t).aestronglyMeasurable)
      (kernel_majorant ht) ?_ ?_
    · intro N
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact wave_uniform ht N r (pow_le_one₀ hr.1 hr.2)
    · rw [Measure.restrict_congr_set Ico_ae_eq_Icc.symm]
      exact ae_restrict_of_forall_mem measurableSet_Ico fun _ hr => wave_limit ht hr
  have hx := h.const_mul (4/π)
  rw [kernel_integral ht,← mul_assoc,show 4/π*(π/4) = 1 by field_simp,one_mul] at hx
  simpa only [source_integral] using hx

#print axioms source_limit
#print axioms source_bound

end NonLocalLib.Application.S15.FourierJump
