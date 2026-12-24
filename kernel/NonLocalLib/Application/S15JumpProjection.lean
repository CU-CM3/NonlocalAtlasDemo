module

public import NonLocalLib.Application.S15JumpOrthogonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# S15 · Fourier coefficients before and after the split

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), §4.4, Figure 2, p. 622.
https://doi.org/10.1093/imanum/dry011

The computed solutions and the two right-hand sides are projected
with the same rule. The second right-hand side is the moving average
of the first.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S15.FourierJump
open MeasureTheory Set Real Filter Topology

variable {N : ℕ} {δ C r t : ℝ}

def loadCoeff (j : ℕ) := (4/π) / freq j
def directCoeff (δ C : ℝ) (j : ℕ) := loadCoeff j / (C * (1 - ratio δ j))
def averagedCoeff (δ : ℝ) (j : ℕ) := loadCoeff j * ratio δ j

lemma source_polynomial (N : ℕ) : source N = polynomial loadCoeff N := by
  funext t
  refine Finset.sum_congr rfl ?_
  intro j _
  unfold sourceMode loadCoeff
  ring

lemma direct_polynomial (δ C : ℝ) (N : ℕ) : direct δ C N = polynomial (directCoeff δ C) N := by
  funext t
  refine Finset.sum_congr rfl ?_
  intro j _
  unfold directMode directCoeff sourceMode loadCoeff
  ring

lemma regular_polynomial (δ C : ℝ) (N : ℕ) :
    regularSum δ C N = polynomial (amplitude δ C) N := rfl

lemma averaged_polynomial (hδ : 0 < δ) (N : ℕ) :
    average δ (source N) = polynomial (averagedCoeff δ) N := by
  funext t
  rw [source_polynomial]
  unfold polynomial
  rw [average_sum δ t N (fun j x => loadCoeff j * wave j x)
    (fun j => continuous_const.mul (wave_continuous j))]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hs := wave_eigenvalue hδ j t
  rw [average,integral_const_mul, mul_div_assoc, ← average, hs, averagedCoeff]
  exact (mul_assoc _ _ _).symm

lemma source_average_limit (δ : ℝ) (t : ℝ) :
    Tendsto (fun N => average δ (source N) t) atTop (𝓝 (average δ forcing t)) := by
  unfold average
  apply Tendsto.div_const
  refine tendsto_integral_of_dominated_convergence
    (fun _ => (5:ℝ)) ?_ ?_ ?_ ?_
  · exact fun n => ((source_continuous n).comp
      (continuous_const.add continuous_id)).aestronglyMeasurable
  · exact integrableOn_const
  · exact fun n => Eventually.of_forall fun _ => source_bound n _
  · exact Eventually.of_forall fun _ => source_limit _

lemma source_average_bound (hδ : 0 < δ) (N : ℕ) (t : ℝ) :
    |average δ (source N) t| ≤ 5 := by
  have hi : IntegrableOn (fun z => source N (t+z)) (Icc (-δ) δ) volume :=
    ((source_continuous N).comp
      (continuous_const.add continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  rw [average,abs_div,abs_of_pos (by positivity : 0 < 2*δ), div_le_iff₀ (by positivity)]
  have h : (∫ _ in Icc (-δ) δ, (5:ℝ)) = 5 * (2*δ) := by
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc,max_eq_left (by linarith)]
    ring
  rw [← h]
  exact abs_integral_le_integral_abs.trans
    (integral_mono hi.abs (integrable_const _) (fun _ => source_bound _ _))

lemma source_expansion : Expansion forcing loadCoeff := by
  refine identify (B := 5) ?_ ?_
  · intro n t
    rw [← source_polynomial]
    exact source_bound n t
  · intro t
    simp only [← source_polynomial]
    exact source_limit t

lemma solution_expansion (hδ : 0 < δ) (hC : 0 < C) :
    Expansion (solution δ C) (directCoeff δ C) := by
  refine identify (B := 5 / C + ∑' j, |amplitude δ C j|) ?_ ?_
  · intro n t
    rw [← direct_polynomial]
    exact direct_bound hδ hC n t
  · intro t
    simp only [← direct_polynomial]
    exact direct_limit hδ hC t

lemma correction_expansion (hδ : 0 < δ) (hC : 0 < C) :
    Expansion (correction δ C) (amplitude δ C) := by
  refine identify (B := ∑' j, |amplitude δ C j|) ?_ (regular_uniform hδ hC).tendsto_at
  intro N t
  rw [← Real.norm_eq_abs,← regular_polynomial,regularSum]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ =>
    regularMode_bound δ C j t)).trans ((absolute hδ hC).sum_le_tsum _
      (fun _ _ => abs_nonneg _)))

lemma average_expansion (hδ : 0 < δ) :
    Expansion (average δ forcing) (averagedCoeff δ) := by
  refine identify (B := 5) ?_ ?_
  · intro N t
    rw [← averaged_polynomial hδ]
    exact source_average_bound hδ N t
  · intro t
    simp only [← averaged_polynomial hδ]
    exact source_average_limit δ t

theorem projections (hδ : 0 < δ) (hC : 0 < C) (N : ℕ) :
    source N = oddProjection N forcing ∧
    direct δ C N = oddProjection N (solution δ C) ∧
    average δ (source N) = oddProjection N (average δ forcing) ∧
    regularSum δ C N = oddProjection N (correction δ C) :=
  ⟨(source_polynomial N).trans (source_expansion.projection N).symm,
    (direct_polynomial _ _ _).trans ((solution_expansion hδ hC).projection N).symm,
    (averaged_polynomial hδ _).trans ((average_expansion hδ).projection N).symm,
    (regular_polynomial _ _ _).trans ((correction_expansion hδ hC).projection N).symm⟩

#print axioms source_expansion
#print axioms projections

end NonLocalLib.Application.S15.FourierJump
