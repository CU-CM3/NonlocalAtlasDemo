module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
# G6 · Stability of row normalization in spectral clustering

García Trillos and Slepčev, arXiv:1508.01928v1, PDF pp. 10
and 36–37. This is a comparison model. The archived copy of the
author manuscript was unavailable for digest comparison.
-/

public section
namespace NonLocalLib.Application.G6Rows
open MeasureTheory Filter Topology NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Only the reference row needs a lower bound. The convention
for a zero estimated row is normalization to zero. -/
theorem row_bound (x y : E) {m : ℝ} (hy : m ≤ ‖y‖) :
    m * ‖normalize x - normalize y‖ ≤ 2 * ‖x-y‖ := by
  have hn : ‖normalize x‖ ≤ 1 := by
    by_cases h : x = 0
    · simp [h]
    · exact (norm_normalize h).le
  have he : ‖y‖ • (normalize x - normalize y) =
      (‖y‖-‖x‖) • normalize x + (x-y) := by
    rw [smul_sub, sub_smul, norm_smul_normalize, norm_smul_normalize]
    abel
  calc
    _ ≤ ‖y‖ * ‖normalize x - normalize y‖ :=
      mul_le_mul_of_nonneg_right hy (norm_nonneg _)
    _ = ‖‖y‖ • (normalize x - normalize y)‖ := by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    _ ≤ 2 * ‖x-y‖ := by
      rw [he]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
      linarith [mul_le_of_le_one_right (abs_nonneg (‖x‖-‖y‖)) hn, abs_norm_sub_norm_le x y]

-- claim: G6-t1-5@1
/-- After transport to a common probability space, L² convergence
of the spectral rows implies L² convergence of the normalized rows
under a uniform positive lower bound on the continuum row norm.
No lower bound for the sample rows is used. The spectral limit,
transport maps and identification of cluster measures remain inputs. -/
theorem normalized_limit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (U : ℕ → X → E) (u : X → E) {m : ℝ}
    (hm : 0 < m) (hu : ∀ᵐ x ∂μ, m ≤ ‖u x‖)
    (hi : ∀ n, Integrable (fun x => ‖U n x-u x‖^2) μ)
    (hn : ∀ n, Integrable (fun x => ‖normalize (U n x)-normalize (u x)‖^2) μ)
    (ht : Tendsto (fun n => ∫ x, ‖U n x-u x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖normalize (U n x)-normalize (u x)‖^2 ∂μ)
      atTop (𝓝 0) := by
  have h := ht.const_mul (4 / m^2)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => integral_nonneg fun _ => sq_nonneg _) ?_
  intro n
  change _ ≤ 4 / m^2 * (∫ x, ‖U n x-u x‖^2 ∂μ)
  rw [← integral_const_mul]
  apply integral_mono_ae (hn n) ((hi n).const_mul _)
  filter_upwards [hu] with x hx
  have he := pow_le_pow_left₀ (mul_nonneg hm.le (norm_nonneg _)) (row_bound (U n x) _ hx) 2
  rw [mul_pow, mul_pow] at he
  change ‖normalize (U n x)-normalize (u x)‖^2 ≤ 4 / m^2 * ‖U n x-u x‖^2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

#print axioms normalized_limit

end NonLocalLib.Application.G6Rows
