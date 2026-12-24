module

public import NonLocalLib.Application.N2ElasticData

/-!
# N2 · The second-moment measure

A bounded angular observable is integrable even if the underlying
unweighted interaction density fails to have finite mass.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module NonLocalLib.Kernel.Isotropic
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.N2.Elastic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℝ → ℝ}

local notation "d" => (finrank ℝ E : ℝ)
local notation "b" => stdOrthonormalBasis ℝ E
local notation "I" => Fin (finrank ℝ E)


theorem moment_finite (p : Profile E k) : IsFiniteMeasure (momentLaw E k) :=
  isFiniteMeasure_withDensity_ofReal p.finite.hasFiniteIntegral

theorem law_integral (p : Profile E k) (f : E → ℝ) :
    (∫ z, f z ∂momentLaw E k) = ∫ z, k ‖z‖ * ‖z‖ ^ 2 * f z := by
  rw [momentLaw, integral_withDensity_eq_integral_toReal_smul₀
    p.finite.aemeasurable.ennreal_ofReal (Filter.Eventually.of_forall
      fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg
    (p.nonneg _ (norm_nonneg _)) (sq_nonneg _))]

theorem law_integrable (p : Profile E k) (f : E → ℝ) :
    Integrable f (momentLaw E k) ↔ Integrable (fun z => k ‖z‖ * ‖z‖ ^ 2 * f z) volume := by
  rw [momentLaw, integrable_withDensity_iff_integrable_smul₀'
    p.finite.aemeasurable.ennreal_ofReal (Filter.Eventually.of_forall
      fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg
    (p.nonneg _ (norm_nonneg _)) (sq_nonneg _))]

theorem moment_total (p : Profile E k) : (momentLaw E k).real Set.univ = d := by
  simpa only [integral_const, smul_eq_mul, mul_one, p.normalized] using
    law_integral p (fun _ => 1)

omit [BorelSpace E] [MeasurableSpace E] in
theorem probe_zero (i j : I) : probe i j (0:E) = 0 := by
  simp [probe]

theorem probe_measurable (i j : I) : Measurable (probe (E := E) i j) := by
  unfold probe
  exact ((continuous_const.inner continuous_id).mul
    (continuous_const.inner continuous_id)).measurable.div
      (continuous_norm.pow 2).measurable

omit [BorelSpace E] [MeasurableSpace E] in
theorem probe_bound (i j : I) (z : E) : |probe i j z| ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz, probe_zero]
  rw [probe, abs_div, abs_of_nonneg (sq_nonneg ‖z‖), abs_mul,
    div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)), one_mul, sq]
  have bound (l : I) : |⟪b l,z⟫| ≤ ‖z‖ := by
    simpa only [(b).orthonormal.1, one_mul] using abs_real_inner_le_norm (b l) z
  exact mul_le_mul (bound i) (bound j) (abs_nonneg _) (norm_nonneg _)

end NonLocalLib.Application.N2.Elastic
