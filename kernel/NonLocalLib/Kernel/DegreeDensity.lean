module

public import NonLocalLib.Kernel.RadialDegree
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A scaling identity and interior limit for mean degrees -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialGraph
open MeasureTheory Filter Topology Set Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : Measure E} [m.IsAddHaarMeasure]
    {μ : Measure E} {η : ℝ → ℝ} {ρ : E → ℝ} {M r : ℝ}

/-- A bounded density, extended by zero. The density only has to be
continuous at μ-almost every point, not across the boundary. -/
structure Density (m μ : Measure E) (ρ : E → ℝ) (M : ℝ) : Prop where
  measurable : Measurable ρ
  nonneg : ∀ x, 0 ≤ ρ x
  bound : ∀ x, ρ x ≤ M
  law : μ = m.withDensity (fun x => ENNReal.ofReal (ρ x))
  interior : ∀ᵐ x ∂μ, ContinuousAt ρ x

def mass (η : ℝ → ℝ) (m : Measure E) := ∫ z, η ‖z‖ ∂m

theorem Density.scaling (D : Density m μ ρ M) (hr : 0 < r) (x : E) :
    degree η μ (finrank ℝ E) r x = ∫ z, ρ (x + r • z) * η ‖z‖ ∂m := by
  have h := m.integral_comp_smul_of_nonneg
    (fun y => ρ (x+y) * η (dist x (x+y)/r)) r (hR := hr.le)
  have h₁ := integral_add_left_eq_self (μ := m) (fun y => ρ y * η (dist x y/r)) x
  change (∫ y, ρ (x+y) * η (dist x (x+y)/r) ∂m) = _ at h₁
  rw [h₁,smul_eq_mul] at h
  rw [degree,D.law,integral_withDensity_eq_integral_toReal_smul
    (D.measurable.ennreal_ofReal) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (D.nonneg _),smul_eq_mul]
  rw [div_eq_inv_mul,← h]
  apply integral_congr_ae
  filter_upwards with z
  simp [dist_eq_norm,norm_smul,Real.norm_of_nonneg hr.le,mul_div_cancel_left₀ _ hr.ne']

omit [FiniteDimensional ℝ E] [m.IsAddHaarMeasure] in
theorem Density.weight (D : Density m μ ρ M) (h : Profile η)
    (hi : Integrable (fun z => η ‖z‖) m) (x : E) (s : ℝ) :
    Integrable (fun z => ρ (x + s • z) * η ‖z‖) m := by
  have hm := D.measurable.comp
    (show Continuous (fun z : E => x + s • z) by fun_prop).measurable
  refine (hi.const_mul M).mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (mul_nonneg (D.nonneg _) (h.nonneg _))]
  exact mul_le_mul_of_nonneg_right (D.bound _) (h.nonneg _)

theorem Density.ceiling (D : Density m μ ρ M) (h : Profile η)
    (hi : Integrable (fun z => η ‖z‖) m) (hr : 0 < r) (x : E) :
    degree η μ (finrank ℝ E) r x ≤ M * mass η m := by
  rw [D.scaling hr,mass,← integral_const_mul]
  exact integral_mono (D.weight h hi x r) (hi.const_mul M)
    fun z => mul_le_mul_of_nonneg_right (D.bound _) (h.nonneg _)

theorem Density.interior_limit (D : Density m μ ρ M) (h : Profile η)
    (hi : Integrable (fun z => η ‖z‖) m) {ε : ℕ → ℝ}
    (he : ∀ n, 0 < ε n) (hz : Tendsto ε atTop (𝓝 0))
    {x : E} (hx : ContinuousAt ρ x) :
    Tendsto (fun n => degree η μ (finrank ℝ E) (ε n) x)
      atTop (𝓝 (mass η m * ρ x)) := by
  have hm (n : ℕ) := D.scaling (η := η) (he n) x
  simp only [hm]
  rw [mul_comm (mass η m),mass,← integral_const_mul]
  apply tendsto_integral_of_dominated_convergence (fun z => M * η ‖z‖)
  · exact fun n => (D.weight h hi _ _).aestronglyMeasurable
  · exact hi.const_mul M
  · intro n
    filter_upwards with z
    rw [Real.norm_of_nonneg (mul_nonneg (D.nonneg _) (h.nonneg _))]
    exact mul_le_mul_of_nonneg_right (D.bound _) (h.nonneg _)
  filter_upwards with z
  have ht : Tendsto (fun n => x + ε n • z) atTop (𝓝 x) := by
    simpa using (hz.smul_const z).const_add x
  exact (hx.tendsto.comp ht).mul_const _

#print axioms Density.scaling
#print axioms Density.ceiling
#print axioms Density.interior_limit
end NonLocalLib.Kernel.RadialGraph
