module

public import NonLocalLib.Application.G8InteriorAverages
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost everywhere recovery by annular averages
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : E → Y} {P : E → Y}
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)

omit [BorelSpace E] in
theorem volume_pos (μ : Measure E) [μ.IsAddHaarMeasure] : 0 < μ.real (ball 0 1) :=
  ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne

theorem integral_scaled (μ : Measure E) [μ.IsAddHaarMeasure] (P : E → Y)
    (hr : 0 < r) (x : E) :
    (∫ y, P (coord x r y) ∂μ) = r^dim • ∫ z, P z ∂μ := by
  exact (integral_sub_right_eq_self (μ:=μ) (fun z => P (r⁻¹ • z)) x).trans
    (μ.integral_comp_inv_smul_of_nonneg P hr.le)

theorem weight_int (hr : 0 < r) (x : E) :
    (∫ y, weight (coord x r y) ∂μ) = r^dim * mass μ := integral_scaled μ weight hr x

variable [Nontrivial E] [CompleteSpace Y]

theorem average_points (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r => avg μ g r x) (𝓝[>] 0) (𝓝 (mass μ • g x)) := by
  obtain ⟨M,hM⟩ := weight_smooth.continuous.bounded_above_of_compact_support
    (weight_compact (E:=E))
  have hm := mass_pos μ
  have hV := volume_pos μ
  filter_upwards [(Besicovitch.vitaliFamily μ).ae_tendsto_average_norm_sub hg.locallyIntegrable]
    with x hx
  let ψ := fun r y => (r^dim * mass μ)⁻¹ * weight (coord x r y)
  have hs : Tendsto (fun r => ∫ y, ψ r y • g y ∂μ) (𝓝[>] 0) (𝓝 (g x)) := by
    apply tendsto_integral_smul_of_tendsto_average_norm_sub (M*vol₁/mass μ)
      (hx.comp (Besicovitch.tendsto_filterAt μ x))
    · exact Eventually.of_forall fun _ => hg.integrableOn
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      change 0 < r at hr
      unfold ψ
      rw [integral_const_mul,weight_int hr,inv_mul_cancel₀ (by positivity)]
    · filter_upwards [self_mem_nhdsWithin] with r hr
      intro y hy
      by_contra hn
      exact hy (by simp [ψ,(vanish_large (coord_out hr (mt (@ball_subset_closedBall E _ x r y) hn))).1])
    · filter_upwards [self_mem_nhdsWithin] with r hr
      intro y
      change 0 < r at hr
      have h := hM (coord x r y)
      rw [Real.norm_eq_abs] at h
      unfold ψ
      rw [abs_mul,abs_of_pos (show 0 < (r^dim * mass μ)⁻¹ by positivity),
        Measure.addHaar_real_closedBall _ _ hr.le]
      field_simp
      exact h
  apply (hs.const_smul (mass μ)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  unfold ψ avg
  simp_rw [← smul_smul,integral_smul,smul_smul]
  congr 1
  field_simp

end NonLocalLib.Application.G8.Interior
