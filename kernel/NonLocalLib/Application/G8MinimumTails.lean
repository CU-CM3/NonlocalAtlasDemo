module

public import NonLocalLib.Application.G8MinimumNecessity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute continuity on shrinking label balls
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}


open scoped ContDiff
variable {γ : E → ℝ} {a b s L R : ℝ} {ι : Type*} {p : ι → E}

variable [μ.IsAddHaarMeasure] [Nontrivial E]

theorem tails {f : E → ℝ} (ho : IsOpen Ω) (hf : IntegrableOn f Ω μ) (hz : z ∈ Ω) :
    Tendsto (fun r => ∫ x in ball z r, f x ∂μ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨R,hR,h⟩ := Metric.isOpen_iff.mp ho z hz
  let M := Ω.indicator f
  have hM : Integrable M μ := hf.integrable_indicator ho.measurableSet
  have ht : Tendsto (fun r => ∫ x, (ball z r).indicator M x ∂μ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ _ : E, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖M x‖)
      (Eventually.of_forall fun _ => (hM.indicator measurableSet_ball).aestronglyMeasurable)
      (Eventually.of_forall fun r => Eventually.of_forall fun x => ?_) hM.norm ?_
    · by_cases hx : x ∈ ball z r <;> simp [hx]
    have hne : ∀ᵐ x ∂μ, x ≠ z := by simp [ae_iff]
    filter_upwards [hne] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (dist_pos.mpr hx))] with r hr
    exact (indicator_of_notMem (show x ∉ ball z r from
      not_lt.mpr (mem_Iio.mp hr).le) M).symm
  rw [integral_zero] at ht
  apply ht.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with r hr
  rw [integral_indicator measurableSet_ball]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact indicator_of_mem (h (ball_subset_ball (mem_Iio.mp hr).le hx)) f

theorem local_cost (Z : Label μ Ω γ z a L R) (H : Weighted μ Ω γ u G)
    (ha : (finrank ℝ E : ℝ) < a+2) (ht : trace μ u z = 0)
    (hr : 0 < r) (hr' : r ≤ R) :
    (∫ x in ball z r, u x^2 ∂μ) ≤
      decayC μ a L * r^(a+2) * energy μ (ball z r) γ G := by
  have h : Label μ (ball z r) γ z a L r :=
    ⟨hr,Z.majorant,Subset.rfl,fun t h₁ h₂ => Z.singular t h₁ (h₂.trans hr')⟩
  exact zero_mass h (restrict_w H (Z.subset hr')) ha ht hr le_rfl

end NonLocalLib.Application.G8.Balls.Variational
