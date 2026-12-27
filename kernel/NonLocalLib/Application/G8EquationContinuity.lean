module

public import NonLocalLib.Application.G8EquationRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuity at a singular label from convergence of ball means
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.WeightedEq
open MeasureTheory Filter Topology Set Metric
open Module Interior Balls Balls.Variational
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)
variable {γ ρ W : E → ℝ} {ι : Type*} [Fintype ι] {p₀ : ι → E} {g : ι → ℝ}
local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
variable {f : Lp ℝ 2 (μ.restrict Ω) × Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)}

local notation "O" => Ω \ range p₀
local notation "J" => LinearIsometryEquiv.symm (InnerProductSpace.toDual ℝ E)

variable [Nontrivial E]

theorem at_label (Z : Label μ Ω γ z a L R) (H : Weighted μ Ω γ f.1 f.2)
    (ha : (dim:ℝ) < a+2) (he : ⇑f.1 =ᵐ[m] u) (ht : Balls.trace μ f.1 z = u z)
    (hs : 0 < s)
    (hw : ∀ {q : E} {r : ℝ}, 0 < r → r ≤ s → dist q z = r/2 →
      ∀ y ∈ ball q (r/8), |u y - u q| ≤ M * amount μ (grad μ Ω f) r z / r^dim * r) :
    ContinuousAt u z := by
  let rad := fun q => 2 * dist q z
  let A := fun q => mean μ z (rad q) f.1
  have hr : Tendsto rad (𝓝[≠] z) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa [rad] using (((continuous_id.dist (continuous_const (y:=z))).const_mul (2:ℝ )).continuousAt (x:=z)).continuousWithinAt (s:={z}ᶜ) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact mul_pos (by norm_num : (0:ℝ) < 2) (dist_pos.mpr (show q ≠ z from hq))
  have hA : Tendsto A (𝓝[≠] z) (𝓝 (u z)) := by
    rw [← ht]
    exact (to_trace Z H ha Z.positive le_rfl).1.comp hr
  have hα : 0 < a+2-dim := sub_pos.mpr ha
  have h₁ := ((tendsto_nhdsWithin_iff.mp hr).1.rpow_const (.inr hα.le)).const_mul
    (factor μ L M * energy μ Ω γ f.2)
  rw [Real.zero_rpow hα.ne',mul_zero] at h₁
  have h₂ : Tendsto (fun q => (u q - A q)^2) (𝓝[≠] z) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) _ h₁
    filter_upwards [(tendsto_nhdsWithin_iff.mp hr).2,
      (tendsto_nhdsWithin_iff.mp hr).1.eventually (gt_mem_nhds (lt_min hs Z.positive))]
      with q hp hq
    have hd : dist q z = rad q / 2 := by unfold rad; ring
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (show rad q < min s R from hq)
    exact rate Z H hp h₂.le hd he (hw hp h₁.le hd)
  have h₃ : Tendsto (fun q => u q - A q) (𝓝[≠] z) (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa [dist_zero_right,Real.norm_eq_abs,Real.sqrt_sq_eq_abs] using h₂.sqrt
  apply continuousAt_iff_punctured_nhds.mpr
  simpa only [sub_add_cancel,zero_add] using h₃.add hA

end NonLocalLib.Application.G8.WeightedEq
