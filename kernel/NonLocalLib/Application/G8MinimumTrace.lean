module

public import NonLocalLib.Application.G8MinimumWeighted
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous point traces on the weighted graph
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

local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
local notation "𝓕" => Lp E 2 m

namespace Scale
variable (W : Scale μ Ω)

variable [Nontrivial E] [μ.IsAddHaarMeasure] {a L R : ℝ} {z : E}

structure Site (z : E) where
  a : ℝ
  L : ℝ
  R : ℝ
  large : (finrank ℝ E : ℝ) < a+2
  localWeight : Label μ Ω W.γ z a L R

theorem tendsto_mean (Z : W.Site z) (x : W.graph) :
    Tendsto (fun r => mean μ z r x.val.1) (𝓝[>] 0) (𝓝 (trace μ x.val.1 z)) :=
  (to_trace Z.localWeight (W.weighted x.property) Z.large Z.localWeight.positive le_rfl).1

def linearTrace (Z : W.Site z) : W.graph →ₗ[ℝ] ℝ where
  toFun x := trace μ x.val.1 z
  map_add' := by
    intro x y
    apply tendsto_nhds_unique (W.tendsto_mean Z (x+y))
    apply ((W.tendsto_mean Z x).add (W.tendsto_mean Z y)).congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds Z.localWeight.positive)] with r hr
    have h := Z.localWeight.subset (mem_Iio.mp hr).le
    let := finite μ z r
    have ha := (restrict_square (Lp.memLp x.val.1) h).integrable (by norm_num)
    have hb := (restrict_square (Lp.memLp y.val.1) h).integrable (by norm_num)
    change mean μ z r x.val.1 + mean μ z r y.val.1 = mean μ z r (x.val.1 + y.val.1 : 𝓥)
    rw [mean,mean,mean,←add_div,←integral_add ha hb]
    exact congrArg (· / _) (integral_congr_ae ((Lp.coeFn_add x.val.1 y.val.1).symm.filter_mono
      (ae_mono (Measure.restrict_mono h le_rfl))))
  map_smul' := by
    intro c x
    apply tendsto_nhds_unique (W.tendsto_mean Z (c • x))
    apply ((W.tendsto_mean Z x).const_mul c).congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds Z.localWeight.positive)] with r hr
    have h := Z.localWeight.subset (mem_Iio.mp hr).le
    change c * mean μ z r x.val.1 = mean μ z r (c • x.val.1 : 𝓥)
    rw [mean,mean,←mul_div_assoc,←integral_const_mul]
    exact congrArg (· / _) (integral_congr_ae ((Lp.coeFn_smul c x.val.1).symm.filter_mono
      (ae_mono (Measure.restrict_mono h le_rfl))))

def evaluate (Z : W.Site z) : W.graph →L[ℝ] ℝ := by
  apply (W.linearTrace Z).mkContinuous (boundC μ Z.a Z.L Z.R * 2)
  intro x
  change ‖trace μ x.val.1 z‖ ≤ _
  rw [Real.norm_eq_abs]
  have h := point_bound Z.localWeight (W.weighted x.property) Z.large
  rw [W.norm_eq] at h
  apply h.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (boundC_pos μ Z.large Z.localWeight.majorant
    Z.localWeight.positive).le
  apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  have h₁ : ‖x.val.1‖ ≤ ‖x‖ := le_max_left _ _
  have h₂ : ‖x.val.2‖ ≤ ‖x‖ := le_max_right _ _
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h₁ 2,pow_le_pow_left₀ (norm_nonneg _) h₂ 2]

end Scale

end NonLocalLib.Application.G8.Balls.Variational
