module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Topology
public import NonLocalLib.Kernel.PowerMinimumIntegral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Passing a convergent upper bound through a common integrable lower bound
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {p x y ε C : ℝ}

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}


theorem pass_upper {f : ℕ → Y → ℝ} {g l : Y → ℝ} {b : ℕ → ℝ} {B : ℝ}
    (hl : Integrable l μ) (hf : ∀ i, Integrable (f i) μ) (hg : Integrable g μ)
    (hfl : ∀ i, l ≤ᵐ[μ] f i) (hgl : l ≤ᵐ[μ] g)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) atTop (𝓝 (g x)))
    (hb : Tendsto b atTop (𝓝 B)) (he : ∀ i, (∫ x, f i x ∂μ) ≤ b i) :
    (∫ x, g x ∂μ) ≤ B := by
  let F := fun i x => ENNReal.ofReal (f i x - l x)
  let d := ∫ x, l x ∂μ
  have hd : d ≤ B := le_of_tendsto_of_tendsto' tendsto_const_nhds hb
    fun i => (integral_mono_ae hl (hf i) (hfl i)).trans (he i)
  have hm (i : ℕ) : AEMeasurable (F i) μ :=
    ((hf i).sub hl).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have h₁ (i : ℕ) : ∫⁻ x, F i x ∂μ ≤ ENNReal.ofReal (b i - d) := by
    have hi : Integrable (fun x => f i x - l x) μ := (hf i).sub hl
    have hn : ∀ᵐ x ∂μ, 0 ≤ f i x - l x := (hfl i).mono fun _ hx => sub_nonneg.mpr hx
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn,integral_sub (hf i) hl]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub (he i) le_rfl)
  have h₂ : (fun x => ENNReal.ofReal (g x - l x)) =ᵐ[μ]
      fun x => liminf (fun i => F i x) atTop := by
    filter_upwards [ht] with x hx
    exact (ENNReal.tendsto_ofReal (hx.sub_const _)).liminf_eq.symm
  have hi : Integrable (fun x => g x - l x) μ := hg.sub hl
  have hn : ∀ᵐ x ∂μ, 0 ≤ g x - l x := hgl.mono fun _ hx => sub_nonneg.mpr hx
  rw [← sub_le_sub_iff_right d,← ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hd)]
  unfold d
  rw [← integral_sub hg hl,ofReal_integral_eq_lintegral_ofReal hi hn,lintegral_congr_ae h₂]
  exact (lintegral_liminf_le' hm).trans ((liminf_le_liminf (.of_forall h₁)).trans_eq
    (ENNReal.tendsto_ofReal (hb.sub_const d)).liminf_eq)

end NonLocalLib.Kernel.PowerMinimum
