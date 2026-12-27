module

public import NonLocalLib.Application.F2HarmonicConvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F2 · From distributional harmonicity to a local energy solution
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F2.Harmonic
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

variable [Nontrivial E]

variable {θ α : ℝ}

open E1.Osc E3.Excess
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open E2.Harnack E3Transfer
open scoped ContDiff Convolution Pointwise
variable {ψ κ : E → ℝ} {z₀ ξ : E}
theorem transfer_equation (hs : 0 < σ) (hs' : σ < 2)
    (hu : Measurable u) (hi : Integrable (weighted (dim E+σ) u) μ)
    (hd : Distribution μ (dim E+σ) u Ω)
    (hk : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (he : ∀ x, κ (-x) = κ x)
    (hb : tsupport κ + B ⊆ Ω) :
    Solution μ B 2 (dim E+σ) 1 (kernel (dim E+σ)) 0 (mollify μ κ u) := by
  have ha : 0 ≤ dim E+σ := add_nonneg (Nat.cast_nonneg _) hs.le
  have hg : Integrable (gain 2 (dim E+σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hs) (add_lt_add_right hs' _)
  have hu' := weighted_local ha hu hi
  have hm : ContDiff ℝ ∞ (mollify μ κ u) :=
    hc.contDiff_convolution_left _ hk hu'
  have hf := weighted_remote ha hm.continuous.measurable (weighted_smoothing ha hu hi hk.continuous hc)
  refine ⟨le_rfl,radial_bounds μ _,measurable_const,hm.continuous.measurable,
    fun x r _ => smooth_energy hm x r hg,hf,?_⟩
  intro η hη ht hsupp _
  have hj : Integrable η μ := by
    have hx := IntegrableOn.integrable_indicator
      (hη.local_l1 (by norm_num : (1:ℝ)<2) (IsCompact.measure_lt_top ht).ne)
      (isClosed_tsupport η).measurableSet
    rwa [indicator_eq_self.mpr (subset_tsupport η)] at hx
  have h₀ := action_int ha hm hf hg hη ht
  have h₁ := smoothed hd hk hc he hu hu' hη.measurable hj ht
    ((Set.add_subset_add (Subset.refl _) hsupp).trans hb) h₀
  exact ⟨h₀,by simpa only [Pi.zero_apply,zero_mul,integral_zero,action] using h₁⟩

#print axioms transfer_equation

end NonLocalLib.Application.F2.Harmonic
