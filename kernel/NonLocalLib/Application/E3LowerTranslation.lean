module

public import NonLocalLib.Application.E3MeasureTheorem
public import NonLocalLib.Application.E2HarnackTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Translation continuity for a compact test in L¹
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Lower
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

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

omit [Nontrivial E]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}
theorem small_l1 (hi : Integrable η μ) :
    ∀ᶠ h in 𝓝 (0:E), (∫ x, ‖difference η h x‖ ∂μ) ≤ 1 := by
  have hm := memLp_one_iff_integrable.mpr hi
  let τ (h : E) : C(E,E) := ⟨fun z => z-h,by fun_prop⟩
  have hc : Continuous τ := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : E × E => z.2-z.1)
    fun_prop
  have hh (h : E) : MeasurePreserving (τ h) μ μ := measurePreserving_sub_right μ h
  have hf : Continuous (fun _ : E => hm.toLp η) := continuous_const
  have hd := (hf.sub (hf.compMeasurePreservingLp hc hh ENNReal.one_ne_top)).norm
  have he : ‖hm.toLp η - Lp.compMeasurePreserving (τ 0) (hh 0) (hm.toLp η)‖ < 1 := by
    have h₀ : Lp.compMeasurePreserving (τ 0) (hh 0) (hm.toLp η) = hm.toLp η := by
      rw [Lp.toLp_compMeasurePreserving]
      apply MemLp.toLp_congr
      exact Eventually.of_forall fun z => by change η (z-0) = η z;rw [sub_zero]
    rw [h₀,sub_self,norm_zero]
    exact zero_lt_one
  filter_upwards [hd.continuousAt.eventually (gt_mem_nhds he)] with h hh'
  have hf' := hm.sub (hm.comp_measurePreserving (hh h))
  have ht : ‖hf'.toLp _‖ < 1 := by
    rw [MemLp.toLp_sub hm (hm.comp_measurePreserving (hh h))]
    exact hh'
  have h₁ : Integrable (difference η h) μ := memLp_one_iff_integrable.mp hf'
  rw [← L1.norm_of_fun_eq_integral_norm h₁]
  exact ht.le

end NonLocalLib.Application.E3.Lower
