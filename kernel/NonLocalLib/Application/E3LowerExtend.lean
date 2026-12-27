module

public import NonLocalLib.Application.E3LowerScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Extend the forced equation from smooth tests to energy tests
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
open scoped Pointwise

theorem Forced.extend (hw : Forced μ Ω K₀ p u ψ) (hψ : Measurable ψ)
    (hC : ∀ x, ‖ψ x‖ ≤ C) (ho : IsOpen Ω)
    (hp : 1 < p) (hu : Space μ p a u) (hk : Upper μ a L K₀)
    (hη : Space μ p a η) (hf : HasCompactSupport η) (ht : tsupport η ⊆ Ω) :
    (∫ z, form K₀ p u η z ∂μ.prod μ) = ∫ x, ψ x * η x ∂μ := by
  have hi : Integrable η μ := by
    have he := IntegrableOn.integrable_indicator (hη.local_l1 hp (IsCompact.measure_lt_top hf).ne)
      (isClosed_tsupport η).measurableSet
    rwa [indicator_eq_self.mpr (subset_tsupport η)] at he
  let Z := |(∫ z, form K₀ p u η z ∂μ.prod μ) - (∫ x, ψ x * η x ∂μ)|
  have hb (N : ℝ) (hN : 0 < N) : N*Z ≤ budget μ L p a u+C := by
    obtain ⟨δ,hd,hδ⟩ := IsCompact.exists_thickening_subset_open hf ho ht
    obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp
      ((scaled_increment hp hη N).and (small_l1 (hi.const_mul N)))
    let R := min r (δ/2)
    have hR : 0 < R := lt_min hr (by positivity)
    let β : ContDiffBump (0:E) := ⟨R/2,R,half_pos hR,half_lt_self hR⟩
    refine source_scale hp hu hη hi hk hw hψ hC hN β.hasCompactSupport_normed
      β.contDiff_normed β.integrable_normed β.nonneg_normed β.integral_normed ?_ hf ?_ ?_
    · intro h h0
      have hm : h ∈ Function.support (β.normed μ) := h0
      rw [β.support_normed_eq] at hm
      exact (hs (lt_of_lt_of_le (mem_ball.mp hm) (min_le_left r (δ/2)))).1
    · rw [β.tsupport_normed_eq]
      rintro _ ⟨x,hx,y,hy,rfl⟩
      apply hδ
      refine mem_thickening_iff.mpr ⟨y,hy,?_⟩
      rw [dist_add_self_left,← dist_zero_right]
      exact (mem_closedBall.mp hx).trans_lt
        ((min_le_right r (δ/2)).trans_lt (half_lt_self hd))
    · intro h h0
      have hm : h ∈ Function.support (β.normed μ) := h0
      rw [β.support_normed_eq] at hm
      exact (hs (lt_of_lt_of_le (mem_ball.mp hm) (min_le_left r (δ/2)))).2
  by_contra hn
  have hz : 0 < Z := abs_pos.mpr (sub_ne_zero.mpr hn)
  have h₀ := hb ((|budget μ L p a u+C|+1)/Z) (by positivity)
  rw [div_mul_cancel₀ _ hz.ne'] at h₀
  linarith only [h₀,le_abs_self (budget μ L p a u+C)]

#print axioms Forced.extend

end NonLocalLib.Application.E3.Lower
