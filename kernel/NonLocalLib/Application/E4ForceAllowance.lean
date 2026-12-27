module

public import NonLocalLib.Application.E4ForceRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · A common budget for the source and the exterior error
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Force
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
def smallVolume (μ : Measure E) := unitVol μ/2

structure Budget (p σ N b δ R F G A : ℝ) : Prop where
  pos : 0 < A
  source : 0 ≤ F
  far : 0 ≤ G
  lower : 0 ≤ b
  upper : b ≤ 1
  paid : δ*(p-1) ≤ σ-N*b
  rhs : F*R^(σ-N*b-δ*(p-1)) ≤ A^(p-1)
  remote : G*R^(σ-δ*(p-1)) ≤ A^(p-1)

omit [BorelSpace E] in
theorem small_pos (μ : Measure E) [μ.IsAddHaarMeasure] : 0 < smallVolume μ :=
  half_pos (unit_pos μ)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem cap_eq (μ : Measure E) (r : ℝ) : capacity μ r = smallVolume μ*r^(dim E) := by
  unfold capacity smallVolume;ring

omit [BorelSpace E] in
theorem Budget.bound (h : Budget p σ (dim E) b δ R F G A)
    (hr : 0 < r) (hR : r ≤ R) (hm : 0 ≤ m) (hc : m ≤ capacity μ r) :
    r^σ*(F*m^(1-b)+G*m) ≤ 2*(smallVolume μ+1)*r^(dim E)*(A*r^δ)^(p-1) := by
  rw [cap_eq] at hc
  have h₀ := small_pos μ
  have hh := source_rate h₀ h.lower h.upper h.source h.pos hm hr hR hc h.paid h.rhs
  have he : δ*(p-1) ≤ σ-dim E*0 := by
    rw [mul_zero,sub_zero]
    exact h.paid.trans (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) h.lower))
  have hf := source_rate h₀ le_rfl zero_le_one h.far h.pos hm hr hR hc he
    (by simpa only [mul_zero,sub_zero] using h.remote)
  rw [sub_zero,rpow_one] at hf
  rw [mul_add]
  exact (add_le_add hh hf).trans_eq (by ring)

omit [BorelSpace E] in
theorem choose_jump (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p) :
    ∃ L > (0:ℝ), rowFactor μ*steep p*(2*(smallVolume μ+1)) ≤
      smallVolume μ*massRatio (dim E)*L^(p-1) := by
  have hu := small_pos μ
  have hv := mass_pos (dim E)
  have h₀ := steep_pos p
  have h₁ := rowFactor_pos μ
  let Y := rowFactor μ*steep p*(2*(smallVolume μ+1))
  let X := smallVolume μ*massRatio (dim E)
  have hY : 0 < Y := by unfold Y;positivity
  have hX := mul_pos hu hv
  refine ⟨(Y/X)^((p-1)⁻¹),rpow_pos_of_pos (div_pos hY hX) _,?_⟩
  rw [rpow_inv_rpow (div_pos hY hX).le (sub_pos.mpr hp).ne',mul_div_cancel₀ _ hX.ne']

end NonLocalLib.Application.E4.Force
