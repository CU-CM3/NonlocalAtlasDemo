module

public import NonLocalLib.Application.E4GainExpenses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Restricting a bound to the inner square
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Gain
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

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
omit [BorelSpace E] [NormedSpace ℝ E] [MeasurableSpace E] in
theorem dens_pos (q a : ℝ) (w : E → ℝ) (z : E × E) : 0 ≤ density q a w z :=
  mul_nonneg (rad_nn _ _) (by positivity)

omit [NormedSpace ℝ E] in
theorem dens_meas [SecondCountableTopology E] (q a : ℝ) (hw : Measurable w) : Measurable (density q a w) := by
  unfold density radial
  simp only [← Real.norm_eq_abs]
  exact ((measurable_fst.sub measurable_snd).norm.pow_const _).mul
    (((hw.comp measurable_fst).sub (hw.comp measurable_snd)).norm.pow_const _)

omit [BorelSpace E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem cut_square [SFinite μ] {F : E × E → ℝ}
    (hs : S ⊆ T) (hm : MeasurableSet S)
    (h : Mass ((μ.restrict T).prod (μ.restrict T)) ((S ×ˢ S).indicator F) C) :
    Mass ((μ.restrict S).prod (μ.restrict S)) F C := by
  have hn := hm.prod hm
  have he : ((μ.restrict T).prod (μ.restrict T)).restrict (S ×ˢ S) =
      (μ.restrict S).prod (μ.restrict S) := by
    rw [← Measure.prod_restrict,Measure.restrict_restrict hm,inter_eq_left.mpr hs]
  rw [← he]
  exact ⟨(integrable_indicator_iff hn).mp h.finite,(integral_indicator hn).symm.trans_le h.bound⟩

omit [BorelSpace E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem restrict_square [SFinite μ] {F : E × E → ℝ}
    (hs : S ⊆ T) (hf : ∀ z, 0 ≤ F z)
    (h : Mass ((μ.restrict T).prod (μ.restrict T)) F C) :
    Mass ((μ.restrict S).prod (μ.restrict S)) F C := by
  rw [Measure.prod_restrict] at h ⊢
  exact h.subset hf (prod_mono hs hs)

end NonLocalLib.Application.E4.Gain
