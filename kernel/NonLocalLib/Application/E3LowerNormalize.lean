module

public import NonLocalLib.Application.E3LowerUnit
public import NonLocalLib.Application.E4GainPullTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Homogeneity of the frozen weak equation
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

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [NormedSpace ℝ E] [BorelSpace E] in
theorem vertical_space (hH : 0 < H) (hu : Space μ p a u) :
    Space μ p a (fun x => u x / H) := by
  refine ⟨hu.measurable.div_const _,?_,?_⟩
  · simpa only [abs_div,abs_of_pos hH,div_rpow (abs_nonneg _) hH.le]
      using hu.finite.div_const (H^p)
  have h : E12Energy.density p a (fun x => u x / H) =
      fun z => E12Energy.density p a u z / H^p := by
    funext z
    simp only [E12Energy.density,← sub_div,abs_div,abs_of_pos hH,div_rpow (abs_nonneg _) hH.le,
      mul_div_assoc]
  rw [h]
  exact hu.seminorm.div_const _

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem vertical_far (hH : 0 < H) (u : E → ℝ) (o : E) (p a : ℝ) :
    far p a (fun x => u x/H) o = fun y => far p a u o y / H^(p-1) := by
  funext y
  simp only [far,abs_div,abs_of_pos hH,div_rpow (abs_nonneg _) hH.le,mul_div_assoc]

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [NormedSpace ℝ E] [BorelSpace E] in
theorem vertical (hH : 0 < H) (hu : Solution μ Ω p a L K₀ f u) :
    Solution μ Ω p a L K₀ (fun x => f x/H^(p-1)) (fun x => u x/H) := by
  refine ⟨hu.contrast,hu.elliptic,hu.meas.div_const _,hu.measurable.div_const _,
    fun o r hi => vertical_space hH (hu.inside o r hi),?_,?_⟩
  · intro o r hr
    rw [vertical_far hH]
    exact (hu.tail o r hr).div_const _
  intro η hη hc hi hn
  obtain ⟨h₁,he⟩ := hu.weak η hη hc hi hn
  have h : test K₀ (gradient p (fun x => u x/H)) η =
      fun z => test K₀ (gradient p u) η z / H^(p-1) := by
    funext z
    simp only [test,gradient,E4.Gain.flux_scale hH]
    ring
  rw [h,integral_div,he]
  refine ⟨h₁.div_const _,?_⟩
  simp_rw [div_mul_eq_mul_div,integral_div]

end NonLocalLib.Application.E3.Lower
