module

public import NonLocalLib.Application.F2HarmonicSeparate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F2 · Distributional fractional Laplacian in symmetric increments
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

omit [Nontrivial E]
/-- The symmetric truncation of (1.3) paired with η. The inessential
factor C(n,s)/2 is omitted throughout the homogeneous equation. -/
def truncated (μ : Measure E) (a : ℝ) (u η : E → ℝ) (ε : ℝ) :=
  ∫ z in (ball (0:E) ε)ᶜ, radial a z *
    (∫ y, (u (y+z)-u y)*(η (y+z)-η y) ∂μ) ∂μ

def Distribution (μ : Measure E) (a : ℝ) (u : E → ℝ) (Ω : Set E) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    Tendsto (truncated μ a u φ) (𝓝[>] 0) (𝓝 0)

def packet (a : ℝ) (u η : E → ℝ) (z : E × E) :=
  radial a z.1 * ((u (z.2+z.1)-u z.2) * (η (z.2+z.1)-η z.2))

theorem packets (hi : Integrable (action 2 a u η) (μ.prod μ)) :
    Integrable (packet a u η) (μ.prod μ) ∧
    (∫ z, packet a u η z ∂μ.prod μ) = ∫ z, action 2 a u η z ∂μ.prod μ := by
  let e : E × E ≃ᵐ E × E := {
    toFun := fun z => (z.1-z.2,z.2)
    invFun := fun z => (z.2+z.1,z.2)
    left_inv := by intro z; simp
    right_inv := by intro z; simp
    measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
    measurable_invFun := (measurable_snd.add measurable_fst).prodMk measurable_snd }
  have h : MeasurePreserving e (μ.prod μ) (μ.prod μ) := measurePreserving_sub_prod μ μ
  have hf : packet a u η = action 2 a u η ∘ e.symm := by
    funext z
    change _ = action 2 a u η (z.2+z.1,z.2)
    rw [action_eq,add_sub_cancel_left,mul_assoc]
    rfl
  rw [hf]
  exact ⟨(h.symm.integrable_comp hi.aestronglyMeasurable).mpr hi,h.symm.integral_comp' _⟩

end NonLocalLib.Application.F2.Harmonic
