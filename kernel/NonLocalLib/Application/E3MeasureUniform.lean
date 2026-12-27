module

public import NonLocalLib.Application.E3MeasureNeighbors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Uniformly small potentials imply continuity of the precise values
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.MeasureData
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

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


variable [IsFiniteMeasure ν]
/-- Epsilon form of (1.29). Requiring finiteness in this definition keeps
the zero convention for nonintegrable real functions out of the criterion. -/
def UniformW (ν : Measure E) (p σ : ℝ) (Ω' : Set E) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω', ∀ r : ℝ, 0 < r → r ≤ δ →
    FiniteW ν p σ x r ∧ wolff ν p σ x r < ε

theorem Scheme.at_point (d : Scheme μ p σ L) (a₀ : Approximation μ ν Ω p σ L u)
    (hb : ball o R ⊆ Ω) (hR : 0 < R) (hw : UniformW ν p σ Ω') (ho : o ∈ Ω') :
    ContinuousWithinAt (value μ u) Ω' o := by
  obtain ⟨J,hJ,hj⟩ := d.compare_values a₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hp := d.price_pos
  obtain ⟨δ,hδ,hwp⟩ := hw (ε/4/d.priceBound) (by positivity)
  let t := min R δ
  have ht := lt_min hR hδ
  have hi := (ball_subset_ball (min_le_left R δ)).trans hb
  have hf := (hwp o ho t ht (min_le_right _ _)).1
  have he := (d.limit a₀ ht hi hf).2.1.const_mul J
  rw [mul_zero] at he
  obtain ⟨r,⟨hr,hr'⟩,hr₀⟩ := ((near_zero ht).and
    (he.eventually_lt_const (by positivity : 0 < ε/4))).exists
  have hm := (ball_subset_ball hr').trans hi
  have hh (x : E) (hx : x ∈ Ω') (hx' : x ∈ ball o (r/4)) :
      |value μ u x - ballMean μ u o r| < ε/2 := by
    have h := hwp x hx (r/2) (half_pos hr)
      ((half_le_self hr.le).trans (hr'.trans (min_le_right _ _)))
    have he' := (lt_div_iff₀' hp).mp h.2
    exact (hj o x r hr hm hx' h.1).trans_lt (by linarith only [hr₀,he'])
  refine ⟨r/4,by positivity,?_⟩
  intro x hx hx'
  rw [Real.dist_eq]
  have h₀ := hh o ho (mem_ball_self (by positivity))
  have h₁ := hh x hx (mem_ball.mpr hx')
  have h₂ := abs_sub_le (value μ u x) (ballMean μ u o r) (value μ u o)
  rw [abs_sub_comm (ballMean μ u o r)] at h₂
  linarith only [h₀,h₁,h₂]

end NonLocalLib.Application.E3.MeasureData
