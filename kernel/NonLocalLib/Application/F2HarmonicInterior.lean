module

public import NonLocalLib.Application.F2HarmonicModulus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F2 · Pointwise convergence and comparison on the open half-ball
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

variable {V₀ : ℕ → E → ℝ}
theorem Approx.at (h : Approx μ σ Ω u V₀) (hc : Family μ 2 σ 1 θ α C)
    (hD : 0 < D) (hd : UniformBand μ σ D) (ho : IsOpen Ω)
    (hx : x ∈ Ω) : Tendsto (fun i => V₀ i x) atTop (𝓝 (precise μ u x)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨r,hr,h₀⟩ := h.radii hc hD hd ho hx (by positivity : 0 < ε/4)
  obtain ⟨y,hy,hy'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos μ x hr).ne' (ae_restrict_of_ae h.conv)
  have h₁ := point_value (h.interval h₀ hy hy') (mem_ball_self hr)
  unfold Oscillates at h₀
  filter_upwards [h₀, Metric.tendsto_nhds.mp hy' (ε/4) (by positivity)] with i hi hi'
  rw [Real.dist_eq] at hi' ⊢
  have h₂ := abs_le.mp (hi _ (mem_ball_self hr) _ hy)
  rw [abs_le] at h₁
  rw [abs_lt] at hi' ⊢
  constructor <;> linarith

theorem Approx.pair (h : Approx μ σ (ball o R) u V₀) (hc : Family μ 2 σ 1 θ α C)
    (hD : 0 < D) (hd : UniformBand μ σ D) (hR : 0 < R)
    (hx : x ∈ ball o (R/2)) (hy : y ∈ ball o (R/2)) :
    precise μ u x ≤ D*precise μ u y := by
  have hi : ball o (R/2) ⊆ ball o R := ball_subset_ball (half_le_self hR.le)
  have h₀ := h.at hc hD hd isOpen_ball (hi hx)
  have h₁ := h.at hc hD hd isOpen_ball (hi hy)
  obtain ⟨r,hxy,hr⟩ := exists_between (max_lt (mem_ball.mp hx) (mem_ball.mp hy))
  obtain ⟨hx',hy'⟩ := max_lt_iff.mp hxy
  apply le_of_tendsto_of_tendsto h₀ (h₁.const_mul D)
  filter_upwards [h.interior o (2*r) R (by linarith) (Subset.refl _)] with i hᵢ
  exact ratio hc hd hᵢ (h.cont _) (h.pos _) (lt_of_le_of_lt dist_nonneg hx')
    (mem_ball.mpr hx') (mem_ball.mpr hy')

theorem Approx.half (h : Approx μ σ (ball o R) u V₀) (hc : Family μ 2 σ 1 θ α C)
    (hD : 0 < D) (hd : UniformBand μ σ D) (hR : 0 < R) :
    sSup (precise μ u '' ball o (R/2)) ≤ D * sInf (precise μ u '' ball o (R/2)) := by
  have ha := extrema (u := precise μ u) (o := o) (A := 0) (half_pos hR) hD
    (fun _ hx _ hy => by rw [add_zero]; exact h.pair hc hD hd hR hx hy)
  rwa [mul_zero,add_zero] at ha

#print axioms Approx.half

end NonLocalLib.Application.F2.Harmonic
