module

public import NonLocalLib.Application.F2HarmonicUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F2 · Uniform oscillation and the precise representative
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
def Oscillates (V : ℕ → E → ℝ) (x : E) (r ε : ℝ) :=
  ∀ᶠ i in atTop, ∀ y ∈ ball x r, ∀ z ∈ ball x r, |V i y-V i z| ≤ ε

theorem Approx.radii (h : Approx μ σ Ω u V₀) (hc : Family μ 2 σ 1 θ α C)
    (hD : 0 < D) (hd : UniformBand μ σ D) (ho : IsOpen Ω)
    (hx : x ∈ Ω) (he : 0 < ε) :
    ∃ r > (0:ℝ), Oscillates V₀ x r ε := by
  obtain ⟨R,hR,h₀⟩ := Metric.isOpen_iff.mp ho _ hx
  let t := R/4
  have ht : 0 < t := by unfold t;positivity
  obtain ⟨y,hy,hy'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos μ x ht).ne' (ae_restrict_of_ae h.conv)
  let H := |u y| + 1
  have hH : 0 < H := by unfold H;positivity
  have hh : u y < H := (le_abs_self _).trans_lt (lt_add_one _)
  obtain ⟨r,hr,h₁⟩ := range_size (o := x) hc (mul_pos hD hH) ht he
  refine ⟨r,hr,?_⟩
  unfold Oscillates
  filter_upwards [hy'.eventually (gt_mem_nhds hh),
    h.interior x (2*t) R (by unfold t; linarith) h₀] with i hi hu
  exact h₁ _ hu (h.cont _) (hd _ _ _ _ _ hu (h.cont _) (h.pos _) ht hy hH hi.le)

omit [Nontrivial E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure] in
theorem Approx.interval (h : Approx μ σ Ω u V₀) (hr : Oscillates V₀ x r ε)
    (hy : y ∈ ball x r) (hy' : Tendsto (fun i => V₀ i y) atTop (𝓝 (u y))) :
    ∀ᵐ z ∂μ.restrict (ball x r), |u z-u y| ≤ ε := by
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae h.conv] with z hz hz'
  unfold Oscillates at hr
  exact le_of_tendsto (hz'.sub hy').abs (hr.mono fun _ hi => hi _ hz _ hy)

theorem Approx.rep (h : Approx μ σ Ω u V₀) (hc : Family μ 2 σ 1 θ α C)
    (hD : 0 < D) (hd : UniformBand μ σ D) (ho : IsOpen Ω) : Shrinks μ Ω u := by
  intro x hx ε he
  obtain ⟨r,hr,h₀⟩ := h.radii hc hD hd ho hx he
  obtain ⟨y,hy,hy'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos μ x hr).ne' (ae_restrict_of_ae h.conv)
  exact ⟨r,hr,u y,h.interval h₀ hy hy'⟩

end NonLocalLib.Application.F2.Harmonic
