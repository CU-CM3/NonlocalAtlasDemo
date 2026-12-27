module

public import NonLocalLib.Application.E1OscRepresentative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Small neighborhoods and pointwise oscillation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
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

theorem Step.small_range (hc : Step μ p σ L θ α b M) (hp : 1 < p) (hs : 0 < σ)
    (hs' : σ < p) (hθ : 0 < θ) (hθ' : θ < 1) (hβ : β ≤ α) (hg : β*(p-1) ≤ σ-dim E*b)
    (hu : Solution μ Ω p (dim E+σ) L K₀ f u) (hi : ball o R ⊆ Ω)
    (hR : 0 < R) (hH : 0 < H) (hB : Band μ p σ u o R H)
    (hf : Source (μ.restrict (ball o R)) b F f) (hF : M*R^(σ-dim E*b)*F ≤ H^(p-1)) (hb : 0 < β) (he : 0 < ε) :
    ∃ r > (0:ℝ), RangeAt μ u o r ε := by
  have h₀ : Tendsto (fun i : ℕ => (θ^i)^β*H) atTop (𝓝 0) := by
    have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ').rpow_const
      (p := β) (Or.inr hb.le)).mul_const H
    rwa [zero_rpow hb.ne',zero_mul] at ht
  obtain ⟨i,hle⟩ := (h₀.eventually (gt_mem_nhds he)).exists
  obtain ⟨c,hc'⟩ := hc.iterate hp hs hs' hθ hθ' hβ hg hu hi hR hH hB hf hF i
  exact ⟨θ^i*R,by positivity,c,hc'.near.mono fun x hx => hx.trans hle.le⟩

theorem Step.oscillation (hc : Step μ p σ L θ α b M) (hp : 1 < p) (hs : 0 < σ)
    (hs' : σ < p) (hθ : 0 < θ) (hθ' : θ < 1) (hβ : β ≤ α) (hg : β*(p-1) ≤ σ-dim E*b)
    (hu : Solution μ Ω p (dim E+σ) L K₀ f u) (hi : ball o R ⊆ Ω)
    (hR : 0 < R) (hH : 0 < H) (hB : Band μ p σ u o R H)
    (hf : Source (μ.restrict (ball o R)) b F f) (hF : M*R^(σ-dim E*b)*F ≤ H^(p-1)) (hb : 0 < β) (hr : 0 < r) (hr' : r ≤ R)
    (hx : x ∈ ball o r) (hy : y ∈ ball o r) :
    |precise μ u x-precise μ u y| ≤ 2*(θ^(-β)*(r/R)^β*H) :=
  (hc.ranges hp hs hs' hθ hθ' hβ hg hu hi hR hH hB hf hF hb hr hr').points hx hy

end NonLocalLib.Application.E1.Osc
