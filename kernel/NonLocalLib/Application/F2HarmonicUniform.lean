module

public import NonLocalLib.Application.F2HarmonicHeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F2 · A scale-independent comparison constant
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
def UniformBand (μ : Measure E) (σ D : ℝ) : Prop :=
  ∀ (u : E → ℝ) (o y : E) (r H : ℝ),
    Solution μ (ball o (2*r)) 2 (dim E+σ) 1 (kernel (dim E+σ)) 0 u →
    Continuous u → (∀ z, 0 ≤ u z) → 0 < r → y ∈ ball o r → 0 < H → u y ≤ H →
    Band μ 2 σ u o r (D*H)

theorem uniform_band (hc : Family μ 2 σ 1 θ α C) :
    ∃ D > (0:ℝ), UniformBand μ σ D := by
  obtain ⟨K,hK,hk⟩ := low μ hc.exp hc.order hc.upper 1
  obtain ⟨P,hP,hp⟩ := high μ hc.exp hc.order hc.upper 1
  exact ⟨(P+1)*K*4,by positivity,fun _ _ _ _ _ => heights hc hK hk hP hp⟩

theorem ratio (hc : Family μ 2 σ 1 θ α C) (hd : UniformBand μ σ D)
    (hu : Solution μ (ball o (2*r)) 2 (dim E+σ) 1 (kernel (dim E+σ)) 0 u)
    (hf : Continuous u) (hn : ∀ z, 0 ≤ u z)
    (hr : 0 < r) (hx : x ∈ ball o r) (hy : y ∈ ball o r) :
    u x ≤ D*u y := by
  apply remove_height (hn y)
  intro H hH hh
  have hb := hd u o y r H hu hf hn hr hy hH hh
  have hv := point_value (c := 0) (by simpa only [sub_zero] using hb.near) hx
  rw [sub_zero,current hc hu hf (ball_subset_ball (by linarith : r ≤ 2*r) hx),
    abs_of_nonneg (hn x)] at hv
  exact hv

theorem range_size (hc : Family μ 2 σ 1 θ α C) (hH : 0 < H) (hr : 0 < r) (he : 0 < ε) :
    ∃ t > (0:ℝ), ∀ v : E → ℝ,
      Solution μ (ball o (2*r)) 2 (dim E+σ) 1 (kernel (dim E+σ)) 0 v →
      Continuous v → Band μ 2 σ v o r H →
      ∀ x ∈ ball o t, ∀ y ∈ ball o t, |v x-v y| ≤ ε := by
  have hθ := hc.pos
  obtain ⟨b,hb,hb',hle⟩ := choose_small hc.power
    (show 0 < 2*θ^(-α)*H by positivity) he
  have ht : 0 < b*r := by positivity
  have ht' : b*r ≤ r := mul_le_of_le_one_left hr.le (by linarith)
  have hi : ball o r ⊆ ball o (2*r) := ball_subset_ball (by linarith)
  obtain ⟨_,_,h⟩ := hc.zero
  refine ⟨b*r,ht,?_⟩
  intro v hv hf hB x hx y hy
  have hh := hB.both h hc.pos hc.contraction hc.power hc.cap hc.exp hc.order hc.upper
    hv hi hr hH ht ht'
  have h₀ := hh.points hx hy
  have hl := (ball_subset_ball ht').trans hi
  rw [current hc hv hf (hl hx),current hc hv hf (hl hy),mul_div_cancel_right₀ _ hr.ne'] at h₀
  linarith only [hle,h₀]

end NonLocalLib.Application.F2.Harmonic
