module

public import NonLocalLib.Application.E1OscCoarse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · The step from a larger radius back to a smaller one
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

theorem Scheme.inward (h : Scheme μ p σ (cost μ p σ L 1) D Z) (hD : 32 ≤ D)
    (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u)
    (hin : ball o (2*R) ⊆ Ω) (hR : 0 < R) (hH : 0 < H)
    (hC : 0 < C) (hc : charge μ p Z ≤ unit μ p Z D * C)
    (ht : (4:ℝ)^σ ≤ C^(p-1)) (hA : C*firstMean μ u o (2*R) ≤ H)
    (hT : C*tailSize μ p σ u o (R/2) ≤ H)
    (i : ℕ) (hh : ∀ᵐ x ∂μ.restrict (ball o (inner R (i+1))),
      |u x| ≤ jump (dim E) p Z ^ (i+1)*H) :
    ∀ᵐ x ∂μ.restrict (ball o (inner R i)), |u x| ≤ jump (dim E) p Z ^ i*H := by
  have hp' := zero_lt_one.trans hp
  have hj := jump_gt (dim_pos (E := E)).le hp' h.power
  have hj' := zero_lt_one.trans hj
  have ht' : H ≤ jump (dim E) p Z ^ i * H :=
    le_mul_of_one_le_left hH.le (one_le_pow₀ hj.le)
  have hr := inner_ge hR (i+1)
  have hr' := hR.trans_le hr
  have hh' : inner R (i+1) ≤ 2*R := by linarith [inner_le hR (i+1)]
  obtain ⟨hτ,hτ',hd⟩ := inner_step hR hD i
  have hj₀ := interpolate hp (by positivity : 0 < 2*R) hh' (by positivity)
    (hu.inside o _ hin) hh
  have hj₁ := hj₀.trans (scale_moment h.pos hR hr hH (first_nn _ _ _ _) hc hA i)
  have hf := start_tail hp hs (half_pos hR) (show R/2 ≤ inner R (i+1)/2 by linarith)
    (by linarith : inner R (i+1) ≤ 4*(R/2)) hr' hC ht hu.tail (hT.trans ht')
  have h' := (h.raise hp' (scale_ge h.pos i)).both hp hs hs' hu
    ((ball_subset_ball hh').trans hin) hr' (hH.trans_le ht') hτ hτ' hd hj₁ hf
  rwa [div_mul_cancel₀ _ hr'.ne'] at h'

end NonLocalLib.Application.E1.Osc
