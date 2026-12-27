module

public import NonLocalLib.Application.E1OscBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Uniform interior exponent before the forcing is chosen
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

def Rates (μ : Measure E) (p σ L θ α : ℝ) : Prop :=
  ∀ b : ℝ, 0 ≤ b → b ≤ 1 → dim E*b < σ →
    ∃ M : ℝ, 0 < M ∧ Step μ p σ L θ α b M

theorem uniform (μ : Measure E) [μ.IsAddHaarMeasure]
    (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p) (hL : 0 ≤ L) :
    ∃ θ α : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < α ∧ α < σ/p ∧ Rates μ p σ L θ α := by
  obtain ⟨ε,he,he',hε⟩ := prepare μ hp hs hs' (reserve_pos μ p σ).le hL
  obtain ⟨θ,α,hh⟩ := choose_fraction μ hp hs he he'
  refine ⟨θ,α,hh.pos,hh.lt_one,hh.exponent,hh.cap,?_⟩
  intro b hb hb' hg
  obtain ⟨P,hP,hc⟩ := hε b hb hb' hg
  exact ⟨_,div_pos (zero_lt_one.trans_le hP) (rpow_pos_of_pos (half_pos he) _),
    hh.step hp hs hs' hg hP hc⟩

theorem scale_data (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hβ : β*(p-1) ≤ γ) (hH : 0 < H) (hR : 0 < R)
    (hf : M*R^γ*F ≤ H^(p-1)) :
    M*(θ*R)^γ*F ≤ (θ^β*H)^(p-1) := by
  have h₀ := rpow_le_rpow_of_exponent_ge hθ hθ' hβ
  rw [mul_rpow hθ.le hR.le,mul_rpow (by positivity) hH.le,← rpow_mul hθ.le]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hf (rpow_nonneg hθ.le γ) |>.trans
    (mul_le_mul_of_nonneg_right h₀ (by positivity)))
  ring

#print axioms uniform

end NonLocalLib.Application.E1.Osc
