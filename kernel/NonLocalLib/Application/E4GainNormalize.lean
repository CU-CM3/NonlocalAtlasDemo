module

public import NonLocalLib.Application.E4GainInvariance
public import NonLocalLib.Application.E4GainSeminorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Verifying every normalization hypothesis from the given weak solution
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
/-- The three terms at radius R in (4.19) and Theorem 5.2. -/
def height (μ : Measure E) (p s : ℝ) (u : E → ℝ) (o : E) (R : ℝ) :=
  normOn μ u o R ∞ + R^(s-dim E/p)*frac μ p s u o R + tailSize μ p (s*p) u o R

omit [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem height_nn (μ : Measure E) (p s : ℝ) (u : E → ℝ) (o : E) (hR : 0 < R) :
    0 ≤ height μ p s u o R :=
  add_nonneg (add_nonneg ENNReal.toReal_nonneg (mul_nonneg (by positivity)
    (frac_nn _ _ _ _ _ _))) (tail_nn _ _ _ _ _ hR)

theorem normalize (hp : 1 < p) (hs : 0 < s) (hs' : s < 1) (hΩ : IsOpen Ω)
    (hu : LocalWeak μ Ω p (dim E+s*p) ∞ 0 u)
    (hR : 0 < R) (hi : closedBall o R ⊆ Ω)
    (hH : 0 < H) (hh : height μ p s u o R ≤ H) :
    Normal μ p (s*p) (zoom u o hR H) := by
  have hp' := zero_lt_one.trans hp
  have ha : 0 ≤ dim E+s*p := add_nonneg (Nat.cast_nonneg _) (by positivity)
  have hn : 0 ≤ normOn μ u o R ∞ := ENNReal.toReal_nonneg
  have ht := tail_nn μ p (s*p) u o hR
  have he := mul_nonneg (rpow_nonneg hR.le (s-dim E/p)) (frac_nn μ p s u o R)
  unfold height at hh
  have hv := hu.inner ha hR hi
  have hq : Allowed (dim E) (s*p) ∞ := by
    unfold Allowed; split
    · exact ENNReal.ofReal_lt_top
    exact le_top
  have hb := (hu.bounded hp (mul_pos hs hp') (mul_lt_of_lt_one_left hp' hs')
    hq hΩ hR hi).2
  have hw := signed_ball hu (ball_subset_closedBall.trans hi)
  exact ⟨⟨zoom_space (hu.energy _ _ hR hi) hR hH (chart_map μ o hR),
    zoom_cap hR hH (hb.mono (fun x hx => hx.trans (by linarith only [hh,he,ht]))),
    zoom_remote hv.tail o hR hH,tail_cap hp hR hH (by linarith only [hh,he,hn]),
    zoom_tested hw hR hH⟩,energy_cap hp' hR hH (by linarith only [hh,hn,ht])⟩

#print axioms normalize

end NonLocalLib.Application.E4.Gain
