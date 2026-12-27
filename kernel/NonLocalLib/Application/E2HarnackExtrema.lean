module

public import NonLocalLib.Application.E2HarnackPoints
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · Supremum and infimum on the open ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E2.Harnack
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
omit [Nontrivial E] [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E]
    [NormedSpace ℝ E] in
theorem extrema (hr : 0 < r) (hC : 0 < C)
    (h : ∀ x ∈ ball o r, ∀ y ∈ ball o r, u x ≤ C * (u y + A)) :
    sSup (u '' ball o r) ≤ C * sInf (u '' ball o r) + C * A := by
  have hn := ((nonempty_ball.mpr hr : (ball o r).Nonempty)).image u
  apply csSup_le hn
  rintro _ ⟨x,hx,rfl⟩
  rw [← mul_add,← div_le_iff₀' hC,← sub_le_iff_le_add]
  apply le_csInf hn
  rintro _ ⟨y,hy,rfl⟩
  exact sub_le_iff_le_add.mpr ((div_le_iff₀' hC).mpr (h x hx y hy))

omit [Nontrivial E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem estimate (hp : 1 < p) (hs : 0 < σ) (hc : Family μ p σ L θ α C)
    (hK : 0 < K) (hk : Low μ p σ L K) (hP : 0 < P) (he : High μ p σ L P)
    (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u)
    (hi : ball o R ⊆ Ω) (hn : ∀ᵐ x ∂μ.restrict (ball o R), 0 ≤ u x)
    (hr : 0 < r) (hr' : r ≤ R/2) :
    sSup (precise μ u '' ball o r) ≤ pricePair p σ P K * sInf (precise μ u '' ball o r) +
      pricePair p σ P K * mass μ p σ u o R r := by
  have ht : 2*r ≤ R := by linarith
  obtain ⟨B,_,hB⟩ := hc.exists_band hu ((ball_subset_ball ht).trans hi) hr
  apply extrema hr (by unfold pricePair; positivity)
  intro x hx y hy
  exact comparison hp hs hK hk he hu hi hn hr ht hB hx hy

end NonLocalLib.Application.E2.Harnack
