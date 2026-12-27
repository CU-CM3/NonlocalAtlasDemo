module

public import NonLocalLib.Application.E2HarnackOriginal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · Nonlocal Harnack inequality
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
-- claim: E2-t1-1@1
/-- Theorem 1.1, equation (1.5). The representative is continuous and
agrees with the weak solution almost everywhere on the domain. The
constant precedes the kernel, solution, domain and all radii. Positivity
is imposed on the large ball only. The order of the two ellipticity
bounds follows from (2.1) itself in 'normalized'. -/
theorem nonlocal_harnack (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : s ∈ Ioo (0:ℝ) 1) (hl : 0 < l) (hL : 0 < L) :
    ∃ C > (0:ℝ), ∀ (Ω : Set E) (K : E → E → ℝ) (u : E → ℝ),
      IsOpen Ω → Space μ p (dim E+s*p) u → E3Transfer.SmoothWeak μ Ω K p u →
      Measurable (fun z : E × E => K z.1 z.2) → (∀ x y, 0 ≤ K x y) →
      (∀ᵐ z ∂μ.prod μ, l ≤ K z.1 z.2 * ‖z.1-z.2‖^(dim E+s*p) ∧
        K z.1 z.2 * ‖z.1-z.2‖^(dim E+s*p) ≤ L) →
      precise μ u =ᵐ[μ.restrict Ω] u ∧ ContinuousOn (precise μ u) Ω ∧
      ∀ (o : E) (R r : ℝ), ball o R ⊆ Ω →
        (∀ᵐ x ∂μ.restrict (ball o R), 0 ≤ u x) → 0 < r → r ≤ R/2 →
        sSup (precise μ u '' ball o r) ≤ C * sInf (precise μ u '' ball o r) +
          C * (r/R)^(s*p/(p-1)) * tailSize μ p (s*p) (minus u) o R := by
  have hp' := zero_lt_one.trans hp
  have hs₀ := mul_pos hs.1 hp'
  have hs₁ := mul_lt_of_lt_one_left hp' hs.2
  obtain ⟨θ,α,A,hc⟩ := choose_family μ hp hs₀ hs₁ (div_pos hL hl).le
  obtain ⟨K,hK,hk⟩ := low μ hp hs₀ hs₁ (L/l)
  obtain ⟨P,hP,he⟩ := high μ hp hs₀ hs₁ (L/l)
  refine ⟨pricePair p (s*p) P K,by unfold pricePair;positivity,?_⟩
  intro Ω J u hΩ hu hw hm hn hb
  have h := normalized hp hs₀ hs₁ hl hΩ hu hw hm hn hb
  obtain ⟨hf,ht,_⟩ := hc.representative (around_of_open h hΩ)
  refine ⟨hf,ht,?_⟩
  intro o R r hi hn' hr hr'
  rw [mul_assoc _ ((r/R)^(s*p/(p-1)))]
  exact estimate hp hs₀ hc hK hk hP he h hi hn' hr hr'

#print axioms nonlocal_harnack

end NonLocalLib.Application.E2.Harnack
