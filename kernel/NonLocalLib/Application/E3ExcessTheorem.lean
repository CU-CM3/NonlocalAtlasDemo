module

public import NonLocalLib.Application.E3ExcessContinuous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Global excess decay for solutions to (1.30)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Excess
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

variable {Φ : ℝ → ℝ}
open E3Signed

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

-- claim: E3-t1-6@1
/-- Theorem 1.6 of the first version. The global excess (1.27) uses
the actual integral mean at each radius. The weighted integral in (1.31)
is finite. No oscillation estimate or regularity is assumed, only the
distributional equation with (1.3) and the off-diagonal bounds (1.4). -/
theorem global_decay (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : s ∈ Ioo (0:ℝ) 1) (L : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α < s*p / expo p ∧ 0 < C ∧
      ∀ (Ω : Set E) (K : E → E → ℝ) (Φ : ℝ → ℝ) (v : E → ℝ),
        IsOpen Ω → Space μ p (order E s p) v →
        EffectiveWeight.Law Φ p L → Continuous Φ →
        Measurable (fun z : E × E => K z.1 z.2) → Bounds (order E s p) L K →
        Distributional μ Ω K Φ v →
        ∀ (o : E) (R r ρ : ℝ), ball o R ⊆ Ω → 0 < ρ → ρ ≤ r → r ≤ R →
          IntervalIntegrable (densityAt (globalValue μ p (s*p) v o) (s*p/expo p) r)
            volume r R ∧
          globalValue μ p (s*p) v o ρ ≤
            C*(ρ/r)^α*mixed (globalValue μ p (s*p) v o) (s*p/expo p) r R := by
  have h := zero_lt_one.trans hp
  have hs₀ := mul_pos hs.1 h
  have hs₁ := mul_lt_of_lt_one_left h hs.2
  have hL : 0 ≤ contrast L := mul_self_nonneg _
  obtain ⟨θ,α,C,hc⟩ := choose_family μ hp hs₀ hs₁ hL
  obtain ⟨W,hW,hw⟩ := power_decay hc
  refine ⟨α,W*(2*W*2^(s*p/expo p)),hc.power,cap_max hc.cap hp hs₀,by positivity,?_⟩
  intro Ω K Φ v hΩ hu hl hΦ hm hb he o R r ρ hi hρ hρ' hr'
  have h₀ := from_law hp hs₀ hs₁ hΩ hu hl hΦ hm hb he
  exact hw.integrated hW hc.power h₀ hi hρ hρ' hr' (div_pos hs₀ (expo_pos p))

#print axioms global_decay

end NonLocalLib.Application.E3.Excess
