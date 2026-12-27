module

public import NonLocalLib.Application.E3LowerLevel
public import NonLocalLib.Application.E3LowerShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · A lower-level estimate at exponent p minus one
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Lower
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

open E2.Harnack
def LowMoment (μ : Measure E) (p σ L A : ℝ) :=
  ∀ (Ω : Set E) (J : E → E → ℝ) (u f : E → ℝ) (o : E) (R H : ℝ),
    Solution μ Ω p (dim E+σ) L J f u → (∀ x, 0 ≤ f x) → ball o R ⊆ Ω → 0 < R → 0 < H →
    (∀ᵐ x ∂μ.restrict (ball o R), 0 ≤ u x) →
    R^σ * outside μ p σ (minus u) o R ≤ H^(p-1) →
    (¬ ∀ᵐ x ∂μ.restrict (ball o (R/2)), H/2 ≤ u x) →
    (∫ x in ball o R, |u x|^(p-1) ∂μ) ≤ R^(dim E) * (A * H^(p-1))

theorem low_moment (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : 0 < σ) (hs' : σ < p) (L : ℝ) :
    ∃ A > (0:ℝ), LowMoment μ p σ L A := by
  have hg : Integrable (gain p (dim E+σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hs) (add_lt_add_right hs' _)
  have hT : 0 ≤ liftCost μ p σ := mul_nonneg (by positivity) (reserve_pos _ _ _).le
  obtain ⟨C,hC,hc⟩ := sub_tested μ hp hs hs' L hT
  refine ⟨nearCost μ p C,by have := unit_pos μ;unfold nearCost;positivity,?_⟩
  intro Ω J u f o R H hu hf hi hR hH hn hb hh
  have hv : Solution μ Ω p (dim E+σ) L J (fun x => -f x) (fun x => H-u x) := by
    convert hu.neg.shift hp hg (-H) using 1
    funext x;ring
  have h₁ := shifted_outer hp hR le_rfl hH hg hu hn hb
  have h₂ := hc Ω J _ _ o R H hv (fun x => neg_nonpos.mpr (hf x)) hi hR hH
    (hn.mono fun _ hx => sub_le_self _ hx) h₁ (fun h' => hh (h'.mono fun _ hx => by linarith))
  exact near hp hR hH (hv.inside _ _ hi) hn h₂

#print axioms low_moment

end NonLocalLib.Application.E3.Lower
