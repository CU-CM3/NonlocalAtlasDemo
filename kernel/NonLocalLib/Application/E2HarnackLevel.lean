module

public import NonLocalLib.Application.E2HarnackSmall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · A low value bounds the total opposite-sign interaction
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

def Tested (μ : Measure E) (p σ L T C : ℝ) : Prop :=
  ∀ (Ω : Set E) (K : E → E → ℝ) (u : E → ℝ) (o : E) (R h : ℝ),
    Solution μ Ω p (dim E+σ) L K 0 u → ball o R ⊆ Ω → 0 < R → 0 < h →
    (∀ᵐ x ∂μ.restrict (ball o R), u x ≤ h) →
    R^σ * outer μ p σ u o (R/4) ≤ T*h^(p-1) →
    (¬ ∀ᵐ x ∂μ.restrict (ball o (R/2)), u x ≤ h/2) →
    negativeMoment μ p σ u o R ≤ C*h^(p-1)

theorem tested (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : 0 < σ) (hs' : σ < p) (L : ℝ) (hT : 0 ≤ T₀) :
    ∃ C > (0:ℝ), Tested μ p σ L T₀ C := by
  obtain ⟨l,hl,h⟩ := small_entry μ hp hs hs' L hT
  let A := (2:ℝ)^(-(dim E+σ))
  have hA : 0 < A := by unfold A;positivity
  let C := max 1 (cost8 μ p σ L T₀ / (A*l))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hc : cost8 μ p σ L T₀ ≤ C*(A*l) := (div_le_iff₀ (mul_pos hA hl)).mp (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro Ω K u o R H hu hi hR hH htop ht hh
  have h₀ := outer_mono hp hu o (by positivity : 0 < R/4) (by linarith : R/4 ≤ R)
  have h₁ := product_bound hp hs hs' hu hi hR hH htop
    ((mul_le_mul_of_nonneg_left h₀ (by positivity)).trans ht)
  have h₂ := (lt_of_not_ge (mt (h Ω K u o R H hu hi hR hH ht) hh)).le
  have h₃ := (mul_le_mul_of_nonneg_left h₂
    (mul_nonneg hA.le (negative_nn μ p σ u o hR))).trans h₁
  have h₄ := mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ R^(dim E)*H^p*H^(p-1))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < A*l*R^(dim E)*H^p)
  linarith only [h₃,h₄]

#print axioms tested

end NonLocalLib.Application.E2.Harnack
