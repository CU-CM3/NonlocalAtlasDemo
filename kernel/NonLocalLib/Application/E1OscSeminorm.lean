module

public import NonLocalLib.Application.E1OscSum
public import NonLocalLib.Application.E1OscTheory
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Hölder seminorm as a supremum of difference quotients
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

variable {Q : ℝ≥0∞}

def quotients (u : E → ℝ) (B : Set E) (β : ℝ) :=
  {z : ℝ | ∃ x ∈ B, ∃ y ∈ B, |u x-u y| / dist x y ^ β = z}

def seminorm (u : E → ℝ) (B : Set E) (β : ℝ) := sSup (quotients u B β)

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E]
    [NormedSpace ℝ E] in
theorem HolderOn.seminorm_le (hu : HolderOn u B β K)
    (hB : B.Nonempty) (hK : 0 ≤ K) :
    BddAbove (quotients u B β) ∧ 0 ≤ seminorm u B β ∧ seminorm u B β ≤ K := by
  obtain ⟨o,ho⟩ := hB
  have hz : 0 ∈ quotients u B β := ⟨o,ho,o,ho,by simp⟩
  have h : K ∈ upperBounds (quotients u B β) := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    by_cases he : x = y
    · simpa only [he,sub_self,abs_zero,zero_div] using hK
    exact (div_le_iff₀ (rpow_pos_of_pos (dist_pos.mpr he) β)).mpr (hu x hx y hy)
  exact ⟨⟨_,h⟩,le_csSup ⟨_,h⟩ hz,csSup_le ⟨_,hz⟩ h⟩

def dataSize (μ : Measure E) (p σ : ℝ) (Q : ℝ≥0∞) (f u : E → ℝ) (o : E) (R : ℝ) :=
  total p (normOn μ f o R Q) (normOn μ u o R ∞) (tailSize μ p σ u o R)

def rhs (μ : Measure E) (p σ : ℝ) (Q : ℝ≥0∞) (f u : E → ℝ) (o : E) (R : ℝ) :=
  powers p (normOn μ f o R Q) (normOn μ u o R ∞) (tailSize μ p σ u o R)

omit [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem data_power (hp : 1 < p) (hR : 0 < R) (μ : Measure E) (σ : ℝ) (Q : ℝ≥0∞)
    (f u : E → ℝ) (o : E) :
    dataSize μ p σ Q f u o R ^ p ≤ (2:ℝ)^p * 2^p * rhs μ p σ Q f u o R :=
  total_power hp ENNReal.toReal_nonneg ENNReal.toReal_nonneg (tail_nn μ p σ u o hR)

end NonLocalLib.Application.E1.Osc
