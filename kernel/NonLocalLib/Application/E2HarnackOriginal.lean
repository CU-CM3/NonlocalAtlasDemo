module

public import NonLocalLib.Application.E2HarnackExtrema
public import NonLocalLib.Application.E3Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · Normalization from the paper's smooth test equation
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
theorem normalized (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hl : 0 < l) (hΩ : IsOpen Ω) (hu : Space μ p (dim E+σ) u)
    (hw : E3Transfer.SmoothWeak μ Ω K₀ p u)
    (hm : Measurable (fun z : E × E => K₀ z.1 z.2))
    (hn : ∀ x y, 0 ≤ K₀ x y)
    (hb : ∀ᵐ z ∂μ.prod μ, l ≤ K₀ z.1 z.2 * ‖z.1-z.2‖^(dim E+σ) ∧
      K₀ z.1 z.2 * ‖z.1-z.2‖^(dim E+σ) ≤ L) :
    Solution μ Ω p (dim E+σ) (L/l) (fun x y => K₀ x y/l) 0 u := by
  have hL : l ≤ L := by
    obtain ⟨_,h₀,h₁⟩ := hb.exists
    exact h₀.trans h₁
  have ha : 0 < dim E+σ := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hs
  have hk : Upper μ (dim E+σ) L K₀ :=
    ⟨hl.le.trans hL,hm,hn,hb.mono fun _ h => (E1Interior.compare hl ha h).2⟩
  apply normalize hp hs hs' hl hL hu _ hm hn hb
  intro η hη hf ht _
  exact E3Transfer.transfer hΩ hp hu hk hw hη hf ht

end NonLocalLib.Application.E2.Harnack
