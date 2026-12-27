module

public import NonLocalLib.Application.E3ExcessCenter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Enter the oscillation iteration from the global excess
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

def Entry (μ : Measure E) (p σ L A : ℝ) : Prop :=
  ∀ (Ω : Set E) (K : E → E → ℝ) (u : E → ℝ) (o : E) (R H : ℝ),
    Solution μ Ω p (dim E+σ) L K 0 u → ball o R ⊆ Ω → 0 < R → 0 < H →
      globalValue μ p σ u o R ≤ H →
      Band μ p σ (delta u (ballMean μ u o R)) o (R/2) (A*H)

theorem entry (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : 0 < σ) (hs' : σ < p) (L : ℝ) :
    ∃ A > (0:ℝ), Entry μ p σ L A := by
  obtain ⟨D,hD,h⟩ := from_first μ hp hs hs' L
  obtain ⟨K,hK,hk⟩ := choose_loss μ hp 4
  refine ⟨D*(2+K),by positivity,?_⟩
  intro Ω K₀ u o R H hu hi hR hH he
  have hg : Integrable (gain p (dim E+σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hs) (add_lt_add_right hs' _)
  let v := delta u (ballMean μ u o R)
  have hv : Solution μ Ω p (dim E+σ) L K₀ 0 v := hu.shift hp hg _
  have hc : Control μ p σ v o R H := Control.of_global hp hR he
  have ht := hv.inside o R hi
  have h₁ := hc.first hp hR hH ht
  have hr : 0 < R/2/2 := by positivity
  have h₂ := hc.shrink hp hs hr (by linarith) (by norm_num : (0:ℝ) < 4) (by linarith)
    hH ht hv.tail hK hk
  have h₃ := (h₂.roots hp hr (mul_pos hK hH).le).2
  refine h Ω K₀ v o (R/2) _ hv (by rwa [show 2*(R/2) = R by ring])
    (half_pos hR) (by positivity) ?_
  rw [show 2*(R/2) = R by ring,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₃) hD.le

end NonLocalLib.Application.E3.Excess
