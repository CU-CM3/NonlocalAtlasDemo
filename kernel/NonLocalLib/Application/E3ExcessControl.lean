module

public import NonLocalLib.Application.E3ExcessDefinition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Moment bounds and the actual mean on the ball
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

theorem Control.of_roots (hp : 1 < p) (hr : 0 < r)
    (h₁ : average μ (expo p) v o r ≤ H) (h₂ : tailSize μ p σ v o r ≤ H) :
    Control μ p σ v o r H := by
  have hn := rpow_le_rpow (avg_nn _ _ _ _ _) h₁ (expo_pos p).le
  rw [avg_identity μ v o hr (expo_pos p)] at hn
  refine ⟨(div_le_iff₀' (vol_pos μ o hr)).mp hn,?_⟩
  rw [← tail_power hp hr]
  exact rpow_le_rpow (tail_nn _ _ _ _ _ hr) h₂ (sub_nonneg.mpr hp.le)

theorem Control.of_global (hp : 1 < p) (hr : 0 < r) (hu : globalValue μ p σ u o r ≤ H) :
    Control μ p σ (delta u (ballMean μ u o r)) o r H :=
  Control.of_roots hp hr ((le_add_of_nonneg_right (tail_nn _ _ _ _ _ hr)).trans hu)
    ((le_add_of_nonneg_left (avg_nn _ _ _ _ _)).trans hu)

theorem Control.roots (h : Control μ p σ v o r H) (hp : 1 < p)
    (hr : 0 < r) (hH : 0 ≤ H) :
    average μ (expo p) v o r ≤ H ∧ tailSize μ p σ v o r ≤ H := by
  constructor
  · have hi := (div_le_iff₀' (vol_pos μ o hr)).mpr h.localPart
    rw [← avg_identity μ v o hr (expo_pos p)] at hi
    exact (rpow_le_rpow_iff (avg_nn _ _ _ _ _) hH (expo_pos p)).mp hi
  · have ht := h.distant
    rw [← tail_power hp hr] at ht
    exact (rpow_le_rpow_iff (tail_nn _ _ _ _ _ hr) hH (sub_pos.mpr hp)).mp ht

theorem Control.to_global (h : Control μ p σ (delta u (ballMean μ u o r)) o r H)
    (hp : 1 < p) (hr : 0 < r) (hH : 0 ≤ H) :
    globalValue μ p σ u o r ≤ 2*H := by
  obtain ⟨h₁,h₂⟩ := h.roots hp hr hH
  exact (add_le_add h₁ h₂).trans_eq (two_mul _).symm

end NonLocalLib.Application.E3.Excess
