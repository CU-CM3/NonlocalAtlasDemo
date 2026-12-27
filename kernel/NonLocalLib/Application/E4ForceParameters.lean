module

public import NonLocalLib.Application.E4ForceIteration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Uniform parameters for every admissible source exponent
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Force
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

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}
def theta (N σ p : ℝ) (Q : ℝ≥0∞) := min ((σ-N*reciprocal Q)/(p-1)) 1

theorem theta_le (hN : 0 ≤ N) (hp : 1 < p) (σ : ℝ) (Q : ℝ≥0∞) :
    theta N σ p Q ≤ min (σ/(p-1)) 1 :=
  min_le_min (div_le_div_of_nonneg_right
    (sub_le_self _ (mul_nonneg hN (reciprocal_pos Q))) (sub_nonneg.mpr hp.le)) le_rfl

theorem params (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 2 ≤ p)
    (hs : s ∈ Ioo (0:ℝ) 1) (hd : 0 < δ) (hd' : δ < min (s*p/(p-1)) 1) :
    ∃ L > (0:ℝ), Jump μ p L ∧ ∃ γ C K τ P,
      Scheme μ p (s*p) δ γ C (comparison μ p (s*p) δ L) K τ P := by
  have hp' : 1 < p := by linarith
  have hp₀ := zero_lt_one.trans hp'
  have hσ := mul_pos hs.1 hp₀
  have hσ' := mul_lt_of_lt_one_left hp₀ hs.2
  have hg : 0 < s*p-δ*(p-1) := sub_pos.mpr
    ((lt_div_iff₀ (sub_pos.mpr hp')).mp (lt_min_iff.mp hd').1)
  have hg' : s*p-δ*(p-1) < p :=
    (sub_le_self _ (mul_pos hd (sub_pos.mpr hp')).le).trans_lt hσ'
  have h₁ : Integrable (gain p (dim E+s*p)) μ :=
    gain_int μ (lt_add_of_pos_right _ hσ) (add_lt_add_right hσ' _)
  have h₂ : Integrable (gain p (dim E+(s*p-δ*(p-1)))) μ :=
    gain_int μ (lt_add_of_pos_right _ hg) (add_lt_add_right hg' _)
  let Y := price μ p (s*p-δ*(p-1))
  let K := max 2 (Y^((p-1)⁻¹))
  have hY : 0 ≤ Y := price_nn' _ _ _
  have hK : 2 ≤ K := le_max_left _ _
  have hK' : Y ≤ K^(p-1) := by
    have h := rpow_le_rpow (by positivity) (show Y^((p-1)⁻¹) ≤ K from le_max_right _ _)
      (sub_nonneg.mpr hp'.le)
    rwa [rpow_inv_rpow hY (sub_pos.mpr hp').ne'] at h
  obtain ⟨γ,hγ,hγ'⟩ := exists_between hd'
  obtain ⟨C,hC,hc⟩ := decay μ hp hs ⟨hd.trans hγ,hγ'⟩
  obtain ⟨L,hl,hj⟩ := choose_jump μ hp'
  obtain ⟨τ,P,ht⟩ := tune hγ hC (comparison_pos μ p (s*p) hd hl) (show 0 < K by linarith)
  exact ⟨L,hl,hj,γ,C,K,τ,P,hp',hσ,hd,h₁,h₂,hK,hK',hc,ht⟩

end NonLocalLib.Application.E4.Force
