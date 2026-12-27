module

public import NonLocalLib.Application.E1OscInitialCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · An independent bound on the larger interior ball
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

theorem Scheme.coarse (h : Scheme μ p σ (cost μ p σ L 1) D Z) (hD : 32 ≤ D)
    (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u)
    (hin : ball o (2*R) ⊆ Ω) (hR : 0 < R) :
    ∃ H : ℝ, ∀ᵐ x ∂μ.restrict (ball o (3*R/2)), |u x| ≤ H := by
  obtain ⟨C,hC,h₁,h₂⟩ := choose_height μ hp h.pos Z σ
  have hC' := zero_lt_one.trans_le hC
  let H := max 1 (C*(average μ p u o (2*R) + tailSize μ p σ u o R))
  have hm := avg_nn μ p u o (2*R)
  have ht := tail_nn μ p σ u o hR
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have hJ : C * average μ p u o (2*R) ≤ H :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht) hC'.le).trans (le_max_right _ _)
  have hT : C * tailSize μ p σ u o R ≤ H :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm) hC'.le).trans (le_max_right _ _)
  have hR' : 0 < 2*R := by positivity
  have ha := start_average (zero_lt_one.trans hp) hR' hC' h₁ h.pos hJ
  have hb := start_tail hp hs hR le_rfl (by linarith : 2*R ≤ 4*R) hR' hC' h₂ hu.tail hT
  have hc := h.both hp hs hs' hu hin hR' hH (by norm_num : (1:ℝ)/2 ≤ 3/4) (by norm_num)
    (by norm_num;linarith) ha (by rwa [show 2*R/2 = R by ring])
  rw [show (3:ℝ)/4*(2*R) = 3*R/2 by ring] at hc
  exact ⟨_,hc⟩

end NonLocalLib.Application.E1.Osc
