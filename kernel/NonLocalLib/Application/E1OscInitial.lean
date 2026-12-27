module

public import NonLocalLib.Application.E1OscStart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Starting the oscillation at the original radius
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

def Initial (μ : Measure E) (p σ L C : ℝ) : Prop :=
  ∀ (Ω : Set E) (K : E → E → ℝ) (u : E → ℝ) (o : E) (R ρ H : ℝ),
    Solution μ Ω p (dim E+σ) L K 0 u → ball o (2*R) ⊆ Ω → 0 < R →
    R/2 ≤ ρ → ρ ≤ R → 0 < H →
    C * (average μ p u o (2*R) + tailSize μ p σ u o ρ) ≤ H →
    Band μ p σ u o R H

theorem first_band (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : 0 < σ) (hs' : σ < p) (L : ℝ) : ∃ C > (0:ℝ), Initial μ p σ L C := by
  have hp' := zero_lt_one.trans hp
  obtain ⟨D,Z,h⟩ := pick μ hp' hs (cost μ p σ L 1)
  obtain ⟨C,hC,h₁,h₂⟩ := choose_height μ hp h.pos Z σ
  have hC' := zero_lt_one.trans_le hC
  refine ⟨C,hC',?_⟩
  intro Ω K u o R ρ H hu hi hR hr hρ hH hl
  have hR' : 0 < 2*R := by positivity
  have hρ' := (half_pos hR).trans_le hr
  have hm := avg_nn μ p u o (2*R)
  have ht := tail_nn μ p σ u o hρ'
  have h₀ := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht) hC'.le).trans hl
  have h₃ := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm) hC'.le).trans hl
  have ha := start_average hp' hR' hC' h₁ h.pos h₀
  have hb := start_tail hp hs hρ' hρ (by linarith : 2*R ≤ 4*ρ) hR' hC' h₂ hu.tail h₃
  have hd : 4/(1-(1:ℝ)/2) ≤ D := by norm_num; linarith [h.base]
  have hx := h.both hp hs hs' hu hi hR' hH le_rfl (by norm_num : (1:ℝ)/2 < 1) hd ha
    (by rwa [show 2*R/2 = R by ring])
  rw [show (1:ℝ)/2*(2*R) = R by ring] at hx
  have hy := start_tail hp hs hρ' hρ (by linarith : R ≤ 4*ρ) hR hC' h₂ hu.tail h₃
  exact ⟨hx,hy.trans (le_mul_of_one_le_left (by positivity) (allowance_ge _ _ _))⟩

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
theorem hom_rate (hp : 1 < p) (hα : α < σ/p) (h₀ : 0 < α) : α*(p-1) ≤ σ-dim E*0 := by
  rw [mul_zero,sub_zero]
  linarith only [(lt_div_iff₀ (zero_lt_one.trans hp)).mp hα,h₀]

theorem Band.both (hB : Band μ p σ u o R H) (h : Step μ p σ L θ α 0 M)
    (hθ : 0 < θ) (hθ' : θ < 1) (hα : 0 < α) (hα' : α < σ/p)
    (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u)
    (hin : ball o R ⊆ Ω) (hR : 0 < R) (hH : 0 < H)
    (hr : 0 < r) (hr' : r ≤ R) :
    RangeAt μ u o r (θ^(-α)*(r/R)^α*H) :=
  h.ranges hp hs hs' hθ hθ' le_rfl (hom_rate hp hα' hα) hu hin hR hH hB
    (null_source _ _) (by rw [mul_zero];positivity) hα hr hr'

#print axioms first_band

end NonLocalLib.Application.E1.Osc
