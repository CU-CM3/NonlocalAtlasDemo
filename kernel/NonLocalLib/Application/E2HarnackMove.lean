module

public import NonLocalLib.Application.E2HarnackFar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · Moving the exterior radius in the energy estimate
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
def moveCost (μ : Measure E) (p σ C : ℝ) := farCost μ p σ C + 4^(dim E+σ)*nearCost μ p C

omit [Nontrivial E] in
theorem move (hp : 1 < p) (hs : 0 < σ) (ht : 0 < t)
    (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u)
    (hi : ball o t ⊆ Ω)
    (hn : (∫ x in ball o t, |u x|^(p-1) ∂μ) ≤ t^(dim E) * (nearCost μ p C * h^(p-1)))
    (hf : t^σ * outside μ p σ u o t ≤ farCost μ p σ C * h^(p-1)) :
    t^σ * outside μ p σ u o (t/4) ≤ moveCost μ p σ C * h^(p-1) := by
  have ha : 0 < dim E+σ := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hs
  have h₀ := annulus hp ha (by positivity : 0 < t/4) (by linarith : t/4 ≤ t)
    (hu.inside o t hi) hu.tail
  refine (mul_le_mul_of_nonneg_left h₀ (rpow_nonneg ht.le σ)).trans ?_
  rw [mul_add,moveCost,add_mul]
  refine add_le_add hf ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hn (by positivity)) (rpow_nonneg ht.le σ)).trans_eq ?_)
  rw [div_rpow ht.le (by norm_num : (0:ℝ) ≤ 4), rpow_neg ht.le,
    rpow_neg (by norm_num : (0:ℝ) ≤ 4),rpow_add ht (dim E) σ]
  field_simp

theorem pick_power (hp : 1 < p) (A : ℝ) : ∃ K : ℝ, 1 ≤ K ∧ A ≤ K^(p-1) := by
  exact ((eventually_ge_atTop (1:ℝ)).and ((tendsto_rpow_atTop (sub_pos.mpr hp)).eventually
    (eventually_ge_atTop A))).exists

omit [Nontrivial E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem absorb (μ : Measure E) (hp : 1 < p) (σ C : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (t h : ℝ), 0 < t → 0 < h →
      t^(dim E)*(nearCost μ p C * h^(p-1)) ≤ t^(dim E)*(K*h)^(p-1) ∧
      moveCost μ p σ C * h^(p-1) ≤ (K*h)^(p-1) := by
  obtain ⟨K,hK,hk⟩ := pick_power hp (max (nearCost μ p C) (moveCost μ p σ C))
  refine ⟨K,hK,?_⟩
  intro t h ht hh
  rw [mul_rpow (zero_le_one.trans hK) hh.le]
  exact ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans hk) (by positivity)) (by positivity),
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hk) (by positivity)⟩

end NonLocalLib.Application.E2.Harnack
