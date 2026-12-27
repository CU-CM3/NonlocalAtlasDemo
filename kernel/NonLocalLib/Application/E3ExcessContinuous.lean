module

public import NonLocalLib.Application.E3ExcessRecover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Transfer of power decay to the integral inequality (1.31)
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

omit [Nontrivial E] [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Power.compare (h : Power μ p σ L α W) (hW : 0 < W) (ha : 0 < α)
    (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u) (hi : ball o R ⊆ Ω)
    (hr : 0 < r) (hr' : r ≤ R) :
    globalValue μ p σ u o r ≤ W * globalValue μ p σ u o R := by
  have hR := hr.trans_le hr'
  refine (h Ω K₀ u o R r hu hi hr hr').trans (mul_le_mul_of_nonneg_right ?_
    (global_nn _ _ _ _ _ hR))
  exact mul_le_of_le_one_right hW.le
    (rpow_le_one (by positivity) ((div_le_one hR).mpr hr') ha.le)

omit [Nontrivial E] in
theorem Power.integrated (h : Power μ p σ L α W) (hW : 0 < W) (hα : 0 < α)
    (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u) (hi : ball o R ⊆ Ω)
    (hρ : 0 < ρ) (hρ' : ρ ≤ r) (hr' : r ≤ R) (ha : 0 < a) :
    IntervalIntegrable (densityAt (globalValue μ p σ u o) a r) volume r R ∧
    globalValue μ p σ u o ρ ≤ (W*(2*W*2^a))*(ρ/r)^α*mixed (globalValue μ p σ u o) a r R := by
  have hr := hρ.trans_le hρ'
  obtain ⟨hj,hh⟩ := recover hr hr' hW ha (global_measurable μ o p σ hu.measurable)
    (fun t ht => ⟨global_nn _ _ _ _ _ (hr.trans_le ht.1),
      h.compare hW hα hu hi (hr.trans_le ht.1) ht.2⟩)
    (fun t ht => h.compare hW hα hu ((ball_subset_ball ht.2).trans hi) hr ht.1)
  refine ⟨hj,(h Ω K₀ u o r ρ hu ((ball_subset_ball hr').trans hi) hρ hρ').trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)

end NonLocalLib.Application.E3.Excess
