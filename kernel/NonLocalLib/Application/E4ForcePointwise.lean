module

public import NonLocalLib.Application.E4ForceParameters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · From estimates on balls to a pointwise representative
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

omit [Nontrivial E]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}
theorem Scheme.points (h : Scheme μ p σ δ γ C D K τ P)
    (hw : Compared μ p σ δ R U D o u w)
    (hR : 0 < R) (hU : 0 < U) :
    HolderOn (precise μ u) (ball o (R/8)) δ (P*2^δ/R^δ*U) := by
  intro x hx y hy
  have hd := h.positive
  by_cases he : x = y
  · subst y; simp [zero_rpow hd.ne']
  have hxy := dist_pos.mpr he
  let r := min (2*dist x y) (R/4)
  have hr : 0 < r := by unfold r;positivity
  have hr' : r ≤ R/4 := min_le_right _ _
  have hi : y ∈ ball x r := by
    rw [mem_ball] at hx hy ⊢
    rw [dist_comm y x]
    exact lt_min (by linarith) (by linarith only [hx,hy,dist_triangle_right x y o])
  have hh := point_value (h.all_radii hw hx hR hU hr hr') hi
  rw [abs_sub_comm]
  have hp := h.constants.pos
  refine hh.trans ((mul_le_mul_of_nonneg_left
    (rpow_le_rpow hr.le (min_le_left _ _) hd.le) (by positivity)).trans_eq ?_)
  rw [mul_rpow two_pos.le hxy.le]
  ring

theorem Scheme.vanish (h : Scheme μ p σ δ γ C D K τ P)
    (hw : Compared μ p σ δ R U D o u w)
    (hR : 0 < R) (hU : 0 < U) (he : 0 < ε) :
    ∃ r > (0:ℝ), RangeAt μ u o r ε := by
  let B := P*(U/R^δ)
  have hp := h.constants.pos
  have hd := h.positive
  have hb : 0 < B := by unfold B;positivity
  let r := min (R/4) ((ε/B)^(δ⁻¹))
  have hr : 0 < r := by unfold r;positivity
  have hr' : r ≤ R/4 := min_le_left _ _
  refine ⟨r,hr,precise μ u o,?_⟩
  have h₁ := h.all_radii hw (mem_ball_self (by positivity)) hR hU hr hr'
  refine h₁.mono (fun _ hy => hy.trans ?_)
  change B*r^δ ≤ ε
  rw [mul_comm,← le_div_iff₀ hb]
  exact (rpow_le_rpow hr.le (min_le_right _ _) hd.le).trans_eq
    (rpow_inv_rpow (by positivity) hd.ne')

end NonLocalLib.Application.E4.Force
