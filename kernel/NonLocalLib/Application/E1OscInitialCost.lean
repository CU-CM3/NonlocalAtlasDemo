module

public import NonLocalLib.Application.E1OscFirstMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · A uniform first-moment threshold on the double ball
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

def charge (μ : Measure E) (p Z : ℝ) :=
  jump (dim E) p Z ^ (p-1) * unitVol μ * (2:ℝ)^(dim E)

omit [BorelSpace E] [Nontrivial E] in
theorem choose_ladder (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p) (hd : 0 < D)
    (Z σ : ℝ) : ∃ C ≥ (1:ℝ), charge μ p Z ≤ unit μ p Z D * C ∧
      (4:ℝ)^σ ≤ C^(p-1) := by
  have hn := unit_pos' μ hd p Z
  obtain ⟨C,hC,h₁,h₂⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop (charge μ p Z / unit μ p Z D)).and
      ((tendsto_rpow_atTop (sub_pos.mpr hp)).eventually (eventually_ge_atTop ((4:ℝ)^σ))))).exists
  exact ⟨C,hC,(div_le_iff₀' hn).mp h₁,h₂⟩

omit [BorelSpace E] in
theorem scale_moment (hd : 0 < D)
    (hR : 0 < R) (hr : R ≤ r) (hH : 0 < H) (hA : 0 ≤ A)
    (h : charge μ p Z ≤ unit μ p Z D * C) (h₀ : C*A ≤ H)
    (i : ℕ) :
    (jump (dim E) p Z ^ (i+1)*H)^(p-1) * (unitVol μ * (2*R)^(dim E) * A) ≤
      unit μ p Z (scale D i) * r^(dim E) * (jump (dim E) p Z ^ i*H)^p := by
  have hj : 0 < jump (dim E) p Z := by unfold jump;positivity
  have hv := unit_pos' μ hd p Z
  have h₁ : charge μ p Z * A ≤ unit μ p Z D * H := (mul_le_mul_of_nonneg_right h hA).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left h₀ hv.le)
  have h₂ := mul_le_mul (rpow_le_rpow hR.le hr (dim_pos (E := E)).le) h₁
    (by unfold charge;have := unit_pos μ;positivity) (by have := hR.trans_le hr;positivity)
  have h₃ := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ (jump (dim E) p Z ^ i*H)^(p-1) by positivity)
  rw [pow_succ',mul_assoc (jump _ _ _),mul_rpow hj.le (by positivity),
    mul_rpow (by norm_num : (0:ℝ) ≤ 2) hR.le,mul_right_comm (unit μ p Z (scale D i)),
    unit_cost μ hd hH]
  unfold charge at h₃
  linarith only [h₃]

end NonLocalLib.Application.E1.Osc
