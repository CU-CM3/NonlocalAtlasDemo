module

public import NonLocalLib.Application.E3ExcessLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Comparing volume powers at comparable radii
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

def Loss (μ : Measure E) (p D K : ℝ) :=
  D^(dim E) ≤ K^(expo p) ∧ 1+2*unitVol μ * D^(dim E) ≤ K^(p-1)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [Nontrivial E] in
theorem choose_loss (μ : Measure E) (hp : 1 < p) (D : ℝ) : ∃ K > (0:ℝ), Loss μ p D K :=
  ((eventually_gt_atTop (0:ℝ)).and
    (((tendsto_rpow_atTop (expo_pos p)).eventually (eventually_ge_atTop (D^(dim E)))).and
      ((tendsto_rpow_atTop (sub_pos.mpr hp)).eventually
        (eventually_ge_atTop (1+2*unitVol μ * D^(dim E)))))).exists

theorem vol_compare (μ : Measure E) [μ.IsAddHaarMeasure] (o : E)
    (hR : 0 < R) (hr : 0 < r) (hD : 0 < D) (h : R ≤ D*r) :
    μ.real (ball o R) ≤ μ.real (ball o r) * D^(dim E) := by
  rw [volume_formula μ o hR,volume_formula μ o hr]
  have h₀ := rpow_le_rpow hR.le h (dim_pos (E := E)).le
  rw [mul_rpow hD.le hr.le,mul_comm (D^_)] at h₀
  exact (mul_le_mul_of_nonneg_left h₀ (unit_pos μ).le).trans_eq (mul_assoc _ _ _).symm

theorem annulus_cost (μ : Measure E) [μ.IsAddHaarMeasure] (o : E)
    (hR : 0 < R) (hr : 0 < r) (hD : 0 < D) (h : R ≤ D*r)
    (hH : 0 ≤ H) (σ p : ℝ) :
    r^σ * (r^(-(dim E+σ)) * (2*μ.real (ball o R)*H^(p-1))) ≤
      2*unitVol μ * D^(dim E) * H^(p-1) := by
  have hv := vol_compare μ o hR hr hD h
  rw [volume_formula μ o hr] at hv
  rw [← mul_assoc,← rpow_add hr,show σ+ -(dim E+σ) = -dim E by ring,
    rpow_neg hr.le,inv_mul_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ H^(p-1))).trans_eq ?_
  ring

end NonLocalLib.Application.E3.Excess
