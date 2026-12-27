module

public import NonLocalLib.Application.E2HarnackLevel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · The local moment below the energy exponent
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
def nearCost (μ : Measure E) (p C : ℝ) := (2:ℝ)^(p-1) * (unitVol μ + C)

theorem near (hp : 1 < p) (ht : 0 < t) (hh : 0 < h)
    (hv : Space (μ.restrict (ball o t)) p (dim E+σ) (fun x => h-u x))
    (hn : ∀ᵐ x ∂μ.restrict (ball o t), 0 ≤ u x)
    (hC : negativeMoment μ p σ (fun x => h-u x) o t ≤ C*h^(p-1)) :
    (∫ x in ball o t, |u x|^(p-1) ∂μ) ≤ t^(dim E) * (nearCost μ p C * h^(p-1)) := by
  let _ := finite_ball μ o t
  let v := fun y => h-u y
  have hj := burden_integrable hp hv
  have hk := integrable_const (μ := μ.restrict (ball o t)) (h^(p-1))
  have h₁ : localNeg μ p v o t ≤ t^(dim E)*(C*h^(p-1)) := by
    have hx := le_trans (le_add_of_nonneg_right
      (mul_nonneg (rpow_nonneg ht.le _) (outer_nn _ _ _ _ _ _))) hC
    rw [rpow_neg ht.le,inv_mul_le_iff₀ (by positivity)] at hx
    exact hx
  refine (integral_mono_of_nonneg
    (Eventually.of_forall fun x => rpow_nonneg (abs_nonneg (u x)) (p-1))
    ((hk.add hj).const_mul ((2:ℝ)^(p-1))) ?_).trans ?_
  · filter_upwards [hn] with x hx
    have h₀ : |u x| ≤ h + minus v x := by
      rw [abs_of_nonneg hx]
      unfold minus v clip
      linarith [le_max_left (-(h-u x)) (0:ℝ)]
    exact (rpow_le_rpow (abs_nonneg _) h₀ (sub_nonneg.mpr hp.le)).trans
      (sum_power (sub_nonneg.mpr hp.le) hh.le (nonneg _))
  rw [integral_const_mul,Pi.add_def,integral_add hk hj,setIntegral_const,smul_eq_mul,
    volume_formula μ o ht]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁) (by positivity)).trans_eq ?_
  unfold nearCost
  ring

end NonLocalLib.Application.E2.Harnack
