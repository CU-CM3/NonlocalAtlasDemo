module

public import NonLocalLib.Application.E1OscCompare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Changing the level in the positive tail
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

def reserve (μ : Measure E) (p σ : ℝ) := (4:ℝ)^σ * price μ p σ + 1

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem reserve_pos (μ : Measure E) (p σ : ℝ) : 0 < reserve μ p σ :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (price_nn' μ p σ)) one_pos

theorem lower_tail (hp : 1 < p) (hr : 0 < r) (hr' : r ≤ R) (hh : 0 < h) (hle : h ≤ H)
    (hu : Remote μ p (dim E+σ) u)
    (ht : ∀ᵐ x ∂μ.restrict (ball o R), u x ≤ H)
    (hT : r^σ * outside μ p σ u o R ≤ h^(p-1))
    (hgain : Integrable (gain p (dim E+σ)) μ) :
    r^σ * outer μ p σ (fun y => u y-(H-h)) o (r/4) ≤ reserve μ p σ * h^(p-1) := by
  let v := fun y => u y-(H-h)
  let J := side p (dim E+σ) v o
  have hρ : r/4 ≤ R := by linarith
  have h₁ : ∀ᵐ y ∂μ.restrict (ball o R), J y ≤ h^(p-1) * shell (dim E+σ) o y := by
    filter_upwards [ht] with y hy
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (nonneg _)
      (max_le (show u y-(H-h) ≤ h by linarith) hh.le) (sub_nonneg.mpr hp.le)) (rad_nn _ _)
  have h₂ (y : E) : J y ≤ h^(p-1)*shell (dim E+σ) o y + 1*far p (dim E+σ) u o y := by
    rw [one_mul]
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity) (rad_nn _ _)))
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (nonneg _)
      (exc_le (sub_nonneg.mpr hle) u y) (sub_nonneg.mpr hp.le)) (rad_nn _ _)
  have he := compare_tail (by positivity : 0 < r/4) (hr.trans_le hr') hρ hgain hu
    (side_nn _ _ _ _) (by positivity) h₁ h₂
  refine (mul_le_mul_of_nonneg_left he (rpow_nonneg hr.le σ)).trans ?_
  rw [mul_add,one_mul,reserve,add_mul,one_mul]
  refine add_le_add (le_of_eq ?_) hT
  rw [div_rpow hr.le (by norm_num : (0:ℝ) ≤ 4), rpow_neg hr.le,rpow_neg (by norm_num : (0:ℝ) ≤ 4)]
  field_simp

end NonLocalLib.Application.E1.Osc
