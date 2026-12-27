module

public import NonLocalLib.Application.E1OscLowerTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Tail stability when the midpoint of the range changes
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

def allowance (μ : Measure E) (p σ : ℝ) :=
  (2:ℝ)^(p-1) * (2:ℝ)^(p-1) * (price μ p σ + 1) + 1

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem allowance_ge (μ : Measure E) (p σ : ℝ) : 1 ≤ allowance μ p σ := by
  have := price_nn' μ p σ
  exact le_add_of_nonneg_left (by positivity)

theorem move_tail (hp : 1 < p) (hr : 0 < r) (hr' : r ≤ R) (hH : 0 < H) (hc : |c| ≤ H)
    (hu : Remote μ p (dim E+σ) u)
    (ht : ∀ᵐ x ∂μ.restrict (ball o R), |u x| ≤ H)
    (hT : r^σ * outside μ p σ u o R ≤ H^(p-1))
    (hgain : Integrable (gain p (dim E+σ)) μ) :
    r^σ * outside μ p σ (fun y => u y-c) o r ≤ allowance μ p σ * (H/2)^(p-1) := by
  let v := fun y => u y-c
  let J := far p (dim E+σ) v o
  let M := (2:ℝ)^(p-1)*H^(p-1)
  have hd := sub_nonneg.mpr hp.le
  have h₁ : ∀ᵐ y ∂μ.restrict (ball o R), J y ≤ M * shell (dim E+σ) o y := by
    filter_upwards [ht] with y hy
    rw [mul_comm]
    have hle : |v y| ≤ 2*H := (abs_sub _ _).trans (by linarith)
    have h := rpow_le_rpow (abs_nonneg _) hle hd
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hH.le] at h
    exact mul_le_mul_of_nonneg_left h (rad_nn _ _)
  have h₂ (y : E) : J y ≤ M*shell (dim E+σ) o y + 2^(p-1)*far p (dim E+σ) u o y := by
    have h₀ := (rpow_le_rpow (abs_nonneg _) ((abs_sub (u y) c).trans
      (add_le_add le_rfl hc)) hd).trans (sum_power hd (abs_nonneg _) hH.le)
    refine (mul_le_mul_of_nonneg_left h₀ (rad_nn (dim E+σ) (o-y))).trans_eq ?_
    unfold M far shell;ring
  have he := compare_tail hr (hr.trans_le hr') hr' hgain hu
    (far_nn _ _ _ _) (by unfold M;positivity) h₁ h₂
  refine (mul_le_mul_of_nonneg_left he (rpow_nonneg hr.le σ)).trans ?_
  have h₀ : r^σ*(M*(r^(-σ)*price μ p σ)) = M*price μ p σ := by
    rw [rpow_neg hr.le];field_simp
  rw [mul_add,h₀,mul_left_comm (r^σ),allowance,add_mul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hT
    (show 0 ≤ (2:ℝ)^(p-1) by positivity))).trans ?_
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right
    (show (0:ℝ) ≤ 1 * (H/2)^(p-1) by positivity))
  unfold M
  rw [div_rpow hH.le (by norm_num : (0:ℝ) ≤ 2)]
  field_simp

#print axioms move_tail

end NonLocalLib.Application.E1.Osc
