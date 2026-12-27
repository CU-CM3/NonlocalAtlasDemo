module

public import NonLocalLib.Application.F5ChartRemainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hölder continuity of the actual derivative by three Taylor remainders
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Chart
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale Passage
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : H →ₗᵢ[ℝ] Space n} {u : Space n → ℝ}
variable {y' z' : H} {f : H → ℝ} {A : H → H →L[ℝ] ℝ}

theorem Estimate.direction (h : Estimate f A α C) (ha : 0 < α) (hc : 0 < C)
    (hy : ‖y'‖ < 1/2) (hz : ‖z'‖ < 1/2)
    (ht : 0 < ‖z'-y'‖) (hu : ‖z'-y'‖ < 1/16)
    (w : H) (hw : ‖w‖=1) :
    ‖(A z'-A y') w‖ ≤ 6*C*(2:ℝ)^α * ‖z'-y'‖^α := by
  let t := ‖z'-y'‖
  let v := z'+t • w
  have h₁ : ‖t • w‖ = t := by rw [norm_smul,hw,mul_one,Real.norm_of_nonneg ht.le]
  have hv : ‖v‖ < 9/16 := by
    have h' := norm_add_le z' (t • w)
    rw [h₁] at h'
    exact h'.trans_lt (by change t < 1/16 at hu; linarith)
  have h₂ : ‖v-z'‖ = t := by unfold v; rw [add_sub_cancel_left,h₁]
  have h₃ : ‖v-y'‖ ≤ 2*t := by
    rw [show v-y' = (z'-y') + t • w by unfold v; abel]
    exact (norm_add_le _ _).trans (by rw [h₁]; change t+t ≤ 2*t; linarith)
  have hp : 0 < t := ht
  have h₄ (x y : H) (hx : ‖x‖ < 9/16) (hy : ‖y‖ < 9/16) (hxy : ‖y-x‖ ≤ 2*t) :
      |f y - f x - A x (y-x)| ≤ C * (2*t)^α * (2*t) :=
    (h _ hx _ hy).trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hxy ha.le) hc.le) hxy (norm_nonneg _) (by positivity))
  have hy' : ‖y'‖ < 9/16 := by linarith
  have hz' : ‖z'‖ < 9/16 := by linarith
  have h₅ := abs_le.mp (h₄ y' z' hy' hz' (by change t ≤ 2*t; linarith))
  have h₆ := abs_le.mp (h₄ y' v hy' hv h₃)
  have h₇ := abs_le.mp (h₄ z' v hz' hv (by linarith))
  have he : t * ((A z' - A y') w) =
      (f v - f y' - A y' (v-y')) - (f z' - f y' - A y' (z'-y')) -
        (f v - f z' - A z' (v-z')) := by
    change t * (A z' w - A y' w) = _
    simp only [v,map_sub,map_add,map_smul,smul_eq_mul]
    ring
  rw [Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,he,abs_of_pos hp,abs_le]
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hp.le] at h₅ h₆ h₇
  change - (t * (6*C*(2:ℝ)^α * t^α)) ≤ _ ∧ _ ≤ t * (6*C*(2:ℝ)^α * t^α)
  constructor <;> linarith only [h₅,h₆,h₇]

theorem Estimate.holder (h : Estimate f A α C) (ha : 0 < α) (hc : 0 < C)
    (hb : ∀ y, ‖y‖ < 9/16 → ‖A y‖ ≤ 2) :
    ∃ K > (0:ℝ), ∀ y, ‖y‖ < 1/2 → ∀ z, ‖z‖ < 1/2 →
      ‖A z - A y‖ ≤ K * ‖z-y‖^α := by
  let d := ((1:ℝ)/16)^α
  have hd : 0 < d := by unfold d; positivity
  let K := max (6*C*(2:ℝ)^α) (4/d)
  have hk : 0 < K := (div_pos (by norm_num) hd).trans_le (le_max_right _ _)
  refine ⟨K,hk,fun y hy z hz => ?_⟩
  by_cases he : z = y
  · simp [he,Real.zero_rpow ha.ne']
  rcases lt_or_ge ‖z-y‖ (1/16) with hu|hu
  · exact ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun w hw =>
      (h.direction ha hc hy hz (norm_sub_pos_iff.mpr he) hu w hw).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  calc
    _ ≤ 4 := by linarith [norm_sub_le (A z) (A y),hb y (by linarith),hb z (by linarith)]
    _ ≤ K*d := (div_le_iff₀ hd).mp (le_max_right _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) hu ha.le) hk.le

end NonLocalLib.Application.F5.Chart
