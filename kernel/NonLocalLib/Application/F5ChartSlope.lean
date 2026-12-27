module

public import NonLocalLib.Application.F5ChartFibres
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-valuedness and a linear approximation on the horizontal plane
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

theorem chord_length (hl : Frame e L) (h : TangentAt E p e w α C)
    (hq : q ∈ edge E) (hq' : ‖q‖ < 3/4) (eq : q-p = point L e y' t) :
    ‖q-p‖ ≤ 3 * ‖y'‖ := by
  have h₁ : ‖q-p‖ ≤ ‖y'‖ + |t| := by
    rw [eq,point]
    simpa [norm_smul,hl.unit] using norm_add_le (L y') (t • e)
  have h₂ := h.slope _ hq hq'
  rcases h₂ with h₂|h₂
  · have h₃ : |t| * |⟪w,e⟫| ≤ ‖q-p‖/8 + ‖y'‖ := by
      have ht : t * ⟪w,e⟫ = ⟪w,q-p⟫ - ⟪w,L y'⟫ := by
        rw [eq,point,inner_add_right,real_inner_smul_right,add_sub_cancel_left]
      rw [← abs_mul,ht]
      refine (abs_sub _ _).trans (add_le_add h₂ ?_)
      simpa [h.unit] using abs_real_inner_le_norm w (L y')
    linarith [mul_le_mul_of_nonneg_left h.transverse (abs_nonneg t),norm_nonneg y']
  · rw [eq,vertical hl,← eq] at h₂
    linarith [norm_nonneg y']

theorem fibre_eq (hl : Frame e L) (hg : Good E e α C)
    (hp : point L e y' a ∈ edge E) (hp' : ‖point L e y' a‖ < 3/4)
    (hq : point L e y' b ∈ edge E) (hq' : ‖point L e y' b‖ < 3/4) :
    a = b := by
  obtain ⟨w,h⟩ := hg _ hp hp'
  have hi := chord_length hl h hq hq' (point_diff _ _ _ _)
  rw [sub_self,norm_zero,mul_zero] at hi
  have hi := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hi (norm_nonneg _)))
  exact (vertical hl _ _).symm.trans ((congrArg (fun z => ⟪e,z⟫) hi.symm).trans (vertical hl _ _))

def incline (L : H →ₗᵢ[ℝ] X) (e w : X) : H →L[ℝ] ℝ :=
  (-⟪w,e⟫⁻¹) • ((innerSL ℝ w).comp L.toContinuousLinearMap)

theorem linear_eq (h : TangentAt E p e w α C) (L : H →ₗᵢ[ℝ] X) (y : H) (t : ℝ) :
    (t - incline L e w y) * ⟪w,e⟫ = ⟪w,point L e y t⟫ := by
  have hne : ⟪w,e⟫ ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) h.transverse)
  change (t - (-⟪w,e⟫⁻¹) * ⟪w,L y⟫) * ⟪w,e⟫ = ⟪w,L y + t • e⟫
  rw [inner_add_right,real_inner_smul_right]
  field_simp
  ring

theorem incline_bound (h : TangentAt E p e w α C) (L : H →ₗᵢ[ℝ] X) :
    ‖incline L e w‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro y
  have h₁ := congrArg abs (linear_eq h L y 0)
  simp only [abs_mul,zero_sub,abs_neg,point,zero_smul,add_zero] at h₁
  have h₂ : |⟪w,L y⟫| ≤ ‖y‖ := by simpa [h.unit] using abs_real_inner_le_norm w (L y)
  rw [Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_left h.transverse (abs_nonneg (incline L e w y)),norm_nonneg y]

end NonLocalLib.Application.F5.Chart
