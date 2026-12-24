module

public import NonLocalLib.Application.N15LocalCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace NonLocalLib.Application.N15.Fractional

variable {n : ℕ} {s ε C R : ℝ} {Ω : Set (Space n)} {u v f : Space n → ℝ}
    {W : Set (Space n → ℝ)}

variable {w : Space n → ℝ}


variable {h γ α d t : ℝ}

def gradedSize (α d t : ℝ) :=
  if d = 0 then t^α else t^(2*α)*d^(-α)

/-- A cell either belongs to the first layer or has a patch separated
by d. A bounded constant in the diameter comparison may be included
in the localization constant. -/
def Mesh (h α γ d t : ℝ) : Prop :=
  0 ≤ t ∧ ((d = 0 ∧ t ≤ h^γ) ∨ (0 < d ∧ h^γ ≤ d ∧ t ≤ h*d^α))

lemma mesh_bound (hh : 0 < h) (he : 0 < ε) (small : ε ≤ 1/5)
    (ha : α = 1/2-ε) (grade : γ*(1-α) = 1) (m : Mesh h α γ d t) :
    gradedSize α d t ≤ h^(γ*α) := by
  have a : 0 < α := by linarith
  rcases m with ⟨ht,⟨rfl,b⟩|⟨hd,h₀,h₁⟩⟩
  · rw [gradedSize,ite_eq_left rfl,Real.rpow_mul hh.le]
    exact Real.rpow_le_rpow ht b a.le
  rw [gradedSize,ite_eq_right hd.ne']
  apply (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow ht h₁ (by positivity : 0 ≤ 2*α)) (by positivity : 0 ≤ d^(-α))).trans
  rw [Real.mul_rpow hh.le (by positivity),← Real.rpow_mul hd.le,mul_assoc,
    ← Real.rpow_add hd]
  have neg : α*(2*α) + -α ≤ 0 := by nlinarith [mul_pos a he]
  apply (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) h₀ neg) (by positivity : 0 ≤ h^(2*α))).trans_eq
  rw [← Real.rpow_mul hh.le,← Real.rpow_add hh]
  congr 1
  linarith only [congrArg (fun t : ℝ => t*α) grade]

lemma graded_log (hh : 0 < h) (small : h < 1) (choice : ε = |log h|⁻¹)
    (ha : α = 1/2-ε) (hg : 0 < γ) (grade : γ*(1-α)=1) :
    h^(γ*α) ≤ exp 4*h := by
  have neg := Real.log_neg hh small
  have he : 0 < ε := by rw [choice]; exact inv_pos.mpr (abs_pos.mpr neg.ne)
  have g₂ : γ ≤ 2 := by nlinarith [mul_pos hg he]
  have bound : 1-4*ε ≤ γ*α := by nlinarith [mul_le_mul_of_nonneg_right g₂ he.le]
  apply (Real.rpow_le_rpow_of_exponent_ge hh small.le bound).trans_eq
  rw [Real.rpow_def_of_pos hh,choice,abs_of_neg neg,inv_neg,
    show log h*(1-4*(-(log h)⁻¹)) = 4+log h by field_simp [neg.ne]; ring,
    exp_add,exp_log hh]

end NonLocalLib.Application.N15.Fractional
