module

public import NonLocalLib.Application.S10Stability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# S10 · An explicit lower norm comparison on the Cartesian lattice

The zero alias alone supplies the lower bound in Lemma 4.3. This
avoids any uniform upper bound on the infinite alias sum.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S10.Stability

open Real MeasureTheory Set Filter
variable {d : ℕ}

def floorFactor (d : ℕ) : ℝ := ((2/π)^4)^d

lemma floor_pos (d : ℕ) : 0 < floorFactor d := by
  unfold floorFactor
  positivity

lemma sinc_lower {a : ℝ} (ha : |a| ≤ π/2) : 2/π ≤ sinc a := by
  have e : sinc |a| = sinc a := by
    rcases le_total a 0 with h|h
    · rw [abs_of_nonpos h, sinc_neg]
    · rw [abs_of_nonneg h]
  rw [← e]
  rcases (abs_nonneg a).eq_or_lt with h|h
  · rw [← h, sinc_zero,div_le_iff₀ pi_pos]
    linarith only [pi_gt_three]
  · rw [sinc_of_ne_zero h.ne',le_div_iff₀ h]
    exact mul_le_sin h.le ha

lemma central (ξ : Frequency d) (cube : ∀ i, |ξ i| ≤ π) :
    floorFactor d ≤ response ξ 0 := by
  have b (i : Fin d) : (2/π)^4 ≤ sinc (ξ i / 2 + π * ((0 : Alias d) i : ℝ))^4 := by
    simp only [Pi.zero_apply,Int.cast_zero,mul_zero,add_zero]
    refine pow_le_pow_left₀ (by positivity) (sinc_lower ?_) 4
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (cube i) (by norm_num)
  have h := Finset.prod_le_prod₀ (s := Finset.univ) (fun (_ : Fin d) _ =>
    show (0:ℝ) ≤ (2/π)^4 by positivity) (fun i _ => b i)
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,floorFactor,response] using h

def massRow (F : Frequency d → ℝ) (ξ : Frequency d) (j : Alias d) :=
  F ξ * response ξ j ^ 2

/-- Parseval data for a coefficient vector and its interpolant.
The measure includes the normalization and is carried on the frequency cube. -/
structure Parseval (ν : Measure (Frequency d)) (F : Frequency d → ℝ)
    (a b : ℝ) : Prop where
  cube : ∀ᵐ ξ ∂ν, ∀ i, |ξ i| ≤ π
  positive : ∀ᵐ ξ ∂ν, 0 ≤ F ξ
  sum : ∀ᵐ ξ ∂ν, Summable (massRow F ξ)
  first : Integrable F ν
  second : Integrable (fun ξ => ∑' j, massRow F ξ j) ν
  vector : (∫ ξ, F ξ ∂ν) = a^2
  field : (∫ ξ, ∑' j, massRow F ξ j ∂ν) = b^2

lemma lower_norm {ν : Measure (Frequency d)} {F : Frequency d → ℝ} {a b : ℝ}
    (p : Parseval ν F a b) (hb : 0 ≤ b) : floorFactor d * a ≤ b := by
  have h : ∀ᵐ ξ ∂ν, F ξ * floorFactor d ^ 2 ≤ ∑' j, massRow F ξ j := by
    filter_upwards [p.cube,p.positive,p.sum] with ξ cube pos sum
    apply le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (floor_pos d).le (central ξ cube) 2) pos)
    exact sum.le_tsum 0 (fun _ _ => mul_nonneg pos (sq_nonneg _))
  have w := integral_mono_ae (p.first.mul_const (floorFactor d ^ 2)) p.second h
  rw [integral_mul_const,p.vector,p.field] at w
  have bnd : (floorFactor d * a)^2 ≤ b^2 := by rw [mul_pow,mul_comm]; exact w
  exact le_of_sq_le_sq bnd hb

end NonLocalLib.Application.S10.Stability
