module

public import NonLocalLib.Application.N16GainTestSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Bounding a lower order test norm by the real energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}

open scoped SchwartzMap ContDiff

variable {n : ℕ}
local notation "X" => C9.Space n
variable {x y z v ξ ζ : C9.Space n}


variable {U V F G : C9.Space n → ℂ} {Ω : Set (C9.Space n)}

def charge (σ : ℝ) := cost (2*σ)^2 + 2*cost (2*σ)*amplify (2*σ)

theorem charge_pos (ha : 0 < σ) (hb : σ < 1/2) : 0 < charge σ := by
  have hc := cost_pos (show 0 < 2*σ by linarith) (by linarith)
  have hd := amp_ge (show 2*σ < 1 by linarith)
  unfold charge
  positivity

theorem charge_le (ha : 0 < σ) (hb : σ < 1/2) (s : ℝ) (hv : ‖v‖ ≤ 1) (N : ℕ) (x : X) :
    W (s-σ) x ^ 2 * ‖D σ v N x‖^2 ≤
      charge σ * (W s x ^ 2 + P s x * (D σ v N x).re) := by
  have h := show ‖D σ v N x‖ ≤ cost (2*σ)*W σ x ^ 2 from wave_bound ha hb hv _ _
  have hh : (0:ℝ) < 2*σ := by linarith
  have ha' : 2*σ < 1 := by linarith
  have hc := cost_pos hh ha'
  have hd := amp_ge ha'
  have hp : 0 ≤ (D σ v N x).re := re_nn _ _ _
  have h₀ := mul_nonneg (P_nn s x) hp
  rcases le_total ‖x‖ 1 with hx|hx
  · have hw (a : ℝ) : W a x = 1 := by rw [W,show rad x = 1 from max_eq_left hx,one_rpow]
    rw [hw (s-σ),hw s,one_pow,one_mul]
    rw [hw σ,one_pow,mul_one] at h
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    have hg : cost (2*σ)^2 ≤ charge σ :=
      le_add_of_nonneg_right (by positivity)
    exact hg.trans (le_mul_of_one_le_right (charge_pos ha hb).le (by linarith))
  have he : P s x = W s x^2 := by
    rw [← W_sq,W,show rad x = ‖x‖ from max_eq_right hx]; rfl
  have hm : ‖D σ v N x‖ ≤ amplify (2*σ) * (2+(D σ v N x).re) :=
    (wave_sector ha' N ⟪v,x⟫).trans (mul_le_mul_of_nonneg_left
      (add_le_add (delta_two _) (sub_le_self _ (delta_nn _))) (by positivity))
  have hh' := mul_le_mul h hm (norm_nonneg _) (by positivity)
  rw [← sq] at hh'
  refine (mul_le_mul_of_nonneg_left hh' (sq_nonneg (W (s-σ) x))).trans ?_
  rw [he]
  have he' : W (s-σ) x ^ 2 * W σ x ^ 2 = W s x^2 := by
    rw [← mul_pow,← W_add,sub_add_cancel]
  have h₁ := mul_nonneg (sq_nonneg (cost (2*σ))) (add_nonneg (sq_nonneg (W s x)) h₀)
  rw [he] at h₁
  have h₂ := mul_nonneg (show 0 ≤ cost (2*σ)*amplify (2*σ)*W s x^2 by positivity) hp
  unfold charge
  linarith only [h₁,h₂,congrArg (fun z => z * (cost (2*σ)*amplify (2*σ)*(2+(D σ v N x).re))) he']

end NonLocalLib.Application.N16.Gain
