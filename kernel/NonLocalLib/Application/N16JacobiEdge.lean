module

public import NonLocalLib.Application.N16JacobiEndpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evaluating the boundary term in every orientation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel

variable {s t a b c d w p q x y z r R δ ε : ℝ} {i j k m n : ℕ}
variable {A B M C H L : ℝ} {F D : ℝ → ℝ}
variable {U V D₀ ρ : ℝ}

theorem index_pos (hl : s < 1) (hj : 0 < j) : 0 < (j:ℝ)-s := by
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj
  linarith

theorem endpoint_beta_right (hs : 0 < s) (hl : s < 1) (hj : 0 < j) (hb : 0 < b) :
    total s (s+j) 0 b = -((2*b)^(2*j)) * beta ((j:ℝ)-s) (s+j+1) := by
  let G := both s (s+j) 0 b
  have h := integral_comp_mul_left_Ioi' G 0 (show 0 < 2*b by positivity)
  rw [mul_zero,smul_eq_mul,← integral_const_mul] at h
  let f := density ((j:ℝ)-s) (s+j+1)
  have he : EqOn (fun r => 2*b*G (2*b*r))
      (fun r => -((2*b)^(2*j)) * (Ioc 0 1).indicator f r) (Ioi 0) := by
    intro r hr
    dsimp only
    by_cases hr' : r ≤ 1
    · rw [indicator_of_mem (show r ∈ Ioc (0:ℝ) 1 from ⟨hr,hr'⟩)]
      exact endpoint_density hs j hb ⟨hr,hr'⟩
    rw [indicator_of_notMem (show r ∉ Ioc (0:ℝ) 1 from fun h => hr' h.2),mul_zero]
    exact mul_eq_zero_of_right _ (endpoint_outside (by positivity) hb (lt_of_not_ge hr'))
  rw [total,← h,setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul,
    setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le zero_le_one]
  rw [beta_eq (index_pos hl hj) (by positivity)]

theorem total_even (s p t b : ℝ) : total s p t (-b) = total s p t b := by
  simp only [total,both,neg_neg,add_comm]

theorem endpoint_beta (hs : 0 < s) (hl : s < 1) (hj : 0 < j) (b : ℝ) :
    total s (s+j) 0 b = -((2*b)^(2*j)) * beta ((j:ℝ)-s) (s+j+1) := by
  rcases lt_trichotomy b 0 with h|h|h
  · rw [← total_even,endpoint_beta_right hs hl hj (neg_pos.mpr h),mul_neg,pow_mul,pow_mul _ 2 j,neg_sq]
  · have he : total s (s+j) 0 b = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro r hr
      rw [both,ray_null (by positivity) h.le hr,ray_null (by positivity) (by linarith) hr,add_zero]
    rw [he,h,mul_zero,zero_pow (by positivity : 2*j ≠ 0),neg_zero,zero_mul]
  exact endpoint_beta_right hs hl hj h

end NonLocalLib.Application.N16.Jacobi
