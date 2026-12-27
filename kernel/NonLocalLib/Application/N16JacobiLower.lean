module

public import NonLocalLib.Application.N16JacobiPaired
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differentiating a positive-part exponent along a chord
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

theorem ray_deriv (hp : 0 < p) (s t b r : ℝ) :
    HasDerivAt (fun z => ray s (p+1) z b r) ((p+1)*ray s p t b r) t := by
  have h : 1 < p+1 := by linarith
  have hd : HasDerivAt (fun z => height z b r) 1 t :=
    ((hasDerivAt_id' t).add_const (2*b*r)).sub_const (r^2)
  convert ((posPow_deriv h t).sub ((posPow_deriv h (height t b r)).comp t hd)).mul_const
    (r^(-(1+2*s))) using 1
  · rfl
  rw [add_sub_cancel_right,ray]
  ring

theorem both_deriv (hp : 0 < p) (s t b r : ℝ) :
    HasDerivAt (fun z => both s (p+1) z b r) ((p+1)*both s p t b r) t := by
  simp only [both,mul_add]
  exact (ray_deriv hp s t b r).add (ray_deriv hp s t (-b) r)

theorem total_cont (hs : 0 < s) (hl : s < 1) (b a d : ℝ) (j : ℕ) :
    ContinuousOn (fun t => total s (s+j+1) t b) (Icc a d) := by
  obtain ⟨F,hF⟩ := dominates_high hs hl a d (abs_nonneg b) j
  exact continuousOn_of_dominated (F:=fun t => both s (s+j+1) t b)
    (fun _ ht => (hF.int (by positivity) ht le_rfl).1)
    (fun _ ht => (ae_restrict_mem measurableSet_Ioi).mono fun _ hr => hF.2 _ ht _ le_rfl _ hr)
    hF.1 (ae_of_all _ fun r t _ => (both_deriv (show 0 < s+(j:ℝ) by positivity)
      s t b r).continuousAt.continuousWithinAt)

theorem total_deriv (hs : 0 < s) (hl : s < 1) (hp : 0 < p) (ht : 0 < t) (b : ℝ) :
    HasDerivAt (fun z => total s (p+1) z b) ((p+1)*total s p t b) t := by
  obtain ⟨F,hF⟩ := dominates_internal hs hl hp (half_pos ht) (t+1) (abs_nonneg b)
  have ha := half_lt_self ht
  have hd : t < t+1 := by linarith
  let μ := volume.restrict (Ioi (0:ℝ))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
    (F:=fun z => both s (p+1) z b) (F':=fun z r => (p+1)*both s p z b r)
    (Icc_mem_nhds ha hd)
    (Eventually.of_forall fun _ => (both_cont (by positivity) _ _ _).aestronglyMeasurable measurableSet_Ioi)
    (both_int hs hl (show 0 < p+1 by positivity) ht b)
    ((both_int hs hl hp ht b).const_mul (p+1)).1
    (bound:=fun r => (p+1)*F r) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr z hz
      rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ p+1)]
      exact mul_le_mul_of_nonneg_left (hF.2 z hz b le_rfl r hr) (by positivity))
    (hF.1.const_mul (p+1))
    (ae_of_all _ fun r z _ => both_deriv hp s z b r)
  rw [total,← integral_const_mul]
  exact h.2

end NonLocalLib.Application.N16.Jacobi
