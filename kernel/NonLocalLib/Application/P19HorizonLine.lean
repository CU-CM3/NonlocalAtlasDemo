module

public import NonLocalLib.Application.P19Translation
public import NonLocalLib.Application.P19SpatialLimit
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-dimensional telescoping on a bounded support for each fixed shift
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Horizon
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open NonLocalLib.Kernel

variable {n : ℕ} {R δ A B K t : ℝ}
local notation "X" => Space n

variable {D : Set (Space n)} {u : Space n → Space n} {v : Space n → ℝ}
variable {ξ h : Space n} {J f : ℝ → ℝ}


def line (v : X → ℝ) (h x : X) := (v (x+h)-v x)^2

def Confined {F : Type} [Zero F] (B : ℝ) (w : X → F) :=
  ∀ x, B < ‖x‖ → w x = 0

theorem line_bound (hv : Confined B v) {m : ℕ} (hm : 2*B < (m:ℝ)*‖h‖) (x : X) :
    v x ^ 2 ≤ (m:ℝ) * ∑ i ∈ Finset.range m, line v h (x+(i:ℝ) • h) := by
  by_cases hx : B < ‖x‖
  · rw [hv x hx,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let F := fun i : ℕ => v (x+(i:ℝ) • h)
  have hf : F m = 0 := by
    apply hv
    have h' := norm_sub_le (x+(m:ℝ) • h) x
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg m)] at h'
    linarith
  have he : F 0 = v x := by simp [F]
  have hk (i : ℕ) : (F (i+1)-F i)^2 = line v h (x+(i:ℝ) • h) := by
    simp only [F,line,Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_assoc]
  have hc := sq_sum_le_card_mul_sum_sq (s:=Finset.range m) (f:=fun i => F (i+1)-F i)
  simpa only [Finset.sum_range_sub,hf,he,zero_sub,neg_sq,Finset.card_range,hk] using hc

theorem line_int (hi : Integrable (line v h)) (hv : Confined B v)
    {m : ℕ} (hm : 2*B < (m:ℝ)*‖h‖) :
    (∫ x, v x^2) ≤ (m:ℝ)^2 * (∫ x, line v h x) := by
  have hj (i : ℕ) : Integrable (fun x => line v h (x+(i:ℝ) • h)) :=
    hi.comp_add_right _
  have hk := integrable_finsetSum (Finset.range m) (fun i _ => hj i)
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg (v x)) (hk.const_mul (m:ℝ))
    (ae_of_all _ (line_bound hv hm))).trans_eq ?_
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hj i)]
  simp only [integral_add_right_eq_self,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

end NonLocalLib.Application.P19.Horizon
