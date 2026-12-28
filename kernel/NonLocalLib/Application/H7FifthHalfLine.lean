module

public import NonLocalLib.Application.H7FifthOverlap

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Exact integral of two translated one-sided kernels
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
open NonLocalLib.Application.H9Continue
open NonLocalLib.Kernel.SectorIntegral
open Direction Power UnitGrid
open NonLocalLib.Application.H7Continue (b)
variable {X H Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
  {B s c F : ℝ} {m : X →ₗ[ℝ] X}
variable {Z : Coordinates H E} {P : Response a i V}
open Slide
variable [CompleteSpace H] {L : Direction i m}
  {Rgt : Direction i (LinearMap.id-m)} {e k : H}
  {m' : X →ₗ[ℝ] X} {M : Direction i m'}
variable {N : ℕ} {h : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p q a₀ b₀ r₀ : ℝ}


namespace Energy

theorem lag_zero (q : ℝ) {x y : ℝ} (h : ¬ y < x) : lag q x y = 0 := by
  rw [lag,ite_eq_right h]

theorem overlap_left (q : ℝ) (h : a₀ < b₀) :
    (∫ x, lag q x a₀ * lag q x b₀) = cost q * lag (2*q) b₀ a₀ := by
  let d := b₀-a₀
  let f := fun x => (x:ℝ)^(q-1)*(x+d)^(q-1)
  have hd : 0 < d := sub_pos.mpr h
  have e : (fun x => lag q (x+b₀) a₀ * lag q (x+b₀) b₀) =
      (Ioi (0:ℝ)).indicator f := by
    funext x
    by_cases hx : 0 < x
    · rw [lag,lag,ite_eq_left (by linarith),ite_eq_left (by linarith),indicator_of_mem hx]
      rw [show x+b₀-a₀ = x+d by unfold d; ring,add_sub_cancel_right,mul_comm]
    rw [lag_zero q (show ¬b₀ < x+b₀ by linarith),mul_zero,
      indicator_of_notMem (show x ∉ Ioi (0:ℝ) from hx)]
  have eq := integral_comp_mul_left_Ioi' f 0 hd
  rw [mul_zero,smul_eq_mul] at eq
  have ep : (∫ x in Ioi (0:ℝ), f (d*x)) = d^(q-1) * d^(q-1) * cost q := by
    rw [cost,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hp : 0 < x := hx
    dsimp only [f,profile]
    rw [show d*x+d = d*(x+1) by ring,Real.mul_rpow hd.le hp.le,
      Real.mul_rpow hd.le (by positivity : 0 ≤ x+1)]
    ring
  rw [← integral_add_right_eq_self (fun x => lag q x a₀ * lag q x b₀) b₀,
    e,integral_indicator measurableSet_Ioi,← eq,ep,lag,ite_eq_left h]
  change d*(d^(q-1)*d^(q-1)*cost q) = cost q*d^(2*q-1)
  rw [show 2*q-1 = q-1+(q-1)+1 by ring,Real.rpow_add hd,Real.rpow_add hd,Real.rpow_one]
  ring

theorem overlap (q : ℝ) (h : a₀ ≠ b₀) :
    (∫ x, lag q x a₀ * lag q x b₀) =
      cost q * (lag (2*q) a₀ b₀ + lag (2*q) b₀ a₀) := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [overlap_left q h,lag_zero (2*q) h.not_gt,zero_add]
  rw [show (fun x => lag q x a₀ * lag q x b₀) =
    fun x => lag q x b₀ * lag q x a₀ from funext (fun _ => mul_comm _ _)]
  rw [overlap_left q h,lag_zero (2*q) h.not_gt,add_zero]

theorem overlap_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (h : a₀ ≠ b₀) :
    Integrable (fun x => lag q x a₀ * lag q x b₀) := by
  by_contra hn
  have he := integral_undef hn
  rw [overlap q h] at he
  have hp : 0 < lag (2*q) a₀ b₀ + lag (2*q) b₀ a₀ := by
    rcases lt_or_gt_of_ne h with h|h
    · exact add_pos_of_nonneg_of_pos (lag_nonneg _ _ _) (lag_strict _ h)
    exact add_pos_of_pos_of_nonneg (lag_strict _ h) (lag_nonneg _ _ _)
  exact (mul_pos (cost_pos hq) hp).ne' he

#print axioms overlap
#print axioms overlap_int

end Energy

end NonLocalLib.Application.H7.Fifth
