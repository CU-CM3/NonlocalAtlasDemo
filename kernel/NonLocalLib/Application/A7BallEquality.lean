module

public import NonLocalLib.Application.A7BallExcess
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Rayleigh comparison and classification of equality
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

variable {f : Space → ℝ} {a : ℝ}

def component (f : Space → ℝ) := (∫ x, q x*f x ∂μ)/(5*V/14)

theorem Tuned.comparison (ha : Tuned a) (hf : MemLp f 2 μ) (hm : (∫ x, f x ∂μ) = 0) :
    excessForm a f f ≤ 0 ∧ (0 ≤ excessForm a f f →
      f =ᵐ[μ] fun x => component f*ψ a x) := by
  let c := component f
  have hn : (∫ x, remove a c f x ∂μ) = 0 := by
    unfold remove
    rw [integral_sub (mem_one hf) ((mem_one ha.vector).const_mul c),
      integral_const_mul,ha.mean,hm,mul_zero,sub_zero]
  have hu : (∫ x, q x*remove a c f x ∂μ) = 0 := by
    have he (x) : q x*remove a c f x = q x*f x - c*(q x*ψ a x) := by unfold remove; ring
    simp_rw [he]
    rw [integral_sub (weight_int (mem_one hf) q_cont) ((weight_int (mem_one ha.vector) q_cont).const_mul _),
      integral_const_mul,ha.coefficient]
    unfold c component
    have hv := vol_pos
    rw [div_mul_cancel₀ _ (by positivity : 5*V/14 ≠ 0),sub_self]
  have he := ha.remainder_gap (ha.remove_mem hf c) hn hu
  rw [ha.remove_invariant hf c]
  have hv : 0 < V/50 := div_pos vol_pos (by norm_num)
  refine ⟨he.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv.le) (power_nonneg _)),?_⟩
  intro hp
  have hz := power_zero (ha.remove_mem hf c)
    (le_of_mul_le_mul_left (by linarith only [he,hp] : V/50*power (remove a c f) ≤ V/50*0) hv)
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp hx

theorem Tuned.minimum_pos (ha : Tuned a) : 0 < minimum a := by
  unfold minimum
  linarith [ha.pos]

theorem defect_one (a : ℝ) (x) : defect a (fun _ => 1) x = V*minimum a := by
  unfold defect K
  simp_rw [mul_one,row_integral]
  ring

theorem Tuned.classify (ha : Tuned a) (hf : MemLp f 2 μ) (hd : defect a f =ᵐ[μ] 0) :
    f =ᵐ[μ] fun x => component f*ψ a x := by
  have he (g) (hg : MemLp g 2 μ) : excessForm a g f = 0 := by
    rw [defect_form a hg hf]
    apply integral_eq_zero_of_ae
    filter_upwards [hd] with x hx
    rw [hx,Pi.zero_apply,zero_mul]
  have hi : MemLp (fun _ : Space => (1:ℝ)) 2 μ := memLp_const _
  have hm := he _ hi
  rw [excess_symm _ hi hf,defect_form _ hf hi] at hm
  simp_rw [defect_one,integral_const_mul] at hm
  exact (ha.comparison hf ((mul_eq_zero.mp hm).resolve_left
    (mul_pos vol_pos ha.minimum_pos).ne')).2 (he _ hf).ge

end NonLocalLib.Application.A7.Threshold
