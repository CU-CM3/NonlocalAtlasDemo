module

public import NonLocalLib.Application.A7BallRemainder
public import NonLocalLib.Application.A7BallRadial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Removing the singular mode without changing the shifted quadratic form
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

variable {a : ℝ} {f g : Space → ℝ}

def defect (a : ℝ) (f : Space → ℝ) (x : Space) :=
  K a f x - V * D a x * f x

theorem excess_symm (a : ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    excessForm a f g = excessForm a g f := by
  rw [excessForm,excessForm,pair_symm (raw_cont a) (raw_symm a) (mem_one hf) (mem_one hg)]
  congr 2
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem defect_form (a : ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    excessForm a f g = ∫ x, defect a g x*f x ∂μ := by
  have hi : Integrable (fun x => K a g x*f x) μ :=
    (pair_fubini (raw_cont a) (mem_one hf) (mem_one hg)).1
  have hj : Integrable (fun x => D a x*f x*g x) μ :=
    (weight_mem hf (D_cont _)).integrable_mul hg
  unfold excessForm
  change (∫ x, K a g x*f x ∂μ) - _ = _
  rw [← integral_const_mul,← integral_sub hi (hj.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  unfold defect
  ring

def remove (a c : ℝ) (f : Space → ℝ) (x : Space) := f x - c*ψ a x

theorem Tuned.remove_mem (ha : Tuned a) (hf : MemLp f 2 μ) (c : ℝ) :
    MemLp (remove a c f) 2 μ := hf.sub (ha.vector.const_mul c)

theorem Tuned.defect_remove (ha : Tuned a) (hf : MemLp f 2 μ) (c : ℝ) :
    defect a (remove a c f) =ᵐ[μ] defect a f := by
  filter_upwards [ha.eigen] with x hx
  have he : K a (remove a c f) x = K a f x - c*K a (ψ a) x := by
    have hi := weight_int (mem_one hf) (raw_row a x)
    have hj := (weight_int (mem_one ha.vector) (raw_row a x)).const_mul c
    unfold K
    rw [← integral_const_mul,← integral_sub hi hj]
    apply integral_congr_ae
    filter_upwards with y
    unfold remove
    ring
  rw [defect,defect,he,hx,remove]
  ring

theorem Tuned.remove_invariant (ha : Tuned a) (hf : MemLp f 2 μ) (c : ℝ) :
    excessForm a f f = excessForm a (remove a c f) (remove a c f) := by
  have he (g) (hg : MemLp g 2 μ) : excessForm a g f = excessForm a g (remove a c f) := by
    rw [defect_form _ hg hf,defect_form _ hg (ha.remove_mem hf c)]
    apply integral_congr_ae
    filter_upwards [ha.defect_remove hf c] with x hx
    rw [hx]
  rw [he _ hf,excess_symm _ hf (ha.remove_mem hf c),he _ (ha.remove_mem hf c)]

end NonLocalLib.Application.A7.Threshold
