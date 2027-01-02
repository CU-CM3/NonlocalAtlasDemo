module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import NonLocalLib.Kernel.JumpFormSupport
public import NonLocalLib.Kernel.JumpFormClosure
public import NonLocalLib.Application.B8JumpIntegral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# B8 · zero-extended interval data in the actual energy domain
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.B8.Jump

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm

variable {l r x y α c T : ℝ}

abbrev H := Space (volume : Measure ℝ)

def pulse (l r : ℝ) : H :=
  indicatorConstLp 2 (measurableSet_Ioo (a := l) (b := r)) measure_Ioo_lt_top.ne 1

theorem pulse_ae (l r : ℝ) : (pulse l r : ℝ → ℝ) =ᵐ[volume] step l r :=
  indicatorConstLp_coeFn

theorem mass (hr : 0 < r) : ‖pulse 0 r‖ = Real.sqrt r := by
  rw [pulse,norm_indicatorConstLp (by norm_num) (by norm_num),Real.volume_real_Ioo,
    sub_zero,max_eq_left hr.le,Real.sqrt_eq_rpow]
  norm_num

def V (α c : ℝ) := domain (volume : Measure ℝ) (Ioo 0 1) (kernel α c)

theorem admissible (ha : 0 < α) (ha' : α < 1) (hc : 0 < c)
    (hl : 0 ≤ l) (he : l < r) (hr : r ≤ 1) :
    pulse l r ∈ V α c ∧ energy (kernel α c) (pulse l r) = scale α c*(r-l)^(1-α) := by
  obtain ⟨hi,ht⟩ := interval ha ha' he hc
  have hf : ∀ᵐ x : ℝ, x ∉ Ioo (0:ℝ) 1 → step l r x = 0 := by
    refine ae_of_all _ fun x hx => indicator_of_notMem (fun h => hx ?_) _
    exact ⟨hl.trans_lt h.1,h.2.trans_le hr⟩
  rw [← ht]
  exact realized (pulse_ae l r) hf hi

theorem slice (hr : 0 < r) (hr' : r < 1) : pulse 0 1 - pulse r 1 = pulse 0 r := by
  apply Lp.ext
  have ha : ∀ᵐ x : ℝ, x ≠ r := by simp [ae_iff]
  filter_upwards [ha,Lp.coeFn_sub (pulse 0 1) (pulse r 1),
    pulse_ae 0 1,pulse_ae r 1,pulse_ae 0 r] with x hx he h₁ h₂ h₃
  rw [he,Pi.sub_apply,h₁,h₂,h₃]
  simp only [step,indicator,mem_Ioo]
  grind

end NonLocalLib.Application.B8.Jump
