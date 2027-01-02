module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import NonLocalLib.Kernel.JumpFormSupport
public import NonLocalLib.Kernel.JumpFormClosure
public import NonLocalLib.Application.B8JumpKernel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# B8 · the contribution of the two exterior half-lines
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.B8.Jump

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm

variable {l r x y α c T : ℝ}

def tail (α c x : ℝ) := (Ici x).indicator (fun t => c*t^(-α-1))

theorem outside (ha : 0 < α) (hx : 0 < x) (c : ℝ) :
    Integrable (tail α c x) ∧ ∫ y, tail α c x y = c/α*x^(-α) := by
  have h : -α-1 < -1 := by linarith
  constructor
  · have ht := (integrableOn_Ioi_rpow_of_lt h hx).const_mul c
    exact ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr ht).integrable_indicator measurableSet_Ici
  · rw [tail,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_const_mul,
      integral_Ioi_rpow_of_lt h hx,sub_add_cancel]
    ring

theorem both (hx : x ∈ Ioo l r) (α c y : ℝ) :
    oneWay l r α c (x,y) = tail α c (x-l) (x-y) + tail α c (r-x) (y-x) := by
  rw [oneWay,ite_eq_left hx,tail,tail]
  have hl : x-y ∈ Ici (x-l) ↔ y ≤ l := by rw [mem_Ici]; constructor <;> intro <;> linarith
  have hr : y-x ∈ Ici (r-x) ↔ r ≤ y := by rw [mem_Ici]; constructor <;> intro <;> linarith
  rcases le_or_gt y l with h|h
  · have h' : y < r := h.trans_lt (hx.1.trans hx.2)
    simp [indicator,hl,hr,h,h'.not_ge,h.not_gt,kernel,abs_of_pos (sub_pos.mpr (h.trans_lt hx.1))]
  rcases le_or_gt r y with h'|h'
  · simp [indicator,hl,hr,h.not_ge,h',h'.not_gt,kernel,abs_sub_comm x y,
      abs_of_pos (sub_pos.mpr (hx.2.trans_le h'))]
  simp [indicator,hl,hr,h.not_ge,h'.not_ge,h,h']

theorem inside (ha : 0 < α) (hx : x ∈ Ioo l r) (c : ℝ) :
    Integrable (fun y : ℝ => oneWay l r α c (x,y)) ∧
      ∫ y, oneWay l r α c (x,y) = c/α*(x-l)^(-α)+c/α*(r-x)^(-α) := by
  obtain ⟨h₁,i₁⟩ := outside ha (sub_pos.mpr hx.1) c
  obtain ⟨h₂,i₂⟩ := outside ha (sub_pos.mpr hx.2) c
  have h₃ := (integrable_comp_sub_left (μ := volume) _ x).mpr h₁
  have h₄ : Integrable (fun y => tail α c (r-x) (y-x)) :=
    ((measurePreserving_sub_right volume x).integrable_comp h₂.aestronglyMeasurable).mpr h₂
  simp_rw [both hx]
  refine ⟨h₃.add h₄,?_⟩
  rw [integral_add h₃ h₄,integral_sub_left_eq_self,integral_sub_right_eq_self,i₁,i₂]

end NonLocalLib.Application.B8.Jump
