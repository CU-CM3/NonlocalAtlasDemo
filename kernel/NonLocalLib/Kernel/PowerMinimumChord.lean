module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Topology
public import NonLocalLib.Kernel.PowerMinimumDensity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A two-sided difference quotient bound from convexity alone
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {t : ℝ}

theorem chord (h : ConvexOn ℝ univ F) (ht : 0 < t) (hl : t ≤ 1) (x v : E) :
    F (x + t • v) - F x ≤ t * (F (x+v) - F x) := by
  have h₁ := h.2 (mem_univ x) (mem_univ (x+v)) (sub_nonneg.mpr hl) ht.le
    (sub_add_cancel 1 t)
  rw [smul_add,← add_assoc,← add_smul,sub_add_cancel,one_smul,smul_eq_mul,smul_eq_mul] at h₁
  linarith only [h₁]

theorem two_sided (h : ConvexOn ℝ univ F) (ht : 0 < t) (hl : t ≤ 1) (x v : E) :
    ‖t⁻¹ * (F (x + t • v) - F x)‖ ≤ |F (x+v) - F x| + |F (x-v) - F x| := by
  have hm := h.2 (mem_univ (x+t • v)) (mem_univ (x-t • v))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [← smul_add,add_add_sub_cancel,← two_smul ℝ,smul_smul,
    show (1/2:ℝ)*2=1 by norm_num,one_smul,smul_eq_mul,smul_eq_mul] at hm
  rw [Real.norm_eq_abs,abs_le,le_inv_mul_iff₀ ht,inv_mul_le_iff₀ ht]
  have hl₁ := mul_le_mul_of_nonneg_left (le_abs_self (F (x-v) - F x)) ht.le
  have hl₂ := mul_le_mul_of_nonneg_left (le_abs_self (F (x+v) - F x)) ht.le
  have h₁ := chord h ht hl x (-v)
  rw [smul_neg,← sub_eq_add_neg,← sub_eq_add_neg] at h₁
  constructor
  · linarith only [hm,h₁,hl₁,mul_nonneg ht.le (abs_nonneg (F (x+v) - F x))]
  · linarith only [hl₂,chord h ht hl x v,mul_nonneg ht.le (abs_nonneg (F (x-v) - F x))]

end NonLocalLib.Kernel.PowerMinimum
