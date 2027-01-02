module

public import NonLocalLib.Application.C9ScaleIdentification
public import NonLocalLib.Application.C9EmbeddingRadial
public import NonLocalLib.Application.C10Blowup
public import NonLocalLib.Application.C9DirichletTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import NonLocalLib.Application.C9EscapeHomogeneous
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · A fixed conjugate-integrable load on an exterior domain
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.C9.Escape

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open NonLocalLib.Application.C10 (grad normalization)
open NonLocalLib.Application.C10.Compact (Khomogeneous)
open scoped ContDiff
open Scale

variable {n : ℕ} {s p q a b r : ℝ}
local notation "X" => Space n
variable {f : Space n → ℝ}

def exterior (n : ℕ) := {x : Space n | 1 < ‖x‖}

def exponent (n : ℕ) (s q : ℝ) := -(n:ℝ)/q - s/2

def load (s q : ℝ) (x : X) :=
  if 1 < ‖x‖ then ‖x‖^(exponent n s q) else 0

theorem open_exterior (n : ℕ) : IsOpen (exterior n) := isOpen_lt continuous_const continuous_norm

theorem measurable (s q : ℝ) : Measurable (load (n := n) s q) :=
  Measurable.ite (open_exterior n).measurableSet (measurable_norm.pow_const _) measurable_const

theorem finite [NeZero n] (hs : 0 < s) (hq : 0 < q) :
    MemLp (load (n := n) s q) (ENNReal.ofReal q) volume := by
  have he : -(s*q/2) < 0 := neg_neg_of_pos (by positivity)
  rw [← integrable_norm_rpow_iff (measurable s q).aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le]
  refine (Embedding.shells (n := n) zero_lt_one he.ne).1.congr (ae_of_all _ fun x => ?_)
  simp only [Embedding.shell,ite_eq_right he.not_gt,load]
  split_ifs with h
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _),exponent,sub_mul,div_mul_cancel₀ _ hq.ne']
    congr 1
    ring
  · rw [norm_zero,Real.zero_rpow hq.ne']

theorem load_pair (s p q : ℝ) (hr : 1 ≤ r) (h : ∀ x, f x ≠ 0 → 1 < ‖x‖) (x : X) :
    load s q (r • x)*test s p r f (r • x) =
      r^(exponent n s q+(s-(n:ℝ)/p)) * (load s q x*f x) := by
  have hr' := zero_lt_one.trans_le hr
  have hs : r⁻¹ • (r • x) = x := inv_smul_smul₀ hr'.ne' x
  by_cases hx : f x = 0
  · simp only [test,hs,hx,mul_zero]
  have hv := h x hx
  have hu : 1 < ‖r • x‖ := by
    rw [norm_smul,Real.norm_of_nonneg hr'.le]
    exact hv.trans_le (le_mul_of_one_le_left (norm_nonneg _) hr)
  simp only [test,hs,load,ite_eq_left hu,ite_eq_left hv]
  rw [norm_smul,Real.norm_of_nonneg hr'.le,Real.mul_rpow hr'.le (norm_nonneg _),Real.rpow_add hr']
  ring

#print axioms load_pair

end NonLocalLib.Application.C9.Escape
