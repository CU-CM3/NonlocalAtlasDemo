module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectOrder
public import NonLocalLib.Application.C9DirectRange
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · An arbitrary finite Sobolev exponent at criticality
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.C9.Direct

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open NonLocalLib.Application.C10 (grad normalization)
open NonLocalLib.Application.C10.Inversion hiding riesz
open NonLocalLib.Application.C10.Average
open scoped ContDiff
open Dirichlet Rotation Scale

variable {n : ℕ} {s p q : ℝ}
local notation "X" => Space n
variable {f : Space n → ℝ} {Ω : Set (Space n)}

variable [Fact (1 ≤ ENNReal.ofReal p)]

variable [NeZero n]


open NonLocalLib.Application.C9.Embedding

omit [Fact (1 ≤ ENNReal.ofReal p)] in
theorem suborder (hp : 1 < p) (h : s*p = n) {r : ℝ} (hr : p < r) :
    ∃ t, 0 < t ∧ t < s ∧ t*p < n ∧ starP n t p = r := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hp' := zero_lt_one.trans hp
  have hr' := hp'.trans hr
  let t := (n:ℝ) * (r-p)/(p*r)
  have ht : 0 < t := div_pos (mul_pos hn (sub_pos.mpr hr)) (by positivity)
  have ht' : n - t*p = n*p/r := by unfold t; field_simp; ring
  have he : t*p < n := sub_pos.mp (ht'.symm ▸ (by positivity : 0 < (n:ℝ)*p/r))
  refine ⟨t,ht,lt_of_mul_lt_mul_right (he.trans_eq h.symm) hp'.le,he,?_⟩
  rw [starP,ht']
  field_simp

theorem critical_mem (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    (hb : Bornology.IsBounded Ω) (h : s*p = n) (r : ℝ) (u : LpR n p) :
    MemLp (smoothOp n p hs u : X → ℝ) (ENNReal.ofReal r) (volume.restrict Ω) := by
  let R := max p r + 1
  have hR : p < R := lt_add_of_le_of_pos (le_max_left _ _) one_pos
  have hr : r ≤ R := (lt_add_of_le_of_pos (le_max_right _ _) one_pos).le
  obtain ⟨t,ht,hts,hsub,he⟩ := suborder hp h hR
  obtain ⟨_,h₁⟩ := controls_star ht (hts.trans hl) hp hsub
  have hi := (h₁ (smoothOp n p (sub_pos.mpr hts) u)).1
  rw [order_Lp hs ht hts hp,he] at hi
  have : IsFiniteMeasure (volume.restrict Ω) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top
  exact (hi.restrict Ω).mono_exponent (ENNReal.ofReal_le_ofReal hr)

end NonLocalLib.Application.C9.Direct
