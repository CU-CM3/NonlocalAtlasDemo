module

public import NonLocalLib.Application.F4ContinuePairTests
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, simultaneous comparison of all kernel tails

The weight need not be even. The reflected weight treats the second
translation separately. The resulting bound is independent of the
member of the class selected by the upper extremal.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Viscosity
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ} {u v q W k f g : Space n → ℝ} {K : Set (Space n → ℝ)}
  {a b x : Space n} {Ω S : Set (Space n)} {I : Operator n} {δ r M C : ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

def gap (u : X → ℝ) (x a z : X) :=
  |u (a+z) - u (x+z)| + |u (a+ -z) - u (x+ -z)|

def gapSum (u v q : X → ℝ) (x a b z : X) :=
  gap u x a z + gap v x b z + 2 * |q a-q x|

theorem gap_nonneg (u v q : X → ℝ) (x a b z : X) : 0 ≤ gapSum u v q x a b z := by
  unfold gapSum gap; positivity

theorem gap_eq (u W : X → ℝ) (x a : X) :
    (fun z => W z * gap u x a z) =
      (fun z => offset u W x a z + offset u (fun y => W (-y)) x a (-z)) := by
  funext z
  simp [gap,offset,mul_add]

theorem int_gap (hw : Integrable W vol) (hu : Datum u) (x a : X) :
    Integrable (fun z => W z * gap u x a z) vol := by
  rw [gap_eq]
  exact (offset_int hu hw x a).fun_add (offset_int hu hw.comp_neg x a).comp_neg

theorem tendsto_gap (hw : Integrable W vol) (hm : Measurable W) (hp : ∀ z, 0 ≤ W z)
    (hu : Datum u) (x : X) :
    Tendsto (fun a => ∫ z, W z * gap u x a z) (𝓝 x) (𝓝 0) := by
  have h := (weighted_shift hu hm hw hp x).add
    (weighted_shift hu (hm.comp measurable_neg) hw.comp_neg (fun z => hp (-z)) x)
  rw [zero_add] at h
  refine h.congr fun a => ?_
  rw [gap_eq,integral_add (offset_int hu hw x a) (offset_int hu hw.comp_neg x a).comp_neg,
    integral_neg_eq_self]
  rfl

def outer (u v q W : X → ℝ) (x a b z : X) := W z * gapSum u v q x a b z

theorem outer_eq (u v q W : X → ℝ) (x a b : X) :
    outer u v q W x a b = fun z => W z*gap u x a z + W z*gap v x b z +
      2*|q a-q x| * W z := by
  funext z
  unfold outer gapSum
  ring

theorem outer_int (hu : Datum u) (hv : Datum v) (hw : Integrable W vol)
    (q : X → ℝ) (x a b : X) : Integrable (outer u v q W x a b) vol := by
  rw [outer_eq]
  exact ((int_gap hw hu x a).fun_add (int_gap hw hv x b)).fun_add (hw.const_mul _)

theorem outer_limit (hu : Datum u) (hv : Datum v) (hq : ContinuousAt q x)
    (hw : Integrable W vol) (hm : Measurable W) (hp : ∀ z, 0 ≤ W z)
    {a b : ℕ → X} (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 x)) :
    Tendsto (fun i => ∫ z, outer u v q W x (a i) (b i) z) atTop (𝓝 0) := by
  have h₁ := (tendsto_gap hw hm hp hu x).comp ha
  have h₂ := (tendsto_gap hw hm hp hv x).comp hb
  have h₃ := ((((hq.tendsto.comp ha).sub_const (q x)).abs.const_mul 2).mul_const (∫ z, W z))
  have ht := (h₁.add h₂).add h₃
  rw [sub_self,abs_zero,mul_zero,zero_mul,zero_add,zero_add] at ht
  refine ht.congr fun i => ?_
  rw [outer_eq,integral_add ((int_gap hw hu x (a i)).fun_add (int_gap hw hv x (b i)))
    (hw.const_mul _),integral_add (int_gap hw hu x (a i)) (int_gap hw hv x (b i)),
    integral_const_mul]
  rfl

theorem far_jump (h : MaxPair u v q S M a b) (hx : x ∈ S) (hq : Above q (u-v) x)
    (hM : 0 ≤ M) (hr : 0 < r) {z : X} (hz : r ≤ ‖z‖) :
    jump (matched u v q M r a b) 0 z - jump q x z ≤ gapSum u v q x a b z := by
  have h₀ := (mul_nonneg hM (sq_nonneg _)).trans (h.gap hx hq.equal)
  have h₁ := hq.global (x+z)
  have h₂ := hq.global (x+ -z)
  rw [Pi.sub_apply] at h₁ h₂
  have hu := le_abs_self (u (a+z)-u (x+z))
  have hu' := le_abs_self (u (a+ -z)-u (x+ -z))
  have hv := neg_le_abs (v (b+z)-v (x+z))
  have hv' := neg_le_abs (v (b+ -z)-v (x+ -z))
  have ht := neg_le_abs (q a - q x)
  rw [jump,zero_add,zero_add,matched_center _ _ _ _ hr,matched_out _ _ _ _ _ _ hz,
    matched_out _ _ _ _ _ _ (by simpa : r ≤ ‖-z‖)]
  unfold jump gapSum gap
  linarith

#print axioms outer_limit

end NonLocalLib.Application.F4.Viscosity
