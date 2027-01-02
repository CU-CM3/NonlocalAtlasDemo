module

public import NonLocalLib.Kernel.ProfileProjection
public import NonLocalLib.Kernel.SquareLoad
public import NonLocalLib.Kernel.ProfileRows
public import NonLocalLib.Kernel.ProfileShift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Subtracting an exact mode and shifting the generator
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ProfileFlow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Semigroup Jump.Square Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {k : Jump.Rate X} {d : X → ℝ} {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

variable {q : Lp ℝ 2 μ} {u : ℝ → Lp ℝ 2 μ} {b : ℝ}

omit [IsFiniteMeasure μ] in
theorem Acts.shifted (h : Acts k d A) (b : ℝ) :
    Acts k (fun x => d x - b) (shift A b) := by
  intro u
  filter_upwards [h u,Lp.coeFn_add (A u) (b • u),Lp.coeFn_smul b u] with x hx hi hj
  change (A u + b • u : Lp ℝ 2 μ) x = _
  rw [hi,Pi.add_apply,hj,Pi.smul_apply,smul_eq_mul,hx]
  ring

omit [IsFiniteMeasure μ] in
theorem Acts.mode (h : Acts k d A) (hq : A q = 0) :
    ∀ᵐ x ∂μ, d x * q x = spread k q x := by
  have he := h q
  rw [hq] at he
  filter_upwards [he,Lp.coeFn_zero ℝ 2 μ] with x hx hz
  rw [hz,Pi.zero_apply] at hx
  linarith

omit [IsFiniteMeasure μ] in
theorem Orbit.subtract (hu : Orbit A u) (hq : A q = 0) (t : ℝ) :
    Orbit A (fun s => u (t+s) - q) := by
  intro s
  rw [map_sub,hq,sub_zero]
  simpa only [Function.comp_def,one_smul] using
    ((hu (t+s)).scomp s ((hasDerivAt_id' s).const_add t)).sub_const q

theorem Acts.broad (h : Acts k d A) (hu : Orbit A u) {a t D C : ℝ} (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hd : ∀ᵐ x ∂μ, a ≤ d x)
    (hc : 0 ≤ C) (hD : 0 ≤ D) (h0 : ∀ᵐ x ∂μ, |u 0 x| ≤ D)
    (he : ∀ s : ℝ, 0 ≤ s → ‖u s‖ ≤ C) :
    ∀ᵐ x ∂μ, |u t x| ≤ D + SquareOrder.ceiling μ k*C*t ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ a → |u t x| ≤ D + SquareOrder.ceiling μ k*C/δ := by
  have hn : 0 ≤ SquareOrder.ceiling μ k := norm_nonneg _
  have hm := SquareOrder.two_rates ht (mul_nonneg hn hc) hD ha hu h0 (by
    intro s hs
    filter_upwards [hd,h (u s)] with x hx hy
    refine ⟨d x,ha.trans hx,hx,?_⟩
    rw [hy,sub_add_cancel,neg_zero,zero_mul,exp_zero,mul_one]
    exact (row_estimate k _ _).trans (mul_le_mul_of_nonneg_left (he s hs.1.le) hn))
  simpa only [neg_zero,zero_mul,exp_zero,mul_one,zero_add] using hm

end NonLocalLib.Kernel.ProfileFlow
