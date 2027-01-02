module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Topology
public import NonLocalLib.Kernel.PowerMinimumEstimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Small midpoint deficit forces closeness
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {p x y ε C : ℝ}

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [Fact (1 ≤ ENNReal.ofReal p)]

theorem close (μ : Measure Y) (hp : 1 < p) {B r : ℝ} (hB : 0 ≤ B) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : Values μ p, ‖u‖^p ≤ B →
      ‖u‖^p + ‖v‖^p - 2*‖center u v‖^p ≤ 4*δ → dist u v < r := by
  let e := r^p/(2*(B+1))
  have he : 0 < e := by unfold e; positivity
  obtain ⟨L,hL,h⟩ := deficit μ hp he
  let δ := r^p/(10*L)
  refine ⟨δ,by unfold δ; positivity,fun u v hu hc => ?_⟩
  rw [dist_eq_norm,← Real.rpow_lt_rpow_iff (norm_nonneg _) hr.le (zero_lt_one.trans hp)]
  refine (h u v).trans_lt ((add_le_add (mul_le_mul_of_nonneg_left hu he.le)
    (mul_le_mul_of_nonneg_left hc hL.le)).trans_lt ?_)
  have he' : e*(B+1) = r^p/2 := by unfold e; field_simp
  have hd : L*(4*δ) = 4*r^p/10 := by unfold δ; field_simp
  have hrp := Real.rpow_pos_of_pos hr p
  linarith only [he',hd,hrp,he]

end NonLocalLib.Kernel.PowerMinimum
