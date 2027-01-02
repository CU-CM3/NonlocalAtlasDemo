module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.MetricSpace.Contracting
public import NonLocalLib.Kernel.MintyStepEuler
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Cell averages of the implicit velocity
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.MintyStep

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {F : X → X} {K : ℝ} {S : Set X} {x y : X}

variable {q : ℕ → X} {n : ℕ} {a b h T : ℝ}

def stair (h : ℝ) (q : ℕ → X) (t : ℝ) := q (⌊t/h⌋₊+1)

omit [InnerProductSpace ℝ X] [CompleteSpace X] in
theorem stair_meas (q : ℕ → X) (h : ℝ) : StronglyMeasurable (stair h q) := by
  have hf : Measurable (fun t : ℝ => ⌊t/h⌋₊) := by fun_prop
  have hc : Continuous (fun n : ℕ => q (n+1)) := continuous_of_discreteTopology
  exact hc.stronglyMeasurable.comp_measurable hf

omit [InnerProductSpace ℝ X] [CompleteSpace X] in
theorem stair_int (hb : ∀ n, ‖q n‖ ≤ K) (h a b : ℝ) :
    IntervalIntegrable (stair h q) volume a b := by
  rw [intervalIntegrable_iff]
  unfold uIoc
  exact (MemLp.of_bound (p := 1) (stair_meas q h).aestronglyMeasurable K
    (ae_of_all _ fun _ => hb _)).integrable le_rfl

theorem partial_cell (hh : 0 < h) (q : ℕ → X)
    (ha : n*h ≤ b) (hb : b ≤ ((n:ℝ)+1)*h) :
    (∫ t in (n:ℝ)*h..b, stair h q t) = (b-n*h) • q (n+1) := by
  rw [← intervalIntegral.integral_const (a := n*h) (b := b) (c := q (n+1)),
    intervalIntegral.integral_of_le ha,intervalIntegral.integral_of_le ha]
  apply integral_congr_ae
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h₀ : 0 ≤ t := le_trans (by positivity : 0 ≤ (n:ℝ)*h) ht.1.le
  have hf : ⌊t/h⌋₊ = n :=
    (Nat.floor_eq_iff (div_nonneg h₀ hh.le)).mpr
      ⟨(le_div_iff₀ hh).mpr ht.1.le,(div_lt_iff₀ hh).mpr (ht.2.trans_le hb)⟩
  rw [stair,hf]

end NonLocalLib.Kernel.MintyStep
