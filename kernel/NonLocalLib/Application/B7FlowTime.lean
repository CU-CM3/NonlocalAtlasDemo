module

public import NonLocalLib.Application.B7Parabolic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Square-integrable paths and their primitives
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ}


abbrev clock (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)

abbrev Paths (T : ℝ) (V : Type*) [NormedAddCommGroup V] := Lp V 2 (clock T)

omit [InnerProductSpace ℝ V] in
theorem path_int (u : Paths T V) : Integrable u (clock T) :=
  (Lp.memLp u).integrable (by norm_num)

def total (u : Paths T V) := ∫ t, u t ∂clock T

def past (u : Paths T V) (t : ℝ) := ∫ r in Iic t, u r ∂clock T
def future (u : Paths T V) (t : ℝ) := ∫ r in Ioi t, u r ∂clock T

theorem split_time (u : Paths T V) (t : ℝ) : past u t + future u t = total u := by
  simpa [past,future,total] using
    integral_add_compl measurableSet_Iic (path_int u) (s := Iic t)

theorem past_mem (u : Paths T V) : MemLp (past u) 2 (clock T) := by
  have hf : StronglyMeasurable (fun p : ℝ × ℝ => if p.2 ≤ p.1 then u p.2 else 0) :=
    ((Lp.stronglyMeasurable u).comp_measurable measurable_snd).ite
      (measurableSet_le measurable_snd measurable_fst) stronglyMeasurable_const
  have he (t : ℝ) : past u t = ∫ r, (if r ≤ t then u r else 0) ∂clock T :=
    (integral_indicator (μ := clock T) (f := ⇑u) (s := Iic t) measurableSet_Iic).symm
  refine MemLp.of_bound ?_ (∫ r, ‖u r‖ ∂clock T) ?_
  · simp_rw [funext he]
    exact (hf.integral_prod_right' (ν := clock T)).aestronglyMeasurable
  filter_upwards with t
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral (s := Iic t) (path_int u).norm (Eventually.of_forall fun r => norm_nonneg _))

theorem future_mem (u : Paths T V) : MemLp (future u) 2 (clock T) := by
  have he : future u = fun t => total u - past u t :=
    funext fun t => by rw [← split_time u t]; abel
  rw [he]
  exact (memLp_const _).sub (past_mem u)

def left (u : Paths T V) : Paths T V := (past_mem u).toLp _
def right (u : Paths T V) : Paths T V := (future_mem u).toLp _

theorem left_ae (u : Paths T V) : ⇑(left u) =ᵐ[clock T] past u := (past_mem u).coeFn_toLp
theorem right_ae (u : Paths T V) : ⇑(right u) =ᵐ[clock T] future u := (future_mem u).coeFn_toLp

end NonLocalLib.Application.B7.Flow
