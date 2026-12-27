module

public import NonLocalLib.Application.N16JacobiBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Incomplete beta functions up to both endpoints
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel

variable {s t a b c d w p q x y z r R δ ε : ℝ} {i j k m n : ℕ}

def cumulative (p q x : ℝ) := ∫ z in (0:ℝ)..x, density p q z

theorem cumulative_cont (hp : 0 < p) (hq : 0 < q) :
    ContinuousOn (cumulative p q) (Icc 0 1) := by
  have h := intervalIntegral.continuousOn_primitive_interval' (beta_int hp hq)
    (left_mem_uIcc (a:=(0:ℝ)) (b:=1))
  rwa [uIcc_of_le zero_le_one] at h

theorem density_cont (p q : ℝ) : ContinuousOn (density p q) (Ioo 0 1) := by
  exact (continuousOn_id.rpow_const (fun z (h : z ∈ Ioo (0:ℝ) 1) => Or.inl h.1.ne')).mul
    ((continuousOn_const.sub continuousOn_id).rpow_const (fun z (h : z ∈ Ioo (0:ℝ) 1) => Or.inl (sub_pos.mpr h.2).ne'))

theorem cumulative_deriv (hp : 0 < p) (hq : 0 < q) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (cumulative p q) (density p q x) x := by
  have hi := (beta_int hp hq).mono_set (c:=(0:ℝ)) (d:=x) (by
    rw [uIcc_of_le hx.1.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hx.2.le)
  have hc := density_cont p q
  exact intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioo _ hx)
    (hc.continuousAt (isOpen_Ioo.mem_nhds hx))

def frac (r : ℝ) := 1-r⁻¹

theorem frac_mem (hr : 1 ≤ r) : frac r ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hr),sub_le_self _ (by positivity)⟩

theorem frac_open (hr : 1 < r) : frac r ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hr),sub_lt_self _ (by positivity)⟩

theorem frac_deriv (hr : 0 < r) : HasDerivAt frac (1/r^2) r := by
  have h := ((hasDerivAt_id' r).inv hr.ne').const_sub 1
  simpa only [neg_div,neg_neg] using! h

theorem frac_limit : Tendsto frac atTop (𝓝[Icc 0 1] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,(eventually_ge_atTop 1).mono fun _ hr => frac_mem hr⟩
  simpa only [sub_zero] using! (tendsto_const_nhds (x:=(1:ℝ))).sub tendsto_inv_atTop_zero

end NonLocalLib.Application.N16.Jacobi
