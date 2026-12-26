module

public import NonLocalLib.Application.F5StationaryViscosity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# F5, a smooth unit step of slope at most one
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

def stripKernel (h : ℝ) (t : ℝ) :=
  Real.smoothTransition (t/h) * Real.smoothTransition ((1+2*h-t)/h)

theorem kernel_cont (h : ℝ) : Continuous (stripKernel h) := by
  exact (Real.smoothTransition.continuous.comp (continuous_id.div_const _)).mul
    (Real.smoothTransition.continuous.comp ((continuous_const.sub continuous_id).div_const _))

theorem kernel_nn (h t : ℝ) : 0 ≤ stripKernel h t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem kernel_le (h t : ℝ) : stripKernel h t ≤ 1 :=
  (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

theorem kernel_zero (ha : 0 < a) (ht : t ≤ 0) : stripKernel a t = 0 := by
  rw [stripKernel,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht ha.le),
    zero_mul]

theorem kernel_end (ha : 0 < a) (ht : 1+2*a ≤ t) : stripKernel a t = 0 := by
  rw [stripKernel,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) ha.le),mul_zero]

def stripMass (a : ℝ) := ∫ u in (0:ℝ)..1+2*a, stripKernel a u

theorem strip_mass (ha : 0 < a) : 1 ≤ stripMass a := by
  have hh := intervalIntegral.integral_mono_interval (μ := volume) ha.le (show a ≤ a+1 by linarith)
    (show a+1 ≤ 1+2*a by linarith) (Eventually.of_forall (kernel_nn a))
    ((kernel_cont a).intervalIntegrable _ _)
  have he : EqOn (stripKernel a) (fun _ => (1:ℝ)) (uIcc a (a+1)) := by
    rw [uIcc_of_le (by linarith : a ≤ a+1)]
    intro z hz
    rw [stripKernel,Real.smoothTransition.one_of_one_le ((one_le_div ha).mpr hz.1),
      Real.smoothTransition.one_of_one_le ((one_le_div ha).mpr (by linarith [hz.2])),one_mul]
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const,smul_eq_mul] at hh
  unfold stripMass
  linarith

def slowStep (a t : ℝ) := (∫ u in (0:ℝ)..t, stripKernel a u)/stripMass a

theorem primitive_at {F : ℝ → ℝ} (hf : Continuous F) (s t : ℝ) :
    HasDerivAt (fun v => ∫ u in s..v, F u) (F t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem slow_deriv (a t : ℝ) :
    HasDerivAt (slowStep a) (stripKernel a t/stripMass a) t :=
  (primitive_at (kernel_cont a) 0 t).div_const _

theorem slow_smooth (a : ℝ) : ContDiff ℝ 1 (slowStep a) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (slow_deriv _ _).differentiableAt,?_⟩
  rw [show deriv (slowStep a) = fun t => stripKernel a t/stripMass a from
    funext fun t => (slow_deriv a t).deriv]
  exact (kernel_cont a).div_const _

theorem slow_start (ha : 0 < a) (ht : t ≤ 0) : slowStep a t = 0 := by
  have hh : EqOn (stripKernel a) (fun _ => (0:ℝ)) (uIcc 0 t) := by
    rw [uIcc_of_ge ht]
    exact fun _ hu => kernel_zero ha hu.2
  rw [slowStep,intervalIntegral.integral_congr hh]
  simp

theorem slow_end (ha : 0 < a) (ht : 1+2*a ≤ t) : slowStep a t = 1 := by
  have hh : EqOn (stripKernel a) (fun _ => (0:ℝ)) (uIcc (1+2*a) t) := by
    rw [uIcc_of_le ht]
    exact fun _ hu => kernel_end ha hu.1
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((kernel_cont a).intervalIntegrable 0 (1+2*a)) ((kernel_cont a).intervalIntegrable _ t)
  rw [intervalIntegral.integral_congr hh] at h
  simp only [intervalIntegral.integral_zero,add_zero] at h
  rw [slowStep,← h]
  exact div_self (zero_lt_one.trans_le (strip_mass ha)).ne'

theorem slow_bounds (ha : 0 < a) (t : ℝ) : slowStep a t ∈ Icc (0:ℝ) 1 := by
  have hm : Monotone (slowStep a) := monotone_of_hasDerivAt_nonneg (slow_deriv a)
    (fun u => div_nonneg (kernel_nn a u) (zero_le_one.trans (strip_mass ha)))
  exact ⟨(slow_start ha (min_le_right t 0)).symm.trans_le (hm (min_le_left _ _)),
    (hm (le_max_left t (1+2*a))).trans_eq (slow_end ha (le_max_right _ _))⟩

#print axioms slow_bounds

end NonLocalLib.Application.F5.ClassicalArea
