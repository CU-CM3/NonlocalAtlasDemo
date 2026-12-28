module

public import NonLocalLib.Application.I6FifthCone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The radial probability measure in dimension d
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

namespace Hub
variable (P : Hub T)

def weight (d : ℕ) (r : ℝ) := (d:ℝ) * r^(d-1)

theorem wt_cont (d : ℕ) : Continuous (weight d) := by unfold weight; fun_prop

theorem wt_nn (d : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ weight d r :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _)

def law (d : ℕ) := (volume.restrict (Icc (0:ℝ) 1)).withDensity
  (fun r => ENNReal.ofReal (weight d r))

theorem radial_integral [NeZero d] {t : ℝ} (ht : 0 ≤ t) :
    (∫ r in Icc 0 t, weight d r) = t^d := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht]
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    simp only [weight,Nat.succ_sub_one,intervalIntegral.integral_const_mul,integral_pow,
      zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.cast_succ]
    field_simp

theorem law_apply [NeZero d] {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    law d (Iic t) = ENNReal.ofReal (t^d) := by
  have he : Iic t ∩ Icc (0:ℝ) 1 = Icc 0 t := by
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hu⟩⟩
  rw [law,withDensity_apply _ measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    he,← ofReal_integral_eq_lintegral_ofReal (wt_cont d).continuousOn.integrableOn_Icc,
    radial_integral ht]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact wt_nn d hx.1

theorem law_big [NeZero d] {t : ℝ} (ht : 1 ≤ t) : law d (Iic t) = 1 := by
  have he : Iic t ∩ Icc (0:ℝ) 1 = Icc 0 1 := inter_eq_right.mpr (fun _ h => h.2.trans ht)
  have hu := law_apply (d := d) zero_le_one le_rfl
  rw [law,withDensity_apply _ measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,he]
  rw [law,withDensity_apply _ measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    inter_eq_right.mpr (show Icc (0:ℝ) 1 ⊆ Iic 1 from fun _ h => h.2),one_pow,
    ENNReal.ofReal_one] at hu
  exact hu

theorem law_small [NeZero d] {t : ℝ} (ht : t ≤ 0) : law d (Iic t) = 0 := by
  apply measure_mono_null (Iic_subset_Iic.mpr ht)
  rw [law_apply le_rfl zero_le_one,zero_pow (NeZero.ne d),ENNReal.ofReal_zero]

instance law_finite [NeZero d] : IsFiniteMeasure (law d) := by
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (wt_cont d).continuousOn.integrableOn_Icc]
  · exact ENNReal.ofReal_lt_top
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact wt_nn d hx.1

#print axioms law_apply

end Hub

end NonLocalLib.Application.I6.Graded.Fifth
