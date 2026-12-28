module

public import NonLocalLib.Kernel.SliceFidelity
public import NonLocalLib.Kernel.SliceBonds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Selecting an interior bond chain with small reconstruction error -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}

variable (P : Grid A B) {g : ℝ → ℝ} {L c : ℝ}

theorem int_bounded (hD : MeasurableSet D) (hv : Measurable v) (M A R : ℝ) :
    IntegrableOn (bounded D M v) (Ioc A R) := by
  apply (integrable_const (μ := volume.restrict (Ioc A R)) |M|).mono' (bounded_meas hD hv M).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ D
  · rw [bounded,indicator_of_mem hx,clip]
    exact abs_le.mpr ⟨le_max_of_le_left (neg_le_neg (le_abs_self _)),
      max_le (neg_le_abs _) ((min_le_left _ _).trans (le_abs_self _))⟩
  rw [bounded,indicator_of_notMem hx,abs_zero]
  exact abs_nonneg _

theorem select_chain (H : Potential f a b) (hD : MeasurableSet D) (hd : D ⊆ Ioo A B)
    (hv : Measurable v) (hg : Continuous g) (hc : 0 < c)
    (hk : action D f P.h v + c * diff A (B+1) (bounded D M v) g < L) :
    ∃ r ∈ Icc 0 P.h, P.sumCost f (fun i => bond D P.h (bounded D M v) (P.t i+r)) +
      c * (P.h * ∑ i ∈ Finset.range P.N, |bounded D M v (P.t i+r) - g (P.t i+r)|) < L := by
  let W := D.indicator (rate f P.h v)
  let V := fun x => |bounded D M v x - g x|
  have h1 : Integrable W := H.integrable P.pos hD hd hv
  have hz : 0 ≤ᵐ[volume] W := Eventually.of_forall (indicator_nonneg fun x _ => H.rate_pos P.pos v x)
  have h2 : IntegrableOn V (Ioc A P.stop) :=
    int_abs (int_bounded hD hv _ _ _) (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have h3 : (∫ x in Ioc A P.stop, W x) ≤ action D f P.h v := by
    rw [action,← integral_indicator hD]
    exact setIntegral_le_integral h1 hz
  have h4 : (∫ x in Ioc A P.stop, V x) ≤ diff A (B+1) (bounded D M v) g :=
    diff_mono (int_bounded hD hv _ _ _) (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self) P.end_le
  have hle := P.lt.le.trans P.right
  have hint : IntervalIntegrable (fun x => W x + c * V x) volume A P.stop :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
      (h1.integrableOn.add (h2.const_mul c))
  obtain ⟨r,hr,ht⟩ := P.select hint (K := L) (by
    rw [intervalIntegral.integral_of_le hle,integral_add h1.integrableOn (h2.const_mul c),
      integral_const_mul]
    exact (add_le_add h3 (mul_le_mul_of_nonneg_left h4 hc.le)).trans_lt hk)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,mul_add,mul_left_comm P.h c] at ht
  exact ⟨r,hr,lt_of_le_of_lt (add_le_add (P.bonds H D v M r) le_rfl) ht⟩

#print axioms int_bounded
#print axioms select_chain
end NonLocalLib.Kernel.SliceLimit
