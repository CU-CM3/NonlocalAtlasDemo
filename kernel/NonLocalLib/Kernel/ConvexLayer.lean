module
public import NonLocalLib.Kernel.ScaledCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A volume bound for the part of a convex body that can see the exterior
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {U : Set E} {x : E} {r s ε : ℝ}

theorem convex_layer_bound (ho : IsOpen U) (hc : Convex ℝ U)
    (hb : Bornology.IsBounded U) (hr : 0 < r) (hx : closedBall x r ⊆ U) :
    ThinLayer U (((Module.finrank ℝ E:ℝ) + 1) * volume.real U / r) := by
  let n := Module.finrank ℝ E
  have hv : 0 ≤ volume.real U := ENNReal.toReal_nonneg
  refine ⟨by positivity,?_⟩
  intro ε hε
  have he : 0 < ε/r := div_pos hε hr
  by_cases h : ε < r
  · have hs := (div_lt_one hr).mpr h
    obtain ⟨O,hO,hsub,hm⟩ := scaled_core ho hc hx he hs
    rw [div_mul_cancel₀ ε hr.ne'] at hsub
    have hi : O ⊆ U := fun y hy => hsub y hy (mem_closedBall_self hε.le)
    have hfin : volume U ≠ ∞ := hb.measure_lt_top.ne
    have hp : 0 ≤ (1-ε/r)^n := pow_nonneg (sub_nonneg.mpr hs.le) _
    have hprod : volume.real O = (1-ε/r)^n * volume.real U := by
      rw [Measure.real,hm,ENNReal.toReal_mul,ENNReal.toReal_ofReal hp]
      rfl
    refine ⟨O,hO,hsub,?_⟩
    rw [ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top hfin (measure_mono sdiff_subset))
      (by positivity)]
    rw [measure_sdiff hi hO.measurableSet.nullMeasurableSet
      (ne_top_of_le_ne_top hfin (measure_mono hi)),ENNReal.toReal_sub_of_le (measure_mono hi) hfin]
    change volume.real U - volume.real O ≤ _
    rw [hprod]
    have hbase : 1 - (1 - ε/r)^n ≤ ((n:ℝ) + 1) * (ε/r) := by
      have h' := one_add_mul_le_pow (show (-2:ℝ) ≤ -(ε/r) by linarith) n
      rw [← sub_eq_add_neg] at h'
      linarith
    calc
      _ = (1 - (1 - ε/r)^n) * volume.real U := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hbase hv).trans_eq (by dsimp [n]; ring)
  · refine ⟨∅,isOpen_empty,by simp,?_⟩
    rw [sdiff_empty,ENNReal.le_ofReal_iff_toReal_le hb.measure_lt_top.ne (by positivity)]
    have hge : 1 ≤ ((n:ℝ) + 1) * (ε/r) :=
      one_le_mul_of_one_le_of_one_le (by simp) ((one_le_div hr).mpr (le_of_not_gt h))
    exact (le_mul_of_one_le_left hv hge).trans_eq (by dsimp [n]; ring)

theorem convex_thin (ho : IsOpen U) (hc : Convex ℝ U) (hb : Bornology.IsBounded U) :
    ∃ B : ℝ, ThinLayer U B := by
  rcases U.eq_empty_or_nonempty with h|⟨x,hx⟩
  · subst U
    exact ⟨0,le_rfl,fun _ _ => ⟨∅,isOpen_empty,by simp,by simp⟩⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  exact ⟨_,convex_layer_bound ho hc hb (half_pos hr)
    ((closedBall_subset_ball (half_lt_self hr)).trans hs)⟩

#print axioms convex_layer_bound
#print axioms convex_thin

end NonLocalLib.Kernel.SliceLimit
