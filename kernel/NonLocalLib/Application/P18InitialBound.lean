module
public import NonLocalLib.Application.P18BoundarySum
public import NonLocalLib.Application.P18LimitTimes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Derive the full initial horizon bound including exterior bonds from finite LEFM data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {D J U : Set (Body 2)} {u w : Body 2 → ℝ} {q e x : Body 2}
variable {M K a β : ℝ} {W f : ℝ → ℝ}

open NonLocalLib.Application.P18Translations
open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.FractureScale

theorem cost_finite_iff (s : Variation U J u)
    (ha : 0 < a) (hβ : 0 < β) (hrm : 0 < radialMass 2 W) :
    fractureCost s a β W < ∞ ↔
      gradientMass U s.grad < ∞ ∧ surface 1 (Body 2) J < ∞ := by
  have h1 : ENNReal.ofReal (Real.pi * a * radialMass 2 W) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have h2 : ENNReal.ofReal (2 * Real.pi * β * radialMass 2 W) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [fractureCost,ENNReal.add_lt_top]
  constructor
  · rintro ⟨hg,hj⟩
    exact ⟨lt_top_iff_ne_top.mpr fun h => hg.ne (by rw [h,ENNReal.mul_top h1]),
      lt_top_iff_ne_top.mpr fun h => hj.ne (by rw [h,ENNReal.mul_top h2])⟩
  exact fun h => ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.1,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2⟩

-- claim: P18-t3-1@2
/-- This estimate starts with planar SBV initial data. It does not use
a joint measurability assumption on the collection of admissible lines.
For each direction separately we estimate the measurable bond integral. -/
theorem planar_initial_bound {x : SliceField U ℝ} (s : Variation U J (zeroOutside x))
    (hq : ‖q‖ = 1) (hK : 0 ≤ K) (hj : Measurable W)
    (hW : ∀ t ∈ Ico (0:ℝ) 1, W t ∈ Icc 0 K) (hrm : 0 < radialMass 2 W)
    (hc : ConcaveOn ℝ (Ici 0) f) (hf : ContinuousOn f (Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 β))
    (hv : Convex ℝ U) (hb : Bornology.IsBounded U) (hs : fractureCost s a β W < ∞) :
    ∃ B : ℝ, ∀ ε > (0:ℝ), stored U W f ε x ≤ B := by
  have H := extended hc hf ha hr ht
  obtain ⟨hg,hj'⟩ := (cost_finite_iff s ha H.cap hrm).mp hs
  obtain ⟨L,hL⟩ := hb.exists_norm_le
  have := weight_finite 2 zero_le_one hK (fun t h => (hW t h).2)
  let C := planeBound s a β L * bondMeasure 2 1 W univ
  have hC : C < ∞ := ENNReal.mul_lt_top (plane_bound_finite s hg hj') (measure_lt_top _ _)
  refine ⟨C.toReal,fun ε he => ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,actual_energy hb hc hf ha hr ht hW he,
    ENNReal.ofReal_toReal hC.ne,← (transverse 2).potential_extend he,
    ← (transverse 2).energy_eq H he 1 hj q (zero_meas s.domain x)]
  unfold C
  rw [← lintegral_const]
  exact lintegral_mono (boundary_sum s hg hj' H (tangential_limit hc hf ha hr ht) ha.le H.cap.le
    hv hL (direction_meas q) (dir_unit hq) (measurable_const.mul radius_meas)
    (fun i => mul_pos he (radius_pos i)) (zero_meas s.domain x))

#print axioms cost_finite_iff
#print axioms planar_initial_bound

end NonLocalLib.Application.P18.ScalarSections
