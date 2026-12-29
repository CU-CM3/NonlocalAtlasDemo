module
public import NonLocalLib.Kernel.SliceRetained
public import NonLocalLib.Kernel.SliceEndValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exact line representation of bonds retained at both ends
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open scoped RealInnerProductSpace
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
variable {w : Body d → V} {z : ℕ → Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)

variable {e : Body d → Body d} {r : Body d → ℝ}

theorem Projection.split_retained (H : Potential f a b) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (h : ∀ i, ‖e i‖ = 1) (hr : ∀ i, 0 < r i)
    (hw : Measurable w) (p : Body d × Body d) :
    ENNReal.ofReal (action (windowSet U e p) f (r p.1)
      (copyBack (windowSet U e p) (r p.1) (P.sectionAt e w p))) =
      sectionSum U e (P.retained U e r f w) p := by
  have := window_finite hb h p
  have hD := (window_open hU e p).measurableSet
  rw [action_ofReal H (hr _) (copyBack_meas hD _ (P.section_meas e hw p)),sectionSum]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hD] with t ht
  have hd : (p.1,point e p t) ∈ destination e r ⁻¹' U ↔ t+r p.1 ∈ windowSet U e p := by
    simp only [destination,mem_preimage,windowSet,point,add_smul,add_assoc]
  rw [rate,copyBack_mem ht,retained]
  by_cases hs : t+r p.1 ∈ windowSet U e p
  · rw [copyBack_mem hs,indicator_of_mem (hd.mpr hs)]
    simp only [sectionAt,bond,point,add_smul,add_assoc]
  rw [copyBack_exit hs,indicator_of_notMem (mt hd.mp hs)]
  simp [H.origin]

theorem Projection.paired_upper (H : Potential f a b) (ht : ∀ t ≥ 0, f t ≤ a*t)
    (hq : ‖q‖ = 1) (hU : IsOpen U) (hb : Bornology.IsBounded U) (hc : Convex ℝ U)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hw : Measurable w) (hu : MemLp w 2 (volume.restrict U)) (he : 0 < ε) :
    P.paired U C J f ε w ≤ P.insideCost (bondMeasure d C J) (direction q) U a b w := by
  have := weight_finite d hC hK hJ
  have h := dir_unit hq
  have hi := P.limit_mem (μ := bondMeasure d C J) (direction_meas q) h hU hw hu
  have hm : Measurable (P.retained U (direction q) (fun i => ε*radius i) f w) :=
    P.meas_retained H hU.measurableSet (direction_meas q)
    ((measurable_const (a := ε)).mul radius_meas) hw
  rw [← P.paired_eq H he hU.measurableSet C hj q hw,← section_change (direction_meas q) h hU hm,
    insideCost]
  apply lintegral_mono_ae
  obtain ⟨L,hL⟩ := hb.exists_norm_le
  filter_upwards [hi] with p hp
  have := window_finite hb h p
  rw [← P.split_retained (r := fun i => ε*radius i) H hU hb h (fun i => mul_pos he (radius_pos i)) hw]
  exact retained_interval H ht (window_open hU _ _) (window_connected hc _ _)
    (window_limits hL h p) (P.section_meas _ hw _) (hp.integrable (by norm_num))
    (mul_pos he (radius_pos _))

#print axioms Projection.split_retained
#print axioms Projection.paired_upper

end NonLocalLib.Kernel.SliceLimit
