module
public import NonLocalLib.Kernel.PairRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limits of the retained energy on individual lines
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)

theorem Projection.pairRows_limit (H : Potential f a b) (ht : ∀ t ≥ 0, f t ≤ a*t)
    (hq : ‖q‖ = 1) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hw : Measurable w) (hu : MemLp w 2 (volume.restrict U))
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0)) (hs : shortChords U) :
    ∀ᵐ p ∂lineMeasure (bondMeasure d C J) (direction q),
      limsup (fun n => P.pairRows U q f w (δ n) p) atTop ≤
        griffith (windowSet U (direction q) p) a b (P.sectionAt (direction q) w p) := by
  have := weight_finite d hC hK hJ
  have h := dir_unit hq
  obtain ⟨L,hL⟩ := hb.exists_norm_le
  filter_upwards [hs.lines C J hq,
    P.limit_mem (μ := bondMeasure d C J) (direction_meas q) h hU hw hu] with p hseg hp
  have := window_finite hb h p
  have hsc : Tendsto (fun n => δ n * radius p.1) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_mul] using hdl.mul_const (radius p.1),
      .of_forall fun n => mul_pos (hd n) (radius_pos _)⟩
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hsc.eventually (short_upper H ht (window_open hU _ _) hseg
    (window_limits hL h p) (P.section_meas _ hw _) (hp.integrable (by norm_num)))] with n hn
  unfold pairRows
  rw [← P.split_retained (r := fun i => δ n*radius i) H hU hb h (fun i => mul_pos (hd n) (radius_pos i)) hw]
  exact hn

theorem Projection.pairRows_upper (H : Potential f a b) (ht : ∀ t ≥ 0, f t ≤ a*t)
    (hq : ‖q‖ = 1) (hU : IsOpen U) (hb : Bornology.IsBounded U) (hc : Convex ℝ U)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hw : Measurable w) (hu : MemLp w 2 (volume.restrict U)) (he : 0 < ε) :
    ∀ᵐ p ∂lineMeasure (bondMeasure d C J) (direction q),
      P.pairRows U q f w ε p ≤
        griffith (windowSet U (direction q) p) a b (P.sectionAt (direction q) w p) := by
  have := weight_finite d hC hK hJ
  have h := dir_unit hq
  obtain ⟨L,hL⟩ := hb.exists_norm_le
  filter_upwards [P.limit_mem (μ := bondMeasure d C J) (direction_meas q) h hU hw hu] with p hp
  have := window_finite hb h p
  unfold pairRows
  rw [← P.split_retained (r := fun i => ε*radius i) H hU hb h (fun i => mul_pos he (radius_pos i)) hw]
  exact retained_interval H ht (window_open hU _ _) (window_connected hc _ _)
    (window_limits hL h p) (P.section_meas _ hw _) (hp.integrable (by norm_num))
    (mul_pos he (radius_pos _))

#print axioms Projection.pairRows_limit
#print axioms Projection.pairRows_upper

end NonLocalLib.Kernel.SliceLimit
