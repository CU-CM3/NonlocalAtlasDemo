module

public import NonLocalLib.Application.H7ContinueMeshAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Volume comparison for a convex neighborhood
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {κ h C t r : ℝ}

variable {R : Polytope d} {y z : Plane d}

def Polytope.spanBound (R : Polytope d) := Metric.diam R.body + 1

theorem Polytope.span_pos (R : Polytope d) : 0 < R.spanBound :=
  add_pos_of_nonneg_of_pos Metric.diam_nonneg zero_lt_one

theorem Polytope.dist (R : Polytope d) (hy : y ∈ R.body) (hz : z ∈ R.body) :
    ‖y-z‖ ≤ R.spanBound := by
  rw [← dist_eq_norm]
  exact (Metric.dist_le_diam_of_mem R.compact.isBounded hy hz).trans
    (le_add_of_nonneg_right zero_le_one)

theorem Polytope.volume_pos (R : Polytope d) : 0 < volume.real R.body :=
  ENNReal.toReal_pos ((isOpen_interior.measure_pos volume R.interior_nonempty).trans_le
    (measure_mono interior_subset)).ne' R.compact.measure_ne_top

def Polytope.patch (R : Polytope d) (y : Plane d) (t : ℝ) :=
  R.body ∩ Metric.closedBall y (R.spanBound * t^2)

theorem Polytope.patch_compact (R : Polytope d) (y : Plane d) (t : ℝ) :
    IsCompact (R.patch y t) := R.compact.inter_right Metric.isClosed_closedBall

theorem Polytope.patch_convex (R : Polytope d) (y : Plane d) (t : ℝ) :
    Convex ℝ (R.patch y t) := R.convex.inter (convex_closedBall _ _)

theorem Polytope.patch_mem (hy : y ∈ R.body) (t : ℝ) : y ∈ R.patch y t :=
  ⟨hy,Metric.mem_closedBall_self (mul_nonneg R.span_pos.le (sq_nonneg _))⟩

theorem Polytope.patch_radial (hy : y ∈ R.body) (hz : z ∈ R.body) (ht : t ∈ Ioc (0:ℝ) 1) :
    radialPoint y z t ∈ R.patch y t := by
  refine ⟨radial_mem R.convex hy hz ⟨ht.1.le,ht.2⟩,Metric.mem_closedBall.mpr ?_⟩
  rw [dist_eq_norm,radialPoint,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right (R.dist hz hy) (sq_nonneg _)

theorem Polytope.patch_volume (hd : d ≤ 3) (hy : y ∈ R.body) (ht : t ∈ Ioc (0:ℝ) 1) :
    t^6 * volume.real R.body ≤ volume.real (R.patch y t) := by
  let K := R.patch y t
  let g := K.indicator (fun _ => (1:ℝ))
  have hc : IsCompact K := R.patch_compact _ _
  have hi : Integrable g := (continuous_const.continuousOn.integrableOn_compact hc).integrable_indicator
    hc.measurableSet
  have hj : Integrable (fun z => g (radialPoint y z t)) := by
    have h₁ := (integrable_comp_smul_iff volume _ (pow_ne_zero 2 ht.1.ne')).mpr
      (hi.comp_add_left y)
    simpa only [radialPoint,sub_eq_add_neg] using h₁.comp_add_right (-y)
  have he : (∫ z in R.body, g (radialPoint y z t)) = ∫ _ in R.body, (1:ℝ) :=
    setIntegral_congr_fun R.compact.measurableSet (fun _ hz =>
      indicator_of_mem (Polytope.patch_radial hy hz ht) _)
  have hpos (x) : 0 ≤ g x := indicator_nonneg (fun _ _ => zero_le_one) _
  have hh := setIntegral_le_integral (s := R.body) hj (Eventually.of_forall fun _ => hpos _)
  have hg : (∫ x, g x) = ∫ _ in K, (1:ℝ) := integral_indicator hc.measurableSet
  rw [he,scaled_integral _ ht.1,hg,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one] at hh
  have hp := ht.1
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm] at hh
  refine le_trans ?_ hh
  apply mul_le_mul_of_nonneg_right _ R.volume_pos.le
  rw [← pow_mul]
  exact pow_le_pow_of_le_one hp.le ht.2 (by omega)

#print axioms Polytope.patch_volume

end NonLocalLib.Application.H7Continue
