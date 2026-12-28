module

public import NonLocalLib.Application.P18SectionsAverage
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disk averages and local approximation in the plane
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.Sections
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
variable {D : Set Plane} {T t r : ℝ} {x : Plane}

variable {u : ℝ → State} {f : State} {d v z w : Plane} {a b : ℝ}

theorem area (z : Plane) (hr : 0 < r) :
    volume.real (ball z r) = π*r^2 := by
  rw [Measure.real_def,EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le,ENNReal.toReal_ofReal pi_pos.le,mul_comm]

def residual (f : State) (l : Plane → ℝ) (A : Set Plane) (r : ℝ) :=
  (∫ y in A, |f y - l y|) / (π*r^2)

def mean (l : Plane → ℝ) (z : Plane) (r : ℝ) :=
  (∫ y in ball z r, l y) / (π*r^2)

theorem mean_const (a : ℝ) (z : Plane) (hr : 0 < r) :
    mean (fun _ => a) z r = a := by
  rw [mean,setIntegral_const,area z hr,smul_eq_mul]
  field_simp

theorem deviation {A : Set Plane} (f : State) {l : Plane → ℝ} (hl : Continuous l)
    (hr : 0 < r) (hz : ball z r ⊆ A) (ha : A ⊆ ball x (3*r)) :
    |sample f z r - mean l z r| ≤ 9 * residual f l A (3*r) := by
  have hj := (hl.continuousOn.integrableOn_compact
    (μ := volume) (isCompact_closedBall x (3*r))).mono_set ball_subset_closedBall
  have hi : IntegrableOn (fun y => |f y - l y|) A volume :=
    ((on_disk f x (3*r)).sub hj).abs.mono_measure (Measure.restrict_mono ha le_rfl)
  have he : |∫ y in ball z r, f y - l y| ≤ ∫ y in A, |f y - l y| := by
    apply abs_integral_le_integral_abs.trans
    exact setIntegral_mono_set hi (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun y => @hz y)
  rw [sample,area 0 hr,mean,← sub_div,← integral_sub (on_disk f z r)
    (hj.mono_set (hz.trans ha)),abs_div,abs_of_pos (by positivity : 0 < π*r^2)]
  apply (div_le_div_of_nonneg_right he (by positivity : 0 ≤ π*r^2)).trans_eq
  rw [residual]
  field_simp
  ring

def affine (a : ℝ) (x v y : Plane) := a + ⟪y-x,v⟫

theorem affine_continuous (a : ℝ) (x v : Plane) : Continuous (affine a x v) :=
  continuous_const.add ((continuous_id.sub continuous_const).inner continuous_const)

theorem mean_affine (a : ℝ) (x v z : Plane) (hr : 0 < r) :
    mean (affine a x v) z r = affine a x v z := by
  let F := affine a x v
  have hs : (fun y => z+z-y) ⁻¹' ball z r = ball z r := by
    ext y
    simp only [mem_preimage,mem_ball,dist_eq_norm]
    rw [show z+z-y-z = -(y-z) by abel,norm_neg]
  have hi := ((affine_continuous a x v).continuousOn.integrableOn_compact
    (μ := volume) (isCompact_closedBall z r)).mono_set ball_subset_closedBall
  have hm := Measure.measurePreserving_sub_left volume (z+z)
  have he : MeasurableEmbedding (fun y => z+z-y) :=
    (MeasurableEquiv.subLeft (z+z)).measurableEmbedding
  have hq := hm.setIntegral_preimage_emb he F (ball z r)
  have hk := (hm.integrableOn_comp_preimage he).mpr hi
  rw [hs] at hq hk
  have hdouble : (∫ y in ball z r, F y) + (∫ y in ball z r, F y) =
      (π*r^2) * (F z+F z) := by
    conv_lhs => rhs; rw [← hq]
    change IntegrableOn (fun y => F (z+z-y)) (ball z r) volume at hk
    change IntegrableOn F (ball z r) volume at hi
    rw [← integral_add hi hk]
    have hpair (y : Plane) : F y + F (z+z-y) =
        F z + F z := by
      simp only [F,affine,inner_sub_left,inner_add_left]
      ring
    simp_rw [hpair]
    rw [setIntegral_const,area z hr,smul_eq_mul]
  change (∫ y in ball z r, F y) / (π*r^2) = F z
  rw [div_eq_iff (by positivity : π*r^2 ≠ 0)]
  linarith only [hdouble]

end NonLocalLib.Application.P18.Sections
