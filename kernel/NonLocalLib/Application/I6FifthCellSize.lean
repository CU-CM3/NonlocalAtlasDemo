module

public import NonLocalLib.Application.I6FifthTrialExact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diameter and volume scales of physical simplex cells
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
open scoped Classical
variable {d : ℕ} {h C : ℝ} {K : Reference.Chart d h} {σ : Type*} {v : σ → Plane d}
namespace LinearCell
variable (L : LinearCell K C v)


include L in
theorem speed {x z : Plane d} (hx : x ∈ K.R.cell) (hz : z ∈ K.R.cell) :
    dist x z ≤ 2*h := by
  let t := (1/2:ℝ)
  have ht : t ∈ Ioo (0:ℝ) 1 := by norm_num [t]
  obtain ⟨w,hd,hw⟩ := K.speed x hx z hz t ht
  have he : (fun r => K.loc (chord x z r)) =ᶠ[𝓝 t] chord x z := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact L.loc (K.R.chord_mem hx hz ⟨hr.1.le,hr.2.le⟩)
  have hq : HasDerivAt (chord x z) ((-(1/2:ℝ)) • (x-z)) t := by
    exact (((hasDerivAt_id' t).div_const 2).const_sub 1).smul_const (x-z) |>.const_add z
  rw [(hd.congr_of_eventuallyEq he.symm).unique hq,norm_smul,
    Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hw
  rw [dist_eq_norm]
  linarith

def volumeScale (d : ℕ) (h : ℝ) := volume.real (closedBall (0:Plane d) (2*h))

include L in
theorem upper : volume.real K.R.cell ≤ volumeScale d h := by
  obtain ⟨z,hz⟩ := L.radius
  have h₀ := hz (mem_closedBall_self L.rad_pos.le)
  unfold volumeScale
  rw [← Measure.addHaar_real_closedBall_center volume z]
  apply measureReal_mono _ measure_closedBall_lt_top.ne
  exact fun _ hx => mem_closedBall.mpr (L.speed hx h₀)

include L in
theorem lower : volumeScale d h ≤ (2*C)^d * volume.real K.R.cell := by
  obtain ⟨z,hz⟩ := L.radius
  have hc := zero_lt_one.trans_le L.large
  have he : volumeScale d h = (2*C)^d * volume.real (closedBall z (h/C)) := by
    rw [volumeScale,Measure.addHaar_real_closedBall' volume _ (by linarith only [L.positive]),
      Measure.addHaar_real_closedBall' volume z L.rad_pos.le]
    simp only [Plane,finrank_euclideanSpace, Fintype.card_fin,← mul_assoc,← mul_pow]
    rw [mul_assoc,mul_div_cancel₀ _ hc.ne']
  rw [he]
  exact mul_le_mul_of_nonneg_left (measureReal_mono hz K.R.compact.measure_ne_top)
    (by positivity)

#print axioms upper
#print axioms lower

end LinearCell

end NonLocalLib.Application.I6.Graded.Fifth
