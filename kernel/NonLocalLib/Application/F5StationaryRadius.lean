module

public import NonLocalLib.Application.F5StationaryRamp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, a radius with linear control of all subsequent thin shells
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

def diskMass (E : Set X) (x : X) (r : ℝ) := volume.real (E ∩ closedBall x r)

theorem disk_finite (E : Set X) (x : X) (r : ℝ) : vol (E ∩ closedBall x r) ≠ ⊤ :=
  measure_ne_top_of_subset inter_subset_right (isCompact_closedBall _ _).measure_lt_top.ne

theorem disk_mono (E : Set X) (x : X) (h : r ≤ R) : diskMass E x r ≤ diskMass E x R :=
  measureReal_mono (inter_subset_inter_right E (closedBall_subset_closedBall h)) (disk_finite _ _ _)

theorem disk_nonneg (E : Set X) (x : X) (r : ℝ) : 0 ≤ diskMass E x r := measureReal_nonneg

def unitVolume (n : ℕ) := (volume : Measure (Space n)).real (ball 0 1)

theorem unitVolume_pos (n : ℕ) : 0 < unitVolume n :=
  ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_ne_top

theorem disk_volume (x : X) (hr : 0 ≤ r) :
    volume.real (closedBall x r) = r^n * unitVolume n := by
  rw [measureReal_def, Measure.addHaar_closedBall _ _ hr,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  simp only [Space,finrank_euclideanSpace_fin,unitVolume,measureReal_def]

theorem disk_difference (he : MeasurableSet E) (x : X) (hr : r ≤ R) :
    volume.real (E ∩ (closedBall x R \ closedBall x r)) = diskMass E x R - diskMass E x r := by
  have heq : E ∩ (closedBall x R \ closedBall x r) =
      (E ∩ closedBall x R) \ (E ∩ closedBall x r) := by ext; simp; tauto
  rw [heq,measureReal_sdiff (inter_subset_inter_right _ (closedBall_subset_closedBall hr))
    (he.inter measurableSet_closedBall) (disk_finite _ _ _)]
  rfl

theorem disk_diff_bound (he : MeasurableSet E) (x : X) (hr : 0 ≤ r) (hR : r ≤ R) :
    diskMass E x R - diskMass E x r ≤ R^n * unitVolume n - r^n * unitVolume n := by
  rw [← disk_difference he x hR,← disk_volume x (hr.trans hR),← disk_volume x hr,
    ← measureReal_sdiff (closedBall_subset_closedBall hR) measurableSet_closedBall
      (isCompact_closedBall _ _).measure_lt_top.ne]
  exact measureReal_mono inter_subset_right
    (measure_ne_top_of_subset sdiff_subset (isCompact_closedBall _ _).measure_lt_top.ne)

theorem disk_continuous (he : MeasurableSet E) (x : X) : ContinuousOn (diskMass E x) (Ici 0) := by
  intro r hr
  have hh : Continuous (fun t : ℝ => t^n * unitVolume n) := by fun_prop
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hh.continuousAt (x := r)) _ hε
  refine ⟨δ,hδ,fun t ht htr => ?_⟩
  have hc := hd htr
  rw [Real.dist_eq,abs_lt] at hc ⊢
  rcases le_total t r with h|h
  · constructor <;> linarith [disk_diff_bound he x ht h,disk_mono E x h]
  constructor <;> linarith [disk_diff_bound he x hr h,disk_mono E x h]

theorem choose_radius (he : MeasurableSet E) (x : X)
    (hr : 0 < r) (hd : 0 < d) (hM : diskMass E x (r+d) < M*d) :
    ∃ t ∈ Ico r (r+d), ∀ h : ℝ, 0 < h → t+h ≤ r+d →
      volume.real (E ∩ (closedBall x (t+h) \ closedBall x t)) ≤ M*h := by
  have hc := (disk_continuous he x).mono
    (show Icc r (r+d) ⊆ Ici 0 from fun _ hz => hr.le.trans hz.1)
  have hh : ContinuousOn (fun t => diskMass E x t - M*t) (Icc r (r+d)) :=
    hc.sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (le_add_of_nonneg_right hd.le)) hh
  have ht' : t < r+d := by
    by_contra! h
    have heq := h.antisymm ht.2
    subst t
    have hh' := hmax (show r ∈ Icc r (r+d) from ⟨le_rfl,by linarith⟩)
    change diskMass E x r - M*r ≤ diskMass E x (r+d) - M*(r+d) at hh'
    linarith [disk_nonneg E x r]
  refine ⟨t,⟨ht.1,ht'⟩,?_⟩
  intro h hp hb
  rw [disk_difference he x (by linarith)]
  have hh' := hmax (show t+h ∈ Icc r (r+d) from ⟨by linarith [ht.1],hb⟩)
  change diskMass E x (t+h) - M*(t+h) ≤ diskMass E x t - M*t at hh'
  linarith

#print axioms choose_radius

end NonLocalLib.Application.F5.ClassicalArea
