module

public import NonLocalLib.Application.F5SlabSweep
public import NonLocalLib.Application.F5SlabMeans
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, mean value monotonicity for nonnegative affine heights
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

theorem plane_smooth₁ (e : X) (a : ℝ) : ContDiff ℝ 1 (planeHeight e a) :=
  (plane_smooth _ _).of_le (by norm_num)

theorem Approx.mark_rate_positive [NeZero n] (m : Approx b Ω E) (he : MeasurableSet E)
    (hr : 0 < r) (ho : closedBall x r ⊆ Ω)
    (hp : ∀ y ∈ closedBall x r, y ∈ frontier E → 0 ≤ planeHeight e a y) :
    0 ≤ m.area (marked (planeHeight e a) (rate x r)) := by
  refine m.edge_stationary he (isCompact_closedBall _ _) ho (sweep_smooth x e a r)
    (sweep_support _ _ _ hr) (mark_t (plane_smooth₁ e a) _ hr) ?_ ?_
  · intro y hy v hv
    rw [sweep_formula b x e y a hv hr,speed_out hr hy]
    simp [marked]
  intro y hy hz v hv
  rw [sweep_formula b x e y a hv hr,marked]
  exact mul_le_mul_of_nonneg_left (sub_le_self _
    (mul_nonneg (mul_nonneg zero_le_two (speed_nn _ _ _)) (sq_nonneg _))) (hp _ hy hz)

theorem Approx.mean_mono [NeZero n] (m : Approx b Ω E) (he : MeasurableSet E)
    (hr : 0 < r) (hr' : r ≤ R) (ho : closedBall x R ⊆ Ω)
    (hp : ∀ y ∈ closedBall x R, y ∈ frontier E → 0 ≤ planeHeight e a y) :
    m.mean (planeHeight e a) x r ≤ m.mean (planeHeight e a) x R := by
  have hderiv {t : ℝ} := m.mean_deriv (r:=t) (plane_smooth₁ e a) x
  have hm : MonotoneOn (m.mean (planeHeight e a) x) (Icc r R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hderiv (hr.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv (hr.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have hs := interior_subset ht
    have ht' := hr.trans_le hs.1
    rw [(hderiv ht').deriv]
    have hsub := closedBall_subset_closedBall (x:=x) hs.2
    exact div_nonneg (m.mark_rate_positive he ht' (hsub.trans ho)
      (fun _ h => hp _ (hsub h))) (pow_pos ht' n).le
  exact hm ⟨le_rfl,hr'⟩ ⟨hr',le_rfl⟩ hr'

theorem Approx.ratio_mono [NeZero n] (m : Approx b Ω E) (he : MeasurableSet E)
    (hr : 0 < r) (hr' : r ≤ R) (ho : closedBall x R ⊆ Ω) :
    m.ratioArea x r ≤ m.ratioArea x R := by
  have h : planeHeight (0:X) 1 = (fun _ => (1:ℝ)) := by ext; simp [planeHeight]
  have hh := m.mean_mono (e:=0) (a:=1) he hr hr' ho (by simp [h])
  rwa [h,m.mean_const _ _ hr,m.mean_const _ _ (hr.trans_le hr'),one_mul,one_mul] at hh

#print axioms Approx.mean_mono
#print axioms Approx.ratio_mono

end NonLocalLib.Application.F5.ClassicalArea
