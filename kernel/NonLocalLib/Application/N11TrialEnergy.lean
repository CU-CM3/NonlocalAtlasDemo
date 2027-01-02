module

public import NonLocalLib.Application.N11TrialSlope
public import NonLocalLib.Application.N11TrialMass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — bounded whole-space energy for the interior test

Apply the quadratic translation estimate at the fixed cutoff scale.
Neither the small element diameter nor the number of degrees of
freedom occurs in the resulting upper constant.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical.Triangulation

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {d : ℕ} {ι : Type*} [Fintype ι] {t C hmin h R : ℝ} {φ : ι → Space d → ℝ}
  (m : Triangulation φ t C hmin h) {z : Space d}

theorem testRadius_pos (d : ℕ) (hc : 0 < C) (hr : 0 < R) :
    0 < testRadius d C R := by unfold testRadius; positivity

omit [Fintype ι] in
theorem cell_card_bound (hr : 0 < R) (k : Fin m.count) (x y : Space d) :
    (∑ _i ∈ m.nodes k, C * dist x y / R) ≤ dist x y / testRadius d C R := by
  have hc := m.C_pos
  rw [sum_const,nsmul_eq_mul]
  have hw : ((m.nodes k).card:ℝ) ≤ (d:ℝ)+1 := by exact_mod_cast m.number k
  refine (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ C * dist x y / R)).trans_eq ?_
  rw [testRadius,div_div_eq_mul_div]
  ring

theorem trial_near (hr : 0 < R) (hh : h ≤ R) (hu : Reproduces φ z R)
    (k) (x) (hx : x ∈ m.T k) (y) (hy : y ∈ m.T k) :
    m.trial z R x - m.trial z R y ≤ dist x y / testRadius d C R := by
  have hc := m.C_pos
  by_cases hx' : m.trial z R x = 0
  · rw [hx',zero_sub]
    exact (neg_nonpos.mpr (m.trial_range hr hh hu y).1).trans
      (div_nonneg dist_nonneg (testRadius_pos d hc hr).le)
  have he := mem_ball.mp (m.trial_support hr hh hx')
  have hx₀ : x ∈ ball z (5*R) := mem_ball.mpr (by linarith only [hr,he])
  have hy₀ : y ∈ ball z (5*R) := mem_ball.mpr
    (by linarith only [he,hh,dist_triangle y x z,m.diameter k _ hy _ hx,(m.bounds k).2])
  rw [m.trial_difference hx₀ hy₀ hu hx hy]
  refine le_trans ?_ (m.cell_card_bound hr k x y)
  exact Finset.sum_le_sum fun i hi => m.trial_term (z:=z) hr hx hy hi

theorem trial_slope (hr : 0 < R) (hh : h ≤ R) (hu : Reproduces φ z R) :
    Slope (m.trial z R) (testRadius d C R) 1 := by
  refine global_slope (testRadius_pos d m.C_pos hr) (m.trial_continuous hr hh hu)
    (m.trial_range hr hh hu) m.T (fun k => (m.compact k).isClosed) ?_ (m.trial_near hr hh hu)
  intro x hx
  exact mem_iUnion.mp (m.inside_cover hu
    (ball_subset_ball (by linarith) (m.trial_support hr hh hx.ne')))

def testSupport (d : ℕ) (C R : ℝ) :=
  (4*R)^(d:ℝ) * ballSize d / (testRadius d C R)^d

def testCost (d : ℕ) (t C R : ℝ) :=
  1 + |localConstant d 2 t (testSupport d C R) 1 * (testRadius d C R)^((d:ℝ)-t)|

theorem testCost_pos (d : ℕ) (t C R : ℝ) : 0 < testCost d t C R := by
  unfold testCost
  positivity

def trialHat (hr : 0 < R) (hh : h ≤ R) (hu : Reproduces φ z R) :
    Hat (m.trial z R) (testRadius d C R) (testSupport d C R) where
  radius := testRadius_pos d m.C_pos hr
  size := div_pos (mul_pos (by positivity) (ball_pos d)) (pow_pos (testRadius_pos d m.C_pos hr) d)
  region := ball z (4*R)
  measurable := (m.trial_continuous hr hh hu).measurable
  bound x := by
    have he := m.trial_range hr hh hu x
    rw [abs_of_nonneg he.1]
    exact he.2
  zero x hx := not_ne_iff.mp (mt (m.trial_support hr hh) hx)
  meas := measurableSet_ball
  finite := measure_ball_lt_top.ne
  support_size := by
    rw [ball_scale z (by positivity : 0 < 4*R),testSupport,
      div_mul_cancel₀ _ (pow_pos (testRadius_pos d m.C_pos hr) d).ne']

theorem trial_energy [NeZero d] (ht : 0 < t) (h2 : t < 2)
    (hr : 0 < R) (hh : h ≤ R) (hu : Reproduces φ z R) :
    energy t (field φ (m.sample z R)) ≤ testCost d t C R := by
  apply ((m.trialHat hr hh hu).quadratic ht h2 (m.trial_slope hr hh hu)).2.trans
  exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)

#print axioms trial_slope
#print axioms trial_energy

end NonLocalLib.Application.N11.Critical.Triangulation
