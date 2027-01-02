module

public import NonLocalLib.Application.N11P1Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — a compactly supported P1 test on a fixed interior ball

Only the interior uses a partition of unity. It is enough to reproduce
constants on one fixed ball, even when boundary degrees of freedom are
removed. The cutoff is sampled at the vertices and extended by zero.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical.Triangulation

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {d : ℕ} {ι : Type*} [Fintype ι] {t C hmin h R : ℝ} {φ : ι → Space d → ℝ}
  (m : Triangulation φ t C hmin h) {z : Space d}

def Reproduces (φ : ι → Space d → ℝ) (z : Space d) (R : ℝ) :=
  ∀ x ∈ ball z (5*R), (∑ i, φ i x) = 1

def cut (z : Space d) (R : ℝ) (x : Space d) :=
  min 1 (max 0 (3 - dist x z / R))

theorem cut_range (x : Space d) : cut z R x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

theorem cut_full (hr : 0 < R) {x : Space d} (hx : dist x z ≤ 2*R) :
    cut z R x = 1 := by
  exact min_eq_left ((show (1:ℝ) ≤ 3-dist x z/R by linarith [(div_le_iff₀ hr).mpr hx]).trans
    (le_max_right ..))

theorem cut_support (hr : 0 < R) {x : Space d} (hx : cut z R x ≠ 0) :
    dist x z < 3*R := by
  contrapose! hx
  have hq := (le_div_iff₀ hr).mpr hx
  rw [cut,max_eq_left (by linarith),min_eq_right zero_le_one]

theorem cut_near (hr : 0 < R) (z x y : Space d) :
    |cut z R x - cut z R y| ≤ dist x y / R := by
  have h (a b : Space d) : cut z R a - cut z R b ≤ dist a b / R := by
    have hp := div_nonneg (dist_nonneg (x:=a) (y:=b)) hr.le
    have e : 3-dist a z/R ≤ 3-dist b z/R + dist a b/R := by
      have g := div_le_div_of_nonneg_right
        (dist_triangle_left b z a) hr.le
      rw [add_div] at g
      linarith
    unfold cut
    rw [sub_le_iff_le_add,add_comm]
    rcases le_total 1 (max 0 (3 - dist b z / R)) with h₁ | h₁
    · rw [min_eq_left h₁]
      exact (min_le_left ..).trans (le_add_of_nonneg_right hp)
    rw [min_eq_right h₁]
    apply (min_le_right ..).trans
    exact max_le (add_nonneg (le_max_left ..) hp)
      (e.trans (add_le_add_left (le_max_right ..) _))
  exact abs_sub_le_iff.mpr ⟨h x y,by rw [dist_comm]; exact h y x⟩

def sample (z : Space d) (R : ℝ) : Coeff ι :=
  WithLp.toLp 2 (fun i => cut z R (m.pos i))

def trial (z : Space d) (R : ℝ) := field φ (m.sample z R)

omit [Fintype ι] in
theorem active_near {i x} (hi : φ i x ≠ 0) : dist (m.pos i) x ≤ h := by
  obtain ⟨k,hi,hk⟩ := m.incident hi
  exact (m.diameter k _ (m.vertex k i hi) _ hk).trans (m.bounds k).2

theorem trial_support (hr : 0 < R) (hh : h ≤ R) {x : Space d} (hx : m.trial z R x ≠ 0) :
    x ∈ ball z (4*R) := by
  by_contra hn
  have hd := not_lt.mp (mt mem_ball.mpr hn)
  apply hx
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : φ i x = 0
  · exact mul_eq_zero_of_right _ hi
  have he : cut z R (m.pos i) = 0 := by
    by_contra hu
    have hw := m.active_near hi
    rw [dist_comm] at hw
    linarith [cut_support hr hu,dist_triangle x (m.pos i) z]
  exact mul_eq_zero_of_left he _

omit [Fintype ι] in
theorem unit_sample (hr : 0 < R) (hh : h ≤ R) {x : Space d} (hx : x ∈ ball z R)
    {i} (hi : φ i x ≠ 0) : m.sample z R i = 1 :=
  cut_full hr ((dist_triangle _ x _).trans (by linarith [mem_ball.mp hx,m.active_near hi]))

theorem trial_range (hr : 0 < R) (hh : h ≤ R) (hu : Reproduces φ z R) (x : Space d) :
    m.trial z R x ∈ Icc (0:ℝ) 1 := by
  by_cases hx : m.trial z R x = 0
  · simp [hx]
  have he := hu x (ball_subset_ball (by linarith) (m.trial_support hr hh hx))
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (cut_range _).1 (m.range i x).1
  exact le_trans (sum_le_sum fun i _ => mul_le_of_le_one_left (m.range i x).1
    (cut_range (z:=z) (R:=R) (m.pos i)).2) he.le

#print axioms cut_near
#print axioms trial_support
#print axioms trial_range

end NonLocalLib.Application.N11.Critical.Triangulation
