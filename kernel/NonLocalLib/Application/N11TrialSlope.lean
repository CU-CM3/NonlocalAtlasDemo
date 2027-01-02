module

public import NonLocalLib.Application.N11InteriorTest
public import NonLocalLib.Application.N11InteriorBump
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — uniform Lipschitz control of the sampled cutoff

On an active cell subtract the same scalar from all nodal values. The
constant cancels because hats sum to one. Each coefficient difference
is bounded by the cell diameter divided by the macroscopic radius, and
that diameter cancels the local inverse estimate.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical.Triangulation

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {d : ℕ} {ι : Type*} [Fintype ι] {t C hmin h R : ℝ} {φ : ι → Space d → ℝ}
  (m : Triangulation φ t C hmin h) {z : Space d}

theorem inside_cover (hu : Reproduces φ z R) : ball z (5*R) ⊆ m.body := by
  intro x hx
  by_contra hx'
  have he := hu x hx
  simp [fun i => m.outside i x hx'] at he

theorem trial_continuous (hr : 0 < R) (hh : h ≤ R) (hu : Reproduces φ z R) :
    Continuous (m.trial z R) := by
  have hc : ContinuousOn (m.trial z R) m.body := by
    apply (locallyFinite_of_finite m.T).continuousOn_iUnion (fun k => (m.compact k).isClosed)
    intro k
    exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (m.piecewise i k).1
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ ball z (5*R)
  · exact hc.continuousAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hx) (m.inside_cover hu))
  have hd := not_lt.mp (mt mem_ball.mpr hx)
  refine (continuousAt_const (y:=(0:ℝ))).congr ?_
  filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
    (show 4*R < dist x z by linarith)] with y hy
  exact (not_ne_iff.mp fun hg => (mem_ball.mp (m.trial_support hr hh hg)).not_ge (le_of_lt hy)).symm

def testRadius (d : ℕ) (C R : ℝ) := R/(((d:ℝ)+1)*C)

theorem trial_difference {x y : Space d} (hx : x ∈ ball z (5*R)) (hy : y ∈ ball z (5*R))
    (hu : Reproduces φ z R) {k} (hx' : x ∈ m.T k) (hy' : y ∈ m.T k) :
    m.trial z R x - m.trial z R y =
      ∑ i ∈ m.nodes k, (m.sample z R i - cut z R x)*(φ i x - φ i y) := by
  have he : (∑ i, cut z R x * (φ i x - φ i y)) = 0 := by
    rw [← mul_sum,sum_sub_distrib,hu x hx,hu y hy,sub_self,mul_zero]
  rw [sum_subset (Finset.subset_univ (m.nodes k)) (f:=fun i =>
    (m.sample z R i - cut z R x)*(φ i x - φ i y)) (by
      intro i _ hi
      rw [m.off i k hi x hx',m.off i k hi y hy',sub_self,mul_zero])]
  simp only [sub_mul,sum_sub_distrib,he,sub_zero]
  simp only [mul_sub,sum_sub_distrib,trial,field]

omit [Fintype ι] in
theorem trial_term (hr : 0 < R) {k} {x y : Space d} (hx : x ∈ m.T k) (hy : y ∈ m.T k)
    {i} (hi : i ∈ m.nodes k) :
    (m.sample z R i - cut z R x)*(φ i x - φ i y) ≤ C * dist x y / R := by
  have hs := m.cell_pos k
  have hc := m.C_pos
  have ha : |m.sample z R i - cut z R x| ≤ m.size k / R :=
    (cut_near hr z (m.pos i) x).trans (div_le_div_of_nonneg_right
      (m.diameter k _ (m.vertex k i hi) _ hx) hr.le)
  have hv {a b : Space d} (he : a ∈ m.T k) (hf : b ∈ m.T k) :=
    affine_slope (div_pos hs hc) (m.inball k) (m.piecewise i k).2 (m.range i) he hf
  have hb : |φ i x - φ i y| ≤ dist x y / (m.size k / C) :=
    abs_sub_le_iff.mpr ⟨hv hx hy,by rw [dist_comm]; exact hv hy hx⟩
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans_eq (by field_simp)

#print axioms trial_continuous
#print axioms trial_difference
#print axioms trial_term

end NonLocalLib.Application.N11.Critical.Triangulation
