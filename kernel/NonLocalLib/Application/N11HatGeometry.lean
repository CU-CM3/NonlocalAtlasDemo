module

public import NonLocalLib.Application.N11Triangulation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 · Hat support and the zero-trace extension
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical.Triangulation

open MeasureTheory Real Filter Topology Metric Set
open scoped Classical

variable {d : ℕ} {ι : Type*}
  {t C hmin h : ℝ} {φ : ι → Space d → ℝ}
  (m : Triangulation φ t C hmin h)

def region (i) := ball (m.pos i) ((2*C^3) * m.rad i)

theorem region_size (i) :
    volume.real (m.region i) = supportFactor d C * (m.rad i)^d := by
  have hp := m.rad_pos i
  have hc := m.C_pos
  rw [region,ball_scale _ (by positivity),rpow_natCast,mul_pow,supportFactor]
  ring

theorem incident {i x} (hx : φ i x ≠ 0) :
    ∃ k, i ∈ m.nodes k ∧ x ∈ m.T k := by
  by_cases hm : x ∈ ⋃ k, m.T k
  · obtain ⟨k,hk⟩ := mem_iUnion.mp hm
    exact ⟨k,Classical.byContradiction fun h => hx (m.off i k h x hk),hk⟩
  exact False.elim (hx (m.outside i x hm))

theorem supported {i x} (hx : φ i x ≠ 0) : x ∈ m.region i := by
  obtain ⟨k,hi,hk⟩ := m.incident hx
  have hc := m.C_pos
  refine mem_ball.mpr ((m.diameter k _ hk _ (m.vertex k i hi)).trans_lt ?_)
  have h₁ := m.localSize k _ i hi (m.chosen i)
  have hp := m.cell_pos k
  rw [show 2*C^3*m.rad i = 2*(C*m.size (m.select i)) by unfold rad; field_simp]
  linarith

def hat (i) : Hat (φ i) (m.rad i) (supportFactor d C) where
  radius := m.rad_pos i
  size := by
    unfold supportFactor
    have := m.C_pos
    exact mul_pos (by positivity) (ball_pos d)
  region := m.region i
  measurable := m.measurable _
  bound x := by rw [abs_of_nonneg (m.range i x).1]; exact (m.range i x).2
  zero _ hx := not_not.mp fun h => hx (m.supported h)
  meas := measurableSet_ball
  finite := measure_ball_lt_top.ne
  support_size := (m.region_size _).le

include m in
theorem extension_continuous (ht : 1 ≤ t) (i : ι) : Continuous (φ i) := by
  let K := ⋃ k, m.T k
  have hc (k) := (m.compact k).isClosed
  have hK : IsClosed K := isClosed_iUnion_of_finite hc
  have h₁ : ContinuousOn (φ i) K := (locallyFinite_of_finite m.T).continuousOn_iUnion
    hc (fun k => (m.piecewise i k).1)
  have h₂ : ContinuousOn (φ i) (interior K)ᶜ := by
    refine (continuousOn_const (c:=(0:ℝ))).congr fun x hx => ?_
    by_cases hm : x ∈ K
    · exact m.trace ht i x ⟨subset_closure hm,hx⟩
    exact m.outside i x hm
  have he : K ∪ (interior K)ᶜ = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ interior K
    · exact Or.inl (interior_subset hx)
    exact Or.inr hx
  have hv := h₁.union_of_isClosed h₂ hK isOpen_interior.isClosed_compl
  rw [he] at hv
  exact continuousOn_univ.mp hv

theorem slope (ht : 1 ≤ t) (i : ι) : Slope (φ i) (m.rad i) 1 := by
  refine global_slope (m.rad_pos i) (m.extension_continuous ht i)
    (m.range i) m.T (fun k => (m.compact k).isClosed) ?_ ?_
  · intro x hx
    obtain ⟨k,_,hk⟩ := m.incident hx.ne'
    exact ⟨k,hk⟩
  intro k x hx y hy
  by_cases hi : i ∈ m.nodes k
  · exact affine_slope (m.rad_pos _) (m.inscribed hi) (m.piecewise i k).2 (m.range i) hx hy
  rw [m.off i k hi x hx,m.off i k hi y hy,sub_self]
  exact div_nonneg dist_nonneg (m.rad_pos i).le

#print axioms supported
#print axioms extension_continuous
#print axioms slope

end NonLocalLib.Application.N11.Critical.Triangulation
