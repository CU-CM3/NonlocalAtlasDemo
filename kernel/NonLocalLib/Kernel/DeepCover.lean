module
public import NonLocalLib.Kernel.CoreStarts
public import NonLocalLib.Kernel.MovingWindowLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interior windows recover an arbitrary open body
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

/-- The interior avoids an unnecessary regularity assumption on a
distance function at the boundary. -/
def deep (U : Set (Body d)) (r : ℝ) :=
  interior {x | closedBall x r ⊆ U}

theorem deep_ball {x : Body d} (hx : x ∈ deep U ε) : closedBall x ε ⊆ U :=
  interior_subset hx

theorem deep_inside (he : 0 ≤ ε) : deep U ε ⊆ U :=
  fun _ hx => deep_ball hx (mem_closedBall_self he)

theorem deep_mono (h : Antitone δ) : Monotone (fun n => deep U (δ n)) := by
  intro m n hmn
  apply interior_mono
  intro x hx
  exact (closedBall_subset_closedBall (h hmn)).trans hx

theorem deep_cover (hU : IsOpen U) (ht : Tendsto δ atTop (𝓝 0)) :
    U ⊆ ⋃ n, deep U (δ n) := by
  intro x hx
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (half_pos hr))).exists
  apply mem_iUnion.mpr
  refine ⟨n,mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
    ⟨r/2,half_pos hr,?_⟩)⟩
  intro y hy z hz
  apply hb
  rw [mem_ball] at hy ⊢
  rw [mem_closedBall] at hz
  linarith [dist_triangle z y x]

#print axioms deep_ball
#print axioms deep_inside
#print axioms deep_mono
#print axioms deep_cover

end NonLocalLib.Kernel.SliceLimit
