module
public import NonLocalLib.Application.N11FluxField
public import NonLocalLib.Kernel.PlanarSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N11 · Localizing the singularity away from every mesh face
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical.Triangulation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing
open scoped ContDiff
variable {d : ℕ} {x y : Space d} {t : ℝ}
variable {ι : Type*} {C hmin h : ℝ} {φ : ι → Space d → ℝ}
    (m : Triangulation φ t C hmin h)

def body := ⋃ i, m.T i

theorem body_measurable : MeasurableSet m.body := MeasurableSet.iUnion fun i => (m.compact i).measurableSet

theorem cell_interior (i) : (interior (m.T i)).Nonempty :=
  ⟨m.c i,mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (closedBall_mem_nhds _ (div_pos (m.cell_pos i) m.C_pos)) (m.inball i))⟩

theorem interior_ae : ∀ᵐ x ∂volume.restrict m.body, x ∈ interior m.body ∧
    x ∉ ⋃ i, frontier (m.T i) := by
  have hn : volume (⋃ i, frontier (m.T i)) = 0 :=
    measure_iUnion_null fun i => (m.convex i).addHaar_frontier volume
  have ha : ∀ᵐ x ∂volume, x ∉ ⋃ i, frontier (m.T i) := by
    rw [ae_iff]; simpa only [not_not,ofPred_mem_eq] using hn
  filter_upwards [ae_restrict_mem m.body_measurable,ae_restrict_of_ae ha] with x hx hm
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have h : x ∈ interior (m.T i) :=
    Classical.byContradiction fun hw => hm (mem_iUnion.mpr ⟨i,subset_closure hi,hw⟩)
  exact ⟨interior_mono (subset_iUnion m.T i) h,hm⟩

def inside (b : ContDiffBump x) :=
  (∀ y ∈ m.bodyᶜ, b.rOut < dist y x) ∧
    ∀ i, ∀ y ∈ frontier (m.T i), b.rOut < dist y x

theorem choose_bump :
    ∀ᵐ x ∂volume.restrict m.body, ∃ b : ContDiffBump x, m.inside b := by
  filter_upwards [m.interior_ae] with x hx
  have hc : IsClosed (⋃ i, frontier (m.T i)) := isClosed_iUnion_of_finite fun _ => isClosed_frontier
  have hv := inter_mem (mem_interior_iff_mem_nhds.mp hx.1) (hc.isOpen_compl.mem_nhds hx.2)
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv
  refine ⟨⟨r/2,r,half_pos hr,half_lt_self hr⟩,?_,?_⟩
  · exact fun y hy => lt_of_not_ge fun h => hy (hsub (mem_closedBall.mpr h)).1
  exact fun i y hy => lt_of_not_ge fun h =>
    (hsub (mem_closedBall.mpr h)).2 (mem_iUnion.mpr ⟨i,hy⟩)

#print axioms body_measurable
#print axioms cell_interior
#print axioms interior_ae
#print axioms choose_bump

end NonLocalLib.Application.N11.Critical.Triangulation
