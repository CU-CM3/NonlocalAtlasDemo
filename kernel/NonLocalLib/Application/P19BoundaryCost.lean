module
public import NonLocalLib.Application.P19OpenCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Locating every jump introduced by the exterior data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {d k : ℕ} {D U O : Set (Body d)} {w u : Body d → Body d}
variable {q e : Body d} {W f : ℝ → ℝ} {K a β M ε : ℝ} {δ : ℕ → ℝ}
open NonLocalLib.Application.P19.BoundedDeformation NonLocalLib.Application.P19
variable {x u₀ v₀ : SliceField U (Body d)}

/-- Only genuine two-trace jumps of the extension on the boundary are
charged. The surface area of an untouched portion is not added. -/
def boundaryCost (k : ℕ) (U : Set (Body d)) (w : Body d → Body d) (β : ℝ) (W : ℝ → ℝ) :=
  ENNReal.ofReal (2 * omega k / omega d * β * radialMass d W) *
    surface k (Body d) (jumpSet univ w ∩ frontier U)

theorem jumpSet_supported (hz : ∀ x ∉ U, w x = 0) :
    jumpSet O w ⊆ closure U := by
  rintro x ⟨_,n,p,m,hn,hpm,hp,hm⟩
  by_contra h
  have hc : ∀ᶠ y in 𝓝 x, w y = 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    exact hz y (fun h => hy (subset_closure h))
  exact hpm ((trace_local hn hc hp).symm.trans (trace_local (by simpa using hn) hc hm))

theorem surface_split (k : ℕ) (hU : IsOpen U) (hi : closure U ⊆ O)
    (hz : ∀ x ∉ U, w x = 0) :
    surface k (Body d) (jumpSet O w) = surface k (Body d) (jumpSet U w) +
      surface k (Body d) (jumpSet univ w ∩ frontier U) := by
  have he : jumpSet O w \ U = jumpSet univ w ∩ frontier U := by
    rw [frontier,hU.interior_eq]
    ext x
    exact ⟨fun h => ⟨⟨mem_univ _,h.1.2⟩,jumpSet_supported hz h.1,h.2⟩,
      fun h => ⟨⟨hi h.2.1,h.1.2⟩,h.2.2⟩⟩
  rw [jumpSet_inside w (subset_closure.trans hi),inter_comm U,← he]
  exact (measure_inter_add_sdiff _ hU.measurableSet).symm

#print axioms jumpSet_supported
#print axioms surface_split

end NonLocalLib.Application.P19.IntegralGeometry
