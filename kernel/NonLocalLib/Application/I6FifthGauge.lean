module

public import NonLocalLib.Application.I6FifthPhysical
public import Mathlib.Analysis.Convex.Gauge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The radial coordinate on a compact convex physical mesh
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

/-- A convex base with a chosen interior centre. -/
structure Hub (T : Board d h C N ι σ) where
  o : Plane d
  convex : Convex ℝ (body T)
  inside : o ∈ interior (body T)

namespace Hub
variable (P : Hub T)

def shifted := (fun x => P.o + x) ⁻¹' body T

theorem convex_shifted : Convex ℝ P.shifted := P.convex.translate_preimage_right P.o

theorem compact_shifted : IsCompact P.shifted := by
  have he : P.shifted = (fun x => x-P.o) '' body T := by
    ext x
    simp [shifted,sub_eq_iff_eq_add,add_comm]
  rw [he]
  exact (compact_body T).image (continuous_id.sub continuous_const)

theorem near : P.shifted ∈ 𝓝 (0:Plane d) := by
  have h : body T ∈ 𝓝 (P.o + 0) := by simpa using mem_interior_iff_mem_nhds.mp P.inside
  exact (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds h

def radius (x : Plane d) := gauge P.shifted (x-P.o)

theorem radius_lip : ∃ k, LipschitzWith k P.radius := by
  obtain ⟨k,hk⟩ := P.convex_shifted.lipschitz_gauge P.near
  exact ⟨k,fun x y => by simpa [radius] using hk (x-P.o) (y-P.o)⟩

theorem radius_cont : Continuous P.radius :=
  (continuous_gauge P.convex_shifted P.near).comp (continuous_id.sub continuous_const)

theorem radius_nn (x : Plane d) : 0 ≤ P.radius x := gauge_nonneg _

theorem radius_zero (x : Plane d) : P.radius x = 0 ↔ x = P.o := by
  have hb := P.compact_shifted.isVonNBounded ℝ
  rw [radius,gauge_eq_zero (absorbent_nhds_zero P.near) hb,sub_eq_zero]

theorem mem (x : Plane d) : P.radius x ≤ 1 ↔ x ∈ body T := by
  rw [radius,gauge_le_one_iff_mem_closure P.convex_shifted P.near,
    P.compact_shifted.isClosed.closure_eq]
  simp [shifted,add_comm]

theorem inner_mem (x : Plane d) : P.radius x < 1 ↔ x ∈ interior (body T) := by
  rw [radius,gauge_lt_one_iff_mem_interior P.convex_shifted P.near]
  change x-P.o ∈ interior ((Homeomorph.addLeft P.o) ⁻¹' body T) ↔ _
  rw [← Homeomorph.preimage_interior]
  simp [add_comm]

theorem edge (x : Plane d) : P.radius x = 1 ↔ x ∈ frontier (body T) := by
  rw [eq_iff_le_not_lt,P.mem,P.inner_mem,frontier,(compact_body T).isClosed.closure_eq]
  rfl

#print axioms edge

end Hub

end NonLocalLib.Application.I6.Graded.Fifth
