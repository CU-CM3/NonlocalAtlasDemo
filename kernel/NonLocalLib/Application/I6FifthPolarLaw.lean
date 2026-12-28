module

public import NonLocalLib.Application.I6FifthLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint law of angle and radius on a convex mesh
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

namespace Hub
variable (P : Hub T)

open MeasurableSpace Measure

theorem rectangle [NeZero d] {s : Set (Plane d)} (hs : MeasurableSet s) (r : ℝ) :
    (baseVol T).map P.joint (s ×ˢ Iic r) = P.surface s * law d (Iic r) := by
  rw [surface,map_apply P.joint_meas (hs.prod measurableSet_Iic),map_apply P.site_meas hs,
    baseVol,restrict_apply (P.joint_meas (hs.prod measurableSet_Iic)),
    restrict_apply (P.site_meas hs)]
  rcases le_or_gt r 0 with h|h
  · rw [law_small h,mul_zero]
    apply measure_mono_null _ (measure_singleton P.o)
    intro x hx
    exact (P.radius_zero x).mp (le_antisymm (hx.1.2.trans h) (P.radius_nn x))
  rcases le_or_gt r 1 with hu|hu
  · rw [P.smaller h hu s,P.scaled h,law_apply h.le hu,mul_comm]
  have he : P.joint ⁻¹' (s ×ˢ Iic r) ∩ body T = P.site ⁻¹' s ∩ body T := by
    ext x
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,((P.mem x).mpr h.2).trans hu.le⟩,h.2⟩⟩
  rw [he,law_big hu.le,mul_one]

def spans [NeZero d] : (law d).FiniteSpanningSetsIn (range Iic) where
  set n := Iic (n:ℝ)
  set_mem _ := mem_range_self _
  finite _ := measure_lt_top _ _
  spanning := iUnion_eq_univ_iff.mpr fun x => by
    obtain ⟨n,hn⟩ := exists_nat_gt x
    exact ⟨n,hn.le⟩

theorem polar_law [NeZero d] : P.surface.prod (law d) = (baseVol T).map P.joint := by
  refine prod_eq_generateFrom generateFrom_measurableSet
    ((borel_eq_generateFrom_Iic _).symm.trans BorelSpace.measurable_eq.symm)
    isPiSystem_measurableSet isPiSystem_Iic P.surface.toFiniteSpanningSetsIn spans
    fun s hs => forall_mem_range.mpr (P.rectangle hs)

#print axioms polar_law

end Hub

end NonLocalLib.Application.I6.Graded.Fifth
