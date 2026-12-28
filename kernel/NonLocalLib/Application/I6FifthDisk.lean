module

public import NonLocalLib.Application.I6FifthFaceDual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact tent weights on a flat relative face disk
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ}
namespace Sheet
variable (U : Sheet d)

/-- A relative disk in the patch. Its centre does not have to be the
vertex at which the affine polynomial is to be evaluated. -/
structure Disk (U : Sheet d) where
  z : Plane d
  r : ℝ
  pos : 0 < r
  ℓ : Plane d →L[ℝ] ℝ
  flat : ∀ x, U.level x = ℓ (x-z)
  sub : ∀ x, U.level x = 0 → dist x z < r → x ∈ U.patch

namespace Disk
variable {U} (D : Disk U)

theorem zero : U.level D.z = 0 := by simp [D.flat]

theorem member : D.z ∈ U.patch := D.sub _ D.zero (by rw [dist_self]; exact D.pos)

def tent (x : Plane d) := max (1 - dist x D.z / D.r) 0

theorem continuous_tent : Continuous D.tent := by unfold tent; fun_prop

theorem nonneg (x : Plane d) : 0 ≤ D.tent x := le_max_right _ _

theorem bound (x : Plane d) : |D.tent x| ≤ 1 := by
  rw [abs_of_nonneg (D.nonneg x)]
  exact max_le (sub_le_self _ (div_nonneg dist_nonneg D.pos.le)) zero_le_one

theorem supported : U.supported D.tent := by
  intro x hx hn
  have he : D.r ≤ dist x D.z := le_of_not_gt fun h => hn (D.sub x hx h)
  rw [tent,max_eq_right (sub_nonpos.mpr ((one_le_div D.pos).mpr he))]

def footRegion := {x | U.level x ∈ Ioo (0:ℝ) 1 ∧ dist (U.foot x) D.z < D.r/2}

theorem footprint_open : IsOpen D.footRegion :=
  (isOpen_Ioo.preimage U.cont).inter
    (isOpen_lt (U.foot_cont.dist continuous_const) continuous_const)

def mid := D.z + (1/2:ℝ) • U.v

theorem mid_mem : D.mid ∈ D.footRegion := by
  have he := D.pos
  change U.level D.mid ∈ Ioo (0:ℝ) 1 ∧ dist (U.foot D.mid) D.z < D.r/2
  rw [mid,U.vertical,D.zero,U.foot_shift,U.foot_id D.member,dist_self]
  exact ⟨by norm_num,half_pos he⟩

theorem footprint_subset : D.footRegion ⊆ U.tube 1 := by
  intro x hx
  exact ⟨D.sub _ (U.foot_zero x) (hx.2.trans (half_lt_self D.pos)),hx.1.1.le,hx.1.2.le⟩

def total := ∫ z, D.tent z ∂U.face

theorem total_eq : D.total = ∫ x in U.tube 1, D.tent (U.foot x) :=
  integral_map U.foot_cont.measurable.aemeasurable D.continuous_tent.aestronglyMeasurable

#print axioms footprint_subset

end Disk

end Sheet

end NonLocalLib.Application.I6.Graded.Fifth
