module

public import NonLocalLib.Application.I6FifthBoundaryMeasure
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A vertical coordinate and compact graph patch
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ}

/-- A graph patch and its signed vertical height, normalized so that
moving along the fixed inward vector adds the translation parameter.
No normal derivative or surface element is required. -/
structure Sheet (d : ℕ) where
  v : Plane d
  level : Plane d → ℝ
  lip : ℝ≥0
  regular : LipschitzWith lip level
  vertical : ∀ x (t : ℝ), level (x+t • v) = level x+t
  patch : Set (Plane d)
  compact : IsCompact patch
  zero : ∀ x ∈ patch, level x = 0

namespace Sheet
variable (U : Sheet d)

def foot (x : Plane d) := x - U.level x • U.v

theorem cont : Continuous U.level := U.regular.continuous

theorem foot_cont : Continuous U.foot :=
  continuous_id.sub (U.cont.smul continuous_const)

theorem foot_shift (x : Plane d) (t : ℝ) : U.foot (x+t • U.v) = U.foot x := by
  rw [foot,U.vertical,add_smul,foot]
  abel

theorem foot_zero (x : Plane d) : U.level (U.foot x) = 0 := by
  rw [foot,sub_eq_add_neg,← neg_smul,U.vertical,add_neg_cancel]

theorem foot_id {x : Plane d} (hx : x ∈ U.patch) : U.foot x = x := by
  rw [foot,U.zero x hx,zero_smul,sub_zero]

def graph (x : Plane d) := (U.foot x,U.level x)

def point (q : Plane d × ℝ) := q.1 + q.2 • U.v

theorem graph_cont : Continuous U.graph := U.foot_cont.prodMk U.cont

theorem point_cont : Continuous U.point := by unfold point; fun_prop

theorem project (x : Plane d) : U.point (U.graph x) = x := sub_add_cancel _ _

def band (J : Set ℝ) := U.foot ⁻¹' U.patch ∩ U.level ⁻¹' J

def tube (δ : ℝ) := U.band (Icc 0 δ)

theorem band_image (J : Set ℝ) : U.band J = U.point '' (U.patch ×ˢ J) := by
  ext x
  constructor
  · exact fun hx => ⟨U.graph x,hx,U.project x⟩
  rintro ⟨⟨z,s⟩,⟨hz,hs⟩,rfl⟩
  change U.foot (z+s • U.v) ∈ U.patch ∧ U.level (z+s • U.v) ∈ J
  rw [U.foot_shift,U.foot_id hz,U.vertical,U.zero z hz,zero_add]
  exact ⟨hz,hs⟩

theorem band_compact {J : Set ℝ} (hJ : IsCompact J) : IsCompact (U.band J) := by
  rw [U.band_image]
  exact (U.compact.prod hJ).image U.point_cont

theorem tube_compact (δ : ℝ) : IsCompact (U.tube δ) := U.band_compact isCompact_Icc

#print axioms band_compact

end Sheet

end NonLocalLib.Application.I6.Graded.Fifth
