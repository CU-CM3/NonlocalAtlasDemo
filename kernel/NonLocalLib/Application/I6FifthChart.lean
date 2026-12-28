module

public import NonLocalLib.Application.I6FifthStream
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Lipschitz graphs as signed heights in a fixed transverse direction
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

/-- The graph condition on a neighbourhood of c. The function l is
vertical coordinate minus a Lipschitz function of the transverse
coordinates. Its values away from the neighbourhood are immaterial. -/
structure Chart (T : Board d h C N ι σ) (c : Plane d) where
  R : ℝ
  pos : 0 < R
  w : Plane d
  l : Plane d → ℝ
  k : ℝ≥0
  bounded : LipschitzWith k l
  shift : ∀ x (t : ℝ), l (x+t • w) = l x+t
  side : ∀ x ∈ ball c R, x ∈ body T ↔ 0 ≤ l x

namespace Chart
variable {c : Plane d} (P : Chart T c)

theorem inner {x : Plane d} (hx : x ∈ ball c P.R) :
    x ∈ interior (body T) ↔ 0 < P.l x := by
  constructor
  · intro h
    have he : Continuous (fun t : ℝ => x+t • P.w) := by fun_prop
    have hh : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), x+t • P.w ∈ ball c P.R ∩ interior (body T) :=
      he.continuousAt.eventually (isOpen_ball.inter isOpen_interior |>.mem_nhds
        (by simpa using (show x ∈ ball c P.R ∩ interior (body T) from ⟨hx,h⟩)))
    obtain ⟨t,ht,hneg⟩ := (hh.filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Iio (0:ℝ)))).exists
    have hl := (P.side _ ht.1).mp (interior_subset ht.2)
    rw [P.shift] at hl
    linarith only [show t < 0 from hneg,hl]
  intro h
  let W := ball c P.R ∩ {y | 0 < P.l y}
  have hw : IsOpen W := isOpen_ball.inter (isOpen_lt continuous_const P.bounded.continuous)
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (hw.mem_nhds (show x ∈ W from ⟨hx,h⟩)) fun y hy => (P.side y hy.1).mpr hy.2.le)

theorem edge {x : Plane d} (hx : x ∈ ball c P.R) :
    x ∈ frontier (body T) ↔ P.l x = 0 := by
  rw [frontier,(compact_body T).isClosed.closure_eq,Set.mem_sdiff,P.side x hx,P.inner hx]
  exact ⟨fun h => le_antisymm (le_of_not_gt h.2) h.1,fun h => ⟨h.ge,not_lt.mpr h.le⟩⟩

def radius := P.R/5

def scale := P.radius / (‖P.w‖ + 1)

theorem radius_pos : 0 < P.radius := div_pos P.pos (by norm_num)

theorem scale_pos : 0 < P.scale := div_pos P.radius_pos (by positivity)

theorem speed : ‖P.scale • P.w‖ ≤ P.radius := by
  rw [norm_smul,Real.norm_of_nonneg P.scale_pos.le,scale,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  linarith only [P.radius_pos]

#print axioms edge

end Chart

end NonLocalLib.Application.I6.Graded.Fifth
