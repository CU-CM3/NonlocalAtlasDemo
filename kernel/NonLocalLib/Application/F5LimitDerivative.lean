module

public import NonLocalLib.Application.F5LimitLocalizationTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear profiles give the uniform rescaled derivative estimate
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Passage
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : H →ₗᵢ[ℝ] Space n} {u : Space n → ℝ}

theorem linear_estimate (α : ℝ) (w : X) (hw : ∀ x, u x = ⟪w,x⟫) :
    InteriorEstimate α u := by
  refine ⟨1,one_pos,fun R _ y _ => ?_⟩
  let D := (R / R^(1+α)) • (innerSL ℝ w)
  have hd : Blowup.zoom α R u = D := by
    ext z
    change u (R • z) / R^(1+α) = R/R^(1+α) * ⟪w,z⟫
    rw [hw,real_inner_smul_right]
    ring
  rw [hd]
  exact ⟨D.differentiableAt,by simp⟩

theorem pull_linear (m : Frame e L) (hu : ∀ z, u z = u (shadow e z))
    (h : ∃ b : H, ∀ y, (u ∘ L) y = ⟪b,y⟫) :
    ∃ w : X, ∀ x, u x = ⟪w,x⟫ := by
  obtain ⟨b,hb⟩ := h
  refine ⟨L b,fun x => ?_⟩
  obtain ⟨y,hy⟩ := m.onto _ (perpendicular m.unit x)
  rw [hu x,← hy,show u (L y) = ⟪b,y⟫ from hb y,← L.inner_map_map,hy,
    shadow,inner_sub_right,real_inner_smul_right,real_inner_comm e (L b),
    m.perp,mul_zero,sub_zero]

end NonLocalLib.Application.F5.Passage
