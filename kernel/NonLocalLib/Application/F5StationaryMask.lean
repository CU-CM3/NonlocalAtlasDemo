module

public import NonLocalLib.Application.F5StationaryTilt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, localizing the negative-height error in the interior phase
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

def below (x e : X) (r B : ℝ) (y : X) := (-height x e y - B*r^2)/(B*r^2)

def mask (x e : X) (r B : ℝ) (y : X) := speed x r y * Real.smoothTransition (below x e r B y)

theorem height_smooth (x e : X) : ContDiff ℝ 1 (height x e) :=
  contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)

theorem mask_weight (x e : X) (B : ℝ) (hr : 0 < r) : WeightFn (mask x e r B) := by
  have h : ContDiff ℝ 1 (below x e r B) :=
    ((height_smooth x e).neg.sub contDiff_const).div_const _
  exact weight_supported ((speed_smooth x r).mul (Real.smoothTransition.contDiff.comp h))
    (fun z hz => by rw [mask,speed_out hr hz,zero_mul])

theorem mask_nn (x e y : X) (r B : ℝ) : 0 ≤ mask x e r B y :=
  mul_nonneg (speed_nn _ _ _) (Real.smoothTransition.nonneg _)

theorem mask_one (hr : 0 < r) (hb : 0 < B) (hh : height x e y ≤ -(2*B*r^2)) :
    mask x e r B y = speed x r y := by
  have h : 1 ≤ below x e r B y := (one_le_div (by positivity)).mpr (by linarith)
  rw [mask,Real.smoothTransition.one_of_one_le h,mul_one]

theorem mask_supported (hr : 0 < r) (hb : 0 < B)
    (hh : ∀ y ∈ closedBall x r, y ∉ E → -(B*r^2) < height x e y) :
    tsupport (mask x e r B) ⊆ E := by
  have ht : tsupport (mask x e r B) ⊆
      closedBall x r ∩ {y | height x e y ≤ -(B*r^2)} := by
    apply closure_minimal _ (isClosed_closedBall.inter
      (isClosed_le (height_smooth x e).continuous continuous_const))
    intro y hy
    constructor
    · by_contra hz
      exact hy (by rw [mask,speed_out hr hz,zero_mul])
    change height x e y ≤ _
    by_contra! h
    have h' : below x e r B y ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact hy (by rw [mask,Real.smoothTransition.zero_of_nonpos h',mul_zero])
  intro y hy
  exact Classical.byContradiction fun h => (not_lt.mpr (ht hy).2) (hh _ (ht hy).1 h)

#print axioms mask_supported

end NonLocalLib.Application.F5.ClassicalArea
