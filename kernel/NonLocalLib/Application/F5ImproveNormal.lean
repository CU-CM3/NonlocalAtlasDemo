module

public import NonLocalLib.Application.F5ImproveEstimate
public import NonLocalLib.Application.F5ImproveResidual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, estimating the projection onto a candidate normal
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

theorem Approx.mean_identity (m : Approx b Ω E) (e x : X) :
    m.mean (axisHeight e) x (1/4) = broad n * m.area (heightWeight e x) := by
  rw [mean,broad,heightWeight]; ring

theorem Approx.normal_identity (m : Approx b Ω E) (e x : X) :
    ⟪m.newNormal e,x⟫ = broad n * m.area (residual e x) -
      (m.mean (axisHeight e) x (1/4)-flatCost e*⟪e,x⟫) +
      m.mean (axisHeight e) 0 (1/4) := by
  rw [m.newNormal_formula,m.mean_identity,m.mean_identity,residual,
    m.area_add ((height_weight _ _).sub (height_weight _ _)) (probe_weight _ _),
    m.area_sub (height_weight _ _) (height_weight _ _)]
  ring

theorem Approx.normal_estimate [NeZero n] (m : Approx b (ball 0 1) E)
    (he : MeasurableSet E) (hrep : Representative (ball 0 1) E)
    (h₀ : (0:X) ∈ frontier E) (hu : ‖e‖ = 1) (hb : UnitBand E e ε)
    (hL : 0 < L) (hs : UniformSlope (radial (0:X) (1/4)) L)
    (harea : m.ratioArea 0 (3/4) ≤ 2*flatCost e)
    (hsmall : ∀ y ∈ frontier E, ‖y‖ ≤ 1/16 → m.ratioArea y (1/4) ≤ flatCost e + δ)
    (hx : x ∈ frontier E) (hn : ‖x‖ ≤ 1/16) :
    |⟪m.newNormal e,x⟫| ≤ errorFactor n L * ε * ‖x‖^2 * flatCost e + 2*ε*δ := by
  have h₁ := m.centered_error he hrep h₀ hu hb hx hn (hsmall x hx hn)
  have hz : ‖(0:X)‖ ≤ 1/16 := by norm_num
  have h₂ := m.centered_error he hrep h₀ hu hb h₀ hz (hsmall 0 h₀ hz)
  rw [inner_zero_right,mul_zero,sub_zero] at h₂
  have hh := m.residual_bound he h₀ hu hb hL hs hn harea
  rw [m.normal_identity]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_sub _ _) h₂).trans ?_
  rw [abs_mul,abs_of_pos (broad_pos n)]
  unfold errorFactor
  linarith [mul_le_mul_of_nonneg_left hh (broad_pos n).le]

#print axioms Approx.normal_estimate

end NonLocalLib.Application.F5.ClassicalArea
