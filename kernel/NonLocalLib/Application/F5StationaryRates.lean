module

public import NonLocalLib.Application.F5StationaryRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, uniform differentiability in the scale variable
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

def radialRate (x : X) (r : ℝ) : X → ℝ := r⁻¹ • spread x r

theorem radius_deriv (x y : X) (hr : 0 < r) :
    HasDerivAt (fun t => radial x t y) (radialRate x r y) r := by
  have hd := (((hasDerivAt_id' r).pow 2).inv (by change r^2 ≠ 0; positivity)).mul_const (‖y-x‖^2)
  have hh := (roof_deriv (rarg x r y)).comp r hd
  convert hh using 1 <;> try rfl
  unfold radialRate spread speed rarg
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply]
  field_simp
  ring

theorem radius_continuous (x y : X) (hr : 0 < r) :
    ContinuousAt (fun p : ℝ × X => radialRate x p.1 p.2) (r,y) := by
  have ht : ContinuousAt (fun p : ℝ × X => p.1) (r,y) := continuous_fst.continuousAt
  have hs : ContinuousAt (fun p : ℝ × X => ‖p.2-x‖^2) (r,y) := by fun_prop
  have hh : ContinuousAt (fun p : ℝ × X => rarg x p.1 p.2) (r,y) :=
    ((ht.pow 2).inv₀ (by change r^2 ≠ 0; positivity)).mul hs
  exact (ht.inv₀ hr.ne').mul ((continuousAt_const.mul hh).mul
    (roofSlope_smooth.continuous.continuousAt.comp hh))

theorem radialRate_out (hr : 0 < r) (hy : y ∉ closedBall x r) : radialRate x r y = 0 := by
  rw [radialRate,Pi.smul_apply,spread_out hr hy,smul_zero]

theorem uniform_rate (x : X) (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 r, ∀ y : X, |radialRate x t y - radialRate x r y| < ε := by
  have h : ∀ᶠ t in 𝓝 r, ∀ y ∈ closedBall x (2*r),
      |radialRate x t y - radialRate x r y| < ε := by
    apply (isCompact_closedBall x (2*r)).eventually_forall_of_forall_eventually
    intro y _
    have hh : ContinuousAt (fun z : ℝ × X => |radialRate x z.1 z.2 - radialRate x r z.2|) (r,y) :=
      ((radius_continuous x y hr).sub
        ((((spread_weight x hr).scale r⁻¹).smooth.continuous.comp continuous_snd).continuousAt)).abs
    exact hh.eventually_lt continuousAt_const (by simpa using hε)
  filter_upwards [h,lt_mem_nhds hr,gt_mem_nhds (show r < 2*r by linarith)] with t ht h₁ h₂
  intro y
  by_cases hy : y ∈ closedBall x (2*r)
  · exact ht _ hy
  rw [radialRate_out h₁ (fun h => hy (closedBall_subset_closedBall (le_of_lt h₂) h)),
    radialRate_out hr (fun h => hy (closedBall_subset_closedBall (by linarith) h)),
    sub_zero,abs_zero]
  exact hε

#print axioms uniform_rate

end NonLocalLib.Application.F5.ClassicalArea
