module

public import NonLocalLib.Application.F5StationaryInequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, choosing a tilt independent of scale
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

theorem choose_penalty (hC : 0 < C) (hD : 0 < D) (hb : 0 < B) :
    ∃ A > (0:ℝ), ∃ d > (0:ℝ), ∃ R > (0:ℝ),
    ∀ r : ℝ, r < R → (4*B*r + A⁻¹)*D ≤ C - A*d := by
  let A := 4*D/C
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A,ha,C/(2*A),by positivity,C/(16*B*D),by positivity,?_⟩
  intro r hr
  have h₁ := (lt_div_iff₀ (by positivity : 0 < 16*B*D)).mp hr
  have h₂ : A⁻¹*D = C/4 := by unfold A; field_simp
  have h₃ : A * (C/(2*A)) = C/2 := by field_simp
  linarith

theorem Approx.rate_lower [NeZero n] (m : Approx b Ω E) (he : MeasurableSet E)
    (hL : 0 < L) (hb : slopeBound L) (hB : 0 < B) (hM : 0 < M)
    (hM' : ∀ t : ℝ, 0 ≤ t → roofSlope t ≤ M) (ha : 0 < A)
    (hc : c ∈ Ioc (0:ℝ) 1) (hu : ‖e‖ = 1)
    (hr : 0 < r) (ho : closedBall x (2*r) ⊆ Ω)
    (hh : ∀ y ∈ closedBall x r, y ∉ E → -(B*r^2) < height x e y)
    (hz : z ∈ ball x (r/4)) (hz' : c*r ≤ height x e z)
    (hzx : NonLocalLib.Application.F5Density.Boundary z E)
    (hs : (4*B*r + A⁻¹)*(M*areaMax n L) ≤ c*(areaMin n L*(c/8)^n) - A*d) :
    d*r^n ≤ r*m.area (rate x r) := by
  have hx := (closedBall_subset_closedBall (show r ≤ 2*r by linarith)).trans ho
  have h₁ := m.radial_inequality he hr ha hB hc hu hx hh hz hz'
  have h₂ := m.bump_lower he hL hb hr hc hx hz hzx
  have h₃ := m.speed_upper he hL hb hr ho hM hM'
  apply (mul_le_mul_iff_right₀ ha).mp
  linarith only [mul_le_mul_of_nonneg_left h₁ hr.le,mul_le_mul_of_nonneg_left h₂ hc.1.le,
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 4*B*r+A⁻¹ by positivity),
    mul_le_mul_of_nonneg_right hs (pow_pos hr n).le]

#print axioms Approx.rate_lower

end NonLocalLib.Application.F5.ClassicalArea
