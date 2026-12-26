module

public import NonLocalLib.Application.F5StationaryGain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, a lower bound on the radial derivative from a boundary point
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

theorem bump_weight (z : X) (r c : ℝ) : WeightFn (bump z r c) := shield_weight _ _ _

theorem Approx.radial_inequality [NeZero n] (m : Approx b Ω E)
    (he : MeasurableSet E) (hr : 0 < r) (ha : 0 < A) (hb : 0 < B)
    (hc : c ∈ Ioc (0:ℝ) 1) (hu : ‖e‖ = 1)
    (ho : closedBall x r ⊆ Ω)
    (hh : ∀ y ∈ closedBall x r, y ∉ E → -(B*r^2) < height x e y)
    (hz : z ∈ ball x (r/4)) (hz' : c*r ≤ height x e z) :
    c * m.area (bump z r c) ≤ A * m.area (rate x r) +
      (4*B*r + A⁻¹) * m.area (speed x r) := by
  have h₁ := (rate_weight x hr).scale A
  have h₂ := (speed_weight x hr).scale (4*B*r + A⁻¹)
  have h₃ := (mask_weight x e B hr).scale 2
  have h₄ := (bump_weight z r c).scale c
  have h := m.stationary he (isCompact_closedBall x r) ho (push_smooth x e r A)
    (push_support x e A hr) (((h₁.add h₂).add h₃).sub h₄) (by
      intro y v hv
      simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linarith only [push_le b x y hu hv ha hr,trade y hr hb hc hu hz hz'])
  rw [m.area_sub ((h₁.add h₂).add h₃) h₄,m.area_add (h₁.add h₂) h₃,m.area_add h₁ h₂,
    m.area_scale (rate_weight x hr),m.area_scale (speed_weight x hr),
    m.area_scale (mask_weight x e B hr),m.area_scale (bump_weight z r c),
    m.vanishes (mask_weight x e B hr) (mask_supported hr hb hh),mul_zero,add_zero] at h
  exact sub_nonneg.mp h

theorem Approx.bump_lower [NeZero n] (m : Approx b Ω E) (he : MeasurableSet E)
    (hL : 0 < L) (hb : slopeBound L) (hr : 0 < r)
    (hc : c ∈ Ioc (0:ℝ) 1) (ho : closedBall x r ⊆ Ω)
    (hz : z ∈ ball x (r/4)) (hz' : NonLocalLib.Application.F5Density.Boundary z E) :
    areaMin n L * (c/8)^n * r^n ≤ r * m.area (bump z r c) := by
  have hp := mul_pos (div_pos hc.1 (by norm_num : (0:ℝ)<8)) hr
  have hl := mul_le_of_le_one_left hr.le hc.2
  have hi : closedBall z (c/8*r) ⊆ Ω := by
    intro y hy
    exact ho (mem_closedBall.mpr (by linarith [dist_triangle y z x,mem_closedBall.mp hy,mem_ball.mp hz]))
  have hu := m.area_lower he hL hb hp hi hz' (bump_weight z r c) (shield_nn _ _ _)
    (fun _ hy => (shield_inner hp hp hy).ge)
  rw [mul_pow] at hu
  linarith [mul_le_mul_of_nonneg_right (show c/8*r ≤ r by linarith)
    (m.area_pos (bump_weight z r c) (shield_nn _ _ _))]

theorem Approx.speed_upper (m : Approx b Ω E) (he : MeasurableSet E)
    (hL : 0 < L) (hb : slopeBound L) (hr : 0 < r)
    (ho : closedBall x (2*r) ⊆ Ω) (hM : 0 < M)
    (hM' : ∀ t : ℝ, 0 ≤ t → roofSlope t ≤ M) :
    r * m.area (speed x r) ≤ M * areaMax n L * r^n := by
  have hh := m.upper he hL hb hr ho ((speed_weight x hr).scale M⁻¹) (by
    intro y
    rw [Pi.smul_apply,smul_eq_mul,inv_mul_le_iff₀ hM,mul_one]
    exact hM' (rarg x r y) (by unfold rarg; positivity)) (by
    intro y hy
    rw [Pi.smul_apply,speed_out hr hy,smul_zero])
  rw [m.area_scale (speed_weight x hr),← mul_assoc,mul_comm _ M⁻¹,mul_assoc,inv_mul_le_iff₀ hM] at hh
  rwa [mul_assoc M]

#print axioms Approx.radial_inequality

end NonLocalLib.Application.F5.ClassicalArea
